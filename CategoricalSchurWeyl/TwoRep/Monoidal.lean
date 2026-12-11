/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoRep.Data
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The monoidal category of strongly equivariant endofunctors (paper, Lemma 4.6 `lem:monoidal-end`)

For a datum `D : KMData k I Λ V`, the category `StrEquivEnd D` of strongly equivariant
endofunctors (Definition 4.3) and strongly equivariant natural transformations (Definition 4.4)
is a strict monoidal category under composition of functors (Lemma 4.6 `lem:monoidal-end` of the paper).

## Convention (important)

The monoidal structure built here has
`(G ⊗ H).G = G.G ⋙ H.G`, i.e. "first `G`, then `H`".  In the paper's right-to-left notation
this is the functor `H ∘ G = HG`, so `G ⊗ H` is the paper's **reversed** product `G ⋆ H = H ∘ G`.
Hence the monoidal category `StrEquivEnd D` of this file is the paper's `End_𝒜(𝒱)^rev`; the
paper's `End_𝒜(𝒱)` (with `G ⊗ H = G ∘ H`) is its `MonoidalOpposite` `(StrEquivEnd D)ᴹᵒᵖ`.

This matches Mathlib's `endofunctorMonoidalCategory` on `V ⥤ V` (where `F ⊗ G = F ⋙ G`), and the
forgetful functor `StrEquivEnd.forget D : StrEquivEnd D ⥤ (V ⥤ V)` is monoidal for it, with
identity structure maps (`StrEquivEnd.forgetMonoidal`).

## Main declarations

* `StrEquivEnd.isoMk`: building isomorphisms in `StrEquivEnd D` from isomorphisms of
  underlying functors satisfying the equivariance condition of Definition 4.4.
* `StrEquivEnd.comp G H`: the composite `G.G ⋙ H.G` (paper: `H ∘ G`) with the equivariant
  structure `ζ_{HG,i} = (H ζ_{G,i}) ∘ (ζ_{H,i} G)`; `StrEquivEnd.mate_comp_app` computes its mate.
* `StrEquivEnd.one`: the identity functor with identity equivariant structure.
* `StrEquivEnd.instMonoidalCategory`: the (strict) monoidal structure.
* `StrEquivEnd.forgetMonoidal`: the forgetful functor to `(V ⥤ V, endofunctorMonoidalCategory)`
  is monoidal.
-/

@[expose] public section

namespace CatSW

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

namespace StrEquivEnd

variable {D : KMData k I Λ V}

/-! ### Building isomorphisms -/

/-- Build an isomorphism of strongly equivariant endofunctors from an isomorphism of the
underlying functors which is strongly equivariant (Definition 4.4); the inverse is then
automatically strongly equivariant. -/
def isoMk {G H : StrEquivEnd D} (e : G.G ≅ H.G)
    (comm : ∀ (i : I) (M : V), (G.ζ i).hom.app M ≫ e.hom.app ((D.E i).obj M) =
      (D.E i).map (e.hom.app M) ≫ (H.ζ i).hom.app M) : G ≅ H where
  hom := ⟨e.hom, comm⟩
  inv := ⟨e.inv, fun i M => by
    rw [← cancel_mono (e.hom.app ((D.E i).obj M))]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    rw [comm, ← Functor.map_comp_assoc]
    simp⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

@[simp] lemma isoMk_hom_nat {G H : StrEquivEnd D} (e : G.G ≅ H.G) (comm) :
    (isoMk e comm).hom.nat = e.hom := rfl

@[simp] lemma isoMk_inv_nat {G H : StrEquivEnd D} (e : G.G ≅ H.G) (comm) :
    (isoMk e comm).inv.nat = e.inv := rfl

/-! ### Composition of strongly equivariant endofunctors -/

section comp

variable (G H : StrEquivEnd D)

/-- The equivariant structure of the composite `G.G ⋙ H.G` (paper: `HG`):
`ζ_{HG,i} : E_i H G ⟶ H E_i G ⟶ H G E_i`, i.e. `(H ζ_{G,i}) ∘ (ζ_{H,i} G)`. -/
def compζ (i : I) : (G.G ⋙ H.G) ⋙ D.E i ≅ D.E i ⋙ (G.G ⋙ H.G) :=
  NatIso.ofComponents
    (fun M => (H.ζ i).app (G.G.obj M) ≪≫ H.G.mapIso ((G.ζ i).app M))
    (fun {M N} f => by
      have h₁ := (H.ζ i).hom.naturality (G.G.map f)
      have h₂ := (G.ζ i).hom.naturality f
      simp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
      simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
        Iso.app_hom, Category.assoc]
      rw [reassoc_of% h₁, ← H.G.map_comp, ← H.G.map_comp, h₂])

@[simp] lemma compζ_hom_app (i : I) (M : V) :
    (compζ G H i).hom.app M = (H.ζ i).hom.app (G.G.obj M) ≫ H.G.map ((G.ζ i).hom.app M) := rfl

/-- The equivariant structure of the composite, as the horizontal composite of 2-squares. -/
lemma compζ_hom_eq_hComp (i : I) :
    (compζ G H i).hom = TwoSquare.hComp (G.ζ i).hom (H.ζ i).hom := by
  ext M
  simp [TwoSquare.hComp]

/-- The mate of the composite equivariant structure is the composite of the mates:
`mate_{HG} = (ζ̄_H G) ∘ (H ζ̄_G)`, i.e. `H(G(F M)) ⟶ H(F(G M)) ⟶ F(H(G M))`. -/
lemma mateEquiv_compζ_app (i : I) (M : V) :
    (mateEquiv (D.adj i) (D.adj i) (compζ G H i).hom).app M =
      H.G.map ((G.mate i).app M) ≫ (H.mate i).app (G.G.obj M) := by
  rw [compζ_hom_eq_hComp, mateEquiv_vcomp (D.adj i) (D.adj i) (D.adj i)]
  simp [TwoSquare.vComp, mate]

lemma isIso_mateEquiv_compζ (i : I) :
    IsIso (mateEquiv (D.adj i) (D.adj i) (compζ G H i).hom) := by
  have : ∀ M, IsIso ((mateEquiv (D.adj i) (D.adj i) (compζ G H i).hom).app M) := by
    intro M
    rw [mateEquiv_compζ_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The composite `G.G ⋙ H.G` of strongly equivariant endofunctors (paper: `H ∘ G`), with the
equivariant structure `ζ_{HG,i} = (H ζ_{G,i}) ∘ (ζ_{H,i} G)` (proof of Lemma 4.6). -/
@[reducible] def comp : StrEquivEnd D where
  G := G.G ⋙ H.G
  additive := inferInstance
  linear := inferInstance
  map_wt lam M h := H.map_wt lam _ (G.map_wt lam M h)
  ζ := compζ G H
  isIso_mate := isIso_mateEquiv_compζ G H
  dot i M := by
    simp only [compζ_hom_app, Functor.comp_obj, Functor.comp_map, Category.assoc,
      ← H.G.map_comp, G.dot]
    rw [H.G.map_comp, reassoc_of% (H.dot i (G.G.obj M))]
  cross i j M := by
    have n₁ := (H.ζ i).hom.naturality ((G.ζ j).hom.app M)
    have n₂ := (H.ζ j).hom.naturality ((G.ζ i).hom.app M)
    have hG := G.cross i j M
    have hH := H.cross i j (G.G.obj M)
    simp only [Functor.comp_obj, Functor.comp_map] at n₁ n₂ hG hH ⊢
    simp only [compζ_hom_app, Functor.comp_obj, Functor.map_comp, Category.assoc]
    rw [reassoc_of% n₁, ← H.G.map_comp, ← H.G.map_comp, ← Category.assoc ((D.E i).map _), hG,
      H.G.map_comp, H.G.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hH, reassoc_of% n₂]

@[simp] lemma comp_G : (comp G H).G = G.G ⋙ H.G := rfl

/-- The component formula for the equivariant structure of the composite:
`ζ_{HG,i} : E_i(H(G M)) ⟶ H(E_i(G M)) ⟶ H(G(E_i M))`. -/
@[simp] lemma comp_ζ_hom_app (i : I) (M : V) :
    ((comp G H).ζ i).hom.app M =
      (H.ζ i).hom.app (G.G.obj M) ≫ H.G.map ((G.ζ i).hom.app M) := rfl

/-- The mate of the composite is the composite of the mates (axiom (E1) for `comp`):
`H(G(F M)) ⟶ H(F(G M)) ⟶ F(H(G M))`. -/
lemma mate_comp_app (i : I) (M : V) :
    ((comp G H).mate i).app M =
      H.G.map ((G.mate i).app M) ≫ (H.mate i).app (G.G.obj M) :=
  mateEquiv_compζ_app G H i M

/-- The inverse mate `ζ'` of the composite: `F(H(G M)) ⟶ H(F(G M)) ⟶ H(G(F M))`. -/
lemma comp_ζ'_hom_app (i : I) (M : V) :
    ((comp G H).ζ' i).hom.app M =
      (H.ζ' i).hom.app (G.G.obj M) ≫ H.G.map ((G.ζ' i).hom.app M) := by
  simp only [ζ', Iso.symm_hom, asIso_inv, NatIso.isIso_inv_app]
  apply IsIso.inv_eq_of_hom_inv_id
  simp only [mate_comp_app]
  simp

end comp

/-! ### The unit -/

/-- The identity functor with the identity equivariant structure. -/
@[reducible] def one (D : KMData k I Λ V) : StrEquivEnd D where
  G := 𝟭 V
  additive := inferInstance
  linear := inferInstance
  map_wt _ _ h := h
  ζ i := Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
  isIso_mate i := by
    have : mateEquiv (D.adj i) (D.adj i)
        (Functor.leftUnitor (D.E i) ≪≫ (Functor.rightUnitor (D.E i)).symm).hom = 𝟙 _ := by
      ext M
      simp
    rw [this]
    infer_instance
  dot i M := by simp
  cross i j M := by simp

@[simp] lemma one_G : (one D).G = 𝟭 V := rfl

@[simp] lemma one_ζ_hom_app (i : I) (M : V) : ((one D).ζ i).hom.app M = 𝟙 _ := by
  simp [one]

/-- The mate of the identity equivariant structure has identity components. -/
@[simp] lemma mate_one_app (i : I) (M : V) : ((one D).mate i).app M = 𝟙 _ := by
  simp [mate_app]

/-! ### Whiskerings -/

/-- Left whiskering: for `β : H ⟶ H'`, the morphism `G ⊗ H ⟶ G ⊗ H'` with components
`β_{G M}` (paper: `β G`). -/
@[simps]
def whiskerLeft (G : StrEquivEnd D) {H H' : StrEquivEnd D} (β : H ⟶ H') :
    comp G H ⟶ comp G H' where
  nat := Functor.whiskerLeft G.G β.nat
  comm i M := by
    have n := β.nat.naturality ((G.ζ i).hom.app M)
    simp only [Functor.comp_obj] at n
    change ((H.ζ i).hom.app (G.G.obj M) ≫ H.G.map ((G.ζ i).hom.app M)) ≫
        β.nat.app (G.G.obj ((D.E i).obj M)) =
      (D.E i).map (β.nat.app (G.G.obj M)) ≫ (H'.ζ i).hom.app (G.G.obj M) ≫
        H'.G.map ((G.ζ i).hom.app M)
    rw [Category.assoc, n, β.comm_assoc]

/-- Right whiskering: for `α : G ⟶ G'`, the morphism `G ⊗ H ⟶ G' ⊗ H` with components
`H(α_M)` (paper: `H α`). -/
@[simps]
def whiskerRight {G G' : StrEquivEnd D} (α : G ⟶ G') (H : StrEquivEnd D) :
    comp G H ⟶ comp G' H where
  nat := Functor.whiskerRight α.nat H.G
  comm i M := by
    have n := (H.ζ i).hom.naturality (α.nat.app M)
    simp only [Functor.comp_obj, Functor.comp_map] at n
    change ((H.ζ i).hom.app (G.G.obj M) ≫ H.G.map ((G.ζ i).hom.app M)) ≫
        H.G.map (α.nat.app ((D.E i).obj M)) =
      (D.E i).map (H.G.map (α.nat.app M)) ≫ (H.ζ i).hom.app (G'.G.obj M) ≫
        H.G.map ((G'.ζ i).hom.app M)
    rw [Category.assoc, ← H.G.map_comp, α.comm, H.G.map_comp, reassoc_of% n]

/-! ### The monoidal structure -/

/-- The associator, with identity components. -/
def associator (G H K : StrEquivEnd D) : comp (comp G H) K ≅ comp G (comp H K) :=
  isoMk (Functor.associator G.G H.G K.G) (fun i M => by simp)

/-- The left unitor, with identity components. -/
def leftUnitor (G : StrEquivEnd D) : comp (one D) G ≅ G :=
  isoMk (Functor.leftUnitor G.G) (fun i M => by simp)

/-- The right unitor, with identity components. -/
def rightUnitor (G : StrEquivEnd D) : comp G (one D) ≅ G :=
  isoMk (Functor.rightUnitor G.G) (fun i M => by simp)

/-- **Lemma 4.6** (`lem:monoidal-end`, in reversed form): `StrEquivEnd D` is a (strict) monoidal category under
composition of functors, with `(G ⊗ H).G = G.G ⋙ H.G` (paper: `H ∘ G`).  This is the paper's
`End_𝒜(𝒱)^rev`; see the module docstring. -/
instance instMonoidalCategory : MonoidalCategory (StrEquivEnd D) where
  tensorObj := comp
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  tensorUnit := one D
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor
  tensorHom_def _ _ := by ext; simp
  id_tensorHom_id _ _ := by ext; simp
  tensorHom_comp_tensorHom _ _ _ _ := by ext; simp
  whiskerLeft_id _ _ := by ext; simp
  id_whiskerRight _ _ := by ext; simp
  associator_naturality _ _ _ := by ext; simp [associator]
  leftUnitor_naturality _ := by
    ext
    simp [leftUnitor]
  rightUnitor_naturality _ := by ext; simp [rightUnitor]
  pentagon _ _ _ _ := by ext; simp [associator]
  triangle _ _ := by ext; simp [associator, leftUnitor, rightUnitor]

/-! ### Strictness and basic simp lemmas -/

@[simp] lemma tensorObj_G (G H : StrEquivEnd D) : (G ⊗ H).G = G.G ⋙ H.G := rfl

@[simp] lemma tensorUnit_G : (𝟙_ (StrEquivEnd D)).G = 𝟭 V := rfl

@[simp] lemma tensorObj_ζ_hom_app (G H : StrEquivEnd D) (i : I) (M : V) :
    ((G ⊗ H).ζ i).hom.app M =
      (H.ζ i).hom.app (G.G.obj M) ≫ H.G.map ((G.ζ i).hom.app M) := rfl

@[simp] lemma tensorUnit_ζ_hom_app (i : I) (M : V) :
    ((𝟙_ (StrEquivEnd D)).ζ i).hom.app M = 𝟙 _ := one_ζ_hom_app i M

@[simp] lemma whiskerLeft_nat_app (G : StrEquivEnd D) {H H' : StrEquivEnd D} (β : H ⟶ H')
    (M : V) : (G ◁ β).nat.app M = β.nat.app (G.G.obj M) := rfl

@[simp] lemma whiskerRight_nat_app {G G' : StrEquivEnd D} (α : G ⟶ G') (H : StrEquivEnd D)
    (M : V) : (α ▷ H).nat.app M = H.G.map (α.nat.app M) := rfl

@[simp] lemma tensorHom_nat_app {G G' H H' : StrEquivEnd D} (α : G ⟶ G') (β : H ⟶ H')
    (M : V) : (α ⊗ₘ β).nat.app M = H.G.map (α.nat.app M) ≫ β.nat.app (G'.G.obj M) := rfl

@[simp] lemma associator_hom_nat_app (G H K : StrEquivEnd D) (M : V) :
    (α_ G H K).hom.nat.app M = 𝟙 _ := rfl

@[simp] lemma associator_inv_nat_app (G H K : StrEquivEnd D) (M : V) :
    (α_ G H K).inv.nat.app M = 𝟙 _ := rfl

@[simp] lemma leftUnitor_hom_nat_app (G : StrEquivEnd D) (M : V) :
    (λ_ G).hom.nat.app M = 𝟙 _ := rfl

@[simp] lemma leftUnitor_inv_nat_app (G : StrEquivEnd D) (M : V) :
    (λ_ G).inv.nat.app M = 𝟙 _ := rfl

@[simp] lemma rightUnitor_hom_nat_app (G : StrEquivEnd D) (M : V) :
    (ρ_ G).hom.nat.app M = 𝟙 _ := rfl

@[simp] lemma rightUnitor_inv_nat_app (G : StrEquivEnd D) (M : V) :
    (ρ_ G).inv.nat.app M = 𝟙 _ := rfl

/-! ### The forgetful functor is monoidal -/

section forget

attribute [local instance] endofunctorMonoidalCategory

/-- The forgetful functor `StrEquivEnd D ⥤ (V ⥤ V)` is monoidal, for Mathlib's
`endofunctorMonoidalCategory` on `V ⥤ V` (where `F ⊗ G = F ⋙ G`), with identity structure maps.

Since `endofunctorMonoidalCategory` is not a global instance, this instance is stated with that
monoidal structure on `V ⥤ V`; to use it, activate
`attribute [local instance] endofunctorMonoidalCategory`. -/
instance forgetMonoidal (D : KMData k I Λ V) : (forget D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => by ext; dsimp only [forget]; simp
      μIso_hom_natural_right := fun _ _ => by ext; dsimp only [forget]; simp
      associativity := fun _ _ _ => by ext; dsimp only [forget]; simp
      left_unitality := fun _ => by ext; dsimp only [forget]; simp
      right_unitality := fun _ => by ext; dsimp only [forget]; simp }

@[simp] lemma forget_ε_app (M : V) : (Functor.LaxMonoidal.ε (forget D)).app M = 𝟙 _ := rfl

@[simp] lemma forget_μ_app (G H : StrEquivEnd D) (M : V) :
    (Functor.LaxMonoidal.μ (forget D) G H).app M = 𝟙 _ := rfl

@[simp] lemma forget_η_app (M : V) : (Functor.OplaxMonoidal.η (forget D)).app M = 𝟙 _ := rfl

@[simp] lemma forget_δ_app (G H : StrEquivEnd D) (M : V) :
    (Functor.OplaxMonoidal.δ (forget D) G H).app M = 𝟙 _ := rfl

end forget

end StrEquivEnd

end CatSW

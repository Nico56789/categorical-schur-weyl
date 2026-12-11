/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoRep.Data

/-!
# Words in the `E_i`, `F_i` and moving a strongly equivariant functor past a word

* `CatSW.Word I` : bracketed words in the letters `E_i`, `F_i`.
* `CatSW.Word.functor D W` : the endofunctor of `𝒱` attached to a word.
* `CatSW.StrEquivEnd.ζW G W : W G ≅ G W` : the isomorphism "obtained by successively moving
  `G` past the letters of `W`, using `ζ_i` for `E_i` and `ζ'_i` for `F_i`"
  (paper, proof of Proposition 6.11).
* compatibility of a strongly equivariant functor with cups and caps;
* a strongly equivariant natural transformation is compatible with `ζ'_i`
  (Remark after Definition 4.4) and with `ζW`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe w v u

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

/-- Bracketed words in the letters `E_i` and `F_i`.  `comp W W'` is the paper's word `W W'`
(as a functor: first `W'`, then `W`). -/
inductive Word (I : Type*) where
  | one : Word I
  | E (i : I) : Word I
  | F (i : I) : Word I
  | comp (W W' : Word I) : Word I

namespace Word

/-- The endofunctor of `𝒱` defined by a word. -/
def functor (D : KMData k I Λ V) : Word I → (V ⥤ V)
  | one => 𝟭 V
  | E i => D.E i
  | F i => D.F i
  | comp W W' => functor D W' ⋙ functor D W

variable (D : KMData k I Λ V)

@[simp] lemma functor_one : (one : Word I).functor D = 𝟭 V := rfl
@[simp] lemma functor_E (i : I) : (E i : Word I).functor D = D.E i := rfl
@[simp] lemma functor_F (i : I) : (F i : Word I).functor D = D.F i := rfl
@[simp] lemma functor_comp (W W' : Word I) :
    (comp W W').functor D = W'.functor D ⋙ W.functor D := rfl

instance functor_additive (W : Word I) : (W.functor D).Additive := by
  induction W with
  | one => exact inferInstanceAs (𝟭 V).Additive
  | E i => exact D.E_additive i
  | F i => exact D.F_additive i
  | comp W W' ihW ihW' => exact inferInstanceAs (W'.functor D ⋙ W.functor D).Additive

instance functor_linear (W : Word I) : (W.functor D).Linear k := by
  induction W with
  | one => exact inferInstanceAs ((𝟭 V).Linear k)
  | E i => exact D.E_linear i
  | F i => exact D.F_linear i
  | comp W W' ihW ihW' => exact inferInstanceAs ((W'.functor D ⋙ W.functor D).Linear k)

end Word

namespace StrEquivEnd

variable {D : KMData k I Λ V}

/-- `ζ_{G,W} : W G ≅ G W`, obtained by successively moving `G` past the letters of `W`,
using `ζ_i` for `E_i` and `ζ'_i` for `F_i`. -/
noncomputable def ζW (G : StrEquivEnd D) : (W : Word I) → (G.G ⋙ W.functor D ≅ W.functor D ⋙ G.G)
  | .one => Functor.rightUnitor G.G ≪≫ (Functor.leftUnitor G.G).symm
  | .E i => G.ζ i
  | .F i => G.ζ' i
  | .comp W W' =>
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (ζW G W') (W.functor D) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (W'.functor D) (ζW G W) ≪≫
        (Functor.associator _ _ _).symm

@[simp] lemma ζW_one_hom_app (G : StrEquivEnd D) (M : V) :
    (G.ζW .one).hom.app M = 𝟙 (G.G.obj M) := by
  simp [ζW]

@[simp] lemma ζW_one_inv_app (G : StrEquivEnd D) (M : V) :
    (G.ζW .one).inv.app M = 𝟙 (G.G.obj M) := by
  simp [ζW]

@[simp] lemma ζW_E (G : StrEquivEnd D) (i : I) : G.ζW (.E i) = G.ζ i := rfl

@[simp] lemma ζW_F (G : StrEquivEnd D) (i : I) : G.ζW (.F i) = G.ζ' i := rfl

lemma ζW_comp_hom_app (G : StrEquivEnd D) (W W' : Word I) (M : V) :
    (G.ζW (.comp W W')).hom.app M =
      (W.functor D).map ((G.ζW W').hom.app M) ≫ (G.ζW W).hom.app ((W'.functor D).obj M) := by
  simp [ζW]

lemma ζW_comp_inv_app (G : StrEquivEnd D) (W W' : Word I) (M : V) :
    (G.ζW (.comp W W')).inv.app M =
      (G.ζW W).inv.app ((W'.functor D).obj M) ≫ (W.functor D).map ((G.ζW W').inv.app M) := by
  simp [ζW]

/-- A strongly equivariant functor commutes with the cup `η_i : 1 ⇒ F_i E_i`
(with `G` moved past `F_i E_i` by `ζ_i` and `ζ'_i`). -/
lemma cup_compat (G : StrEquivEnd D) (i : I) (M : V) :
    G.G.map ((D.η i).app M) =
      (D.η i).app (G.G.obj M) ≫ (D.F i).map ((G.ζ i).hom.app M) ≫
        (G.ζ' i).hom.app ((D.E i).obj M) := by
  have h := unit_mateEquiv (D.adj i) (D.adj i) (G.ζ i).hom M
  change G.G.map ((D.η i).app M) ≫ (G.mate i).app _ = _ at h
  rw [← Category.assoc]
  erw [← h]
  simp [ζ']

/-- A strongly equivariant functor commutes with the cap `ε_i : E_i F_i ⇒ 1`. -/
lemma cap_compat (G : StrEquivEnd D) (i : I) (M : V) :
    (D.E i).map ((G.ζ' i).hom.app M) ≫ (G.ζ i).hom.app ((D.F i).obj M) ≫
        G.G.map ((D.ε i).app M) =
      (D.ε i).app (G.G.obj M) := by
  have h := mateEquiv_counit (D.adj i) (D.adj i) (G.ζ i).hom M
  change (D.E i).map ((G.mate i).app _) ≫ (D.ε i).app _ = _ at h
  rw [← h, ← Functor.map_comp_assoc]
  simp [ζ']

/-- Compatibility of a strongly equivariant natural transformation with the mates `ζ̄_i`:
`ζ̄_{H,i} ∘ θ F_i = F_i θ ∘ ζ̄_{G,i}`. -/
@[reassoc]
lemma Hom.comm_mate {G H : StrEquivEnd D} (θ : G ⟶ H) (i : I) (M : V) :
    θ.nat.app ((D.F i).obj M) ≫ (H.mate i).app M =
      (G.mate i).app M ≫ (D.F i).map (θ.nat.app M) := by
  rw [mate_app, mate_app]
  have h₁ := (D.η i).naturality (θ.nat.app ((D.F i).obj M))
  dsimp at h₁
  rw [reassoc_of% h₁]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [← θ.comm_assoc]
  congr 3
  exact (θ.nat.naturality ((D.ε i).app M)).symm

/-- Remark after Definition 4.4: a strongly equivariant natural transformation also satisfies
`θ F_i ∘ ζ'_{G,i} = ζ'_{H,i} ∘ F_i θ`. -/
lemma Hom.comm' {G H : StrEquivEnd D} (θ : G ⟶ H) (i : I) (M : V) :
    (G.ζ' i).hom.app M ≫ θ.nat.app ((D.F i).obj M) =
      (D.F i).map (θ.nat.app M) ≫ (H.ζ' i).hom.app M := by
  have h := Hom.comm_mate θ i M
  simp only [ζ', Iso.symm_hom, asIso_inv]
  rw [← cancel_mono ((H.mate i).app M), Category.assoc, h]
  simp

/-- A strongly equivariant natural transformation commutes with every word. -/
lemma Hom.commW {G H : StrEquivEnd D} (θ : G ⟶ H) (W : Word I) (M : V) :
    (G.ζW W).hom.app M ≫ θ.nat.app ((W.functor D).obj M) =
      (W.functor D).map (θ.nat.app M) ≫ (H.ζW W).hom.app M := by
  induction W generalizing M with
  | one => simp
  | E i => exact θ.comm i M
  | F i => exact Hom.comm' θ i M
  | comp W W' ihW ihW' =>
      simp only [ζW_comp_hom_app, Word.functor_comp, Functor.comp_obj, Functor.comp_map,
        Category.assoc]
      rw [ihW, ← Functor.map_comp_assoc, ihW', Functor.map_comp_assoc]

end StrEquivEnd

end CatSW

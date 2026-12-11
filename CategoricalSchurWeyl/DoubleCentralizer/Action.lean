/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoRep.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# A commuting right action gives a monoidal functor to `End_𝒜(𝒱)^rev`
(abstract form of Lemmas 6.2, 6.3 and Proposition 6.4 of the paper)

In Section 6 of the paper, Soergel bimodules `ℬ` act on `𝒱_{m,n}` by tensoring on the right,
while the 2-Kac–Moody algebra `𝒜_{n+1}` acts by tensoring on the left; "associativity of the
tensor product" makes the two actions commute.  This yields a monoidal functor
`F : ℬ ⥤ End_𝒜(𝒱)^rev`, `B ↦ (- ⊗_R B, ζ^B)`.

Here we formalize this abstractly.  Let `D : KMData k I Λ V` and let `ℬ` be a monoidal category
acting on `V` on the right (`MonoidalRightAction ℬ V`, notation `M ⊙ᵣ B`).  A
`CommutingAction D ℬ` records that

* the functors `- ⊙ᵣ B` are additive, `k`-linear and preserve the weight subcategories;
* the functors `E_i`, `F_i` are module functors, i.e. strong right-linear functors
  (`Functor.RightLinear ℬ`, with lineators `μᵣ (D.E i) M B : E_i(M) ⊙ᵣ B ⟶ E_i(M ⊙ᵣ B)`); these
  are typeclass parameters;
* the dots `x_i`, the crossings `τ_ij`, the units `η_i` and the counits `ε_i` are module natural
  transformations (compatible with the lineators).

Given `h : CommutingAction D ℬ` we construct

* `h.obj B : StrEquivEnd D` (the paper's `F(B) = (F_B, ζ^B)`, **Lemma 6.2**), with
  `ζ_i : E_i(M ⊙ᵣ B) ≅ E_i(M) ⊙ᵣ B` the inverse lineator; the mate of `ζ_i` is the lineator
  `μᵣ (D.F i) M B` of `F_i` (`CommutingAction.mate_obj_app`), which proves (E1);
* `h.functor : ℬ ⥤ StrEquivEnd D`, with `(h.functor.map f).nat.app M = M ⊴ᵣ f`
  (the paper's `F(f)_M = 1_M ⊗ f`, **Lemma 6.3**);
* `h.functorMonoidal : h.functor.Monoidal` (**Proposition 6.4**), for the monoidal structure on
  `StrEquivEnd D` given by `⋙` (the paper's `End_𝒜(𝒱)^rev`, see `TwoRep/Monoidal.lean`), with
  structure isomorphisms the action associator `(M ⊙ᵣ B) ⊙ᵣ B' ≅ M ⊙ᵣ (B ⊗ B')` and the action
  unitor `M ≅ M ⊙ᵣ 𝟙_ ℬ`.

The composite `h.functor ⋙ StrEquivEnd.forget D` is Mathlib's `curriedAction ℬ V`
(`CommutingAction.functor_comp_forget`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory MonoidalCategory MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

universe w v u v₁ u₁

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

/-- A right action of the monoidal category `ℬ` on `V` commuting with the 2-representation data
`D` (abstract form of the setting of Section 6 of the paper: Soergel bimodules act on the right,
the 2-Kac–Moody algebra acts on the left).

The functors `E_i`, `F_i` are required to be module functors for the action, i.e. strong
right-linear functors; this is the typeclass data `[∀ i, (D.E i).RightLinear ℬ]`,
`[∀ i, (D.F i).RightLinear ℬ]`, with lineators `μᵣ (D.E i) M B : E_i(M) ⊙ᵣ B ⟶ E_i(M ⊙ᵣ B)`
(paper: the associativity isomorphisms
`(E_i(μ) ⊗ M) ⊗ B ≅ E_i(μ) ⊗ (M ⊗ B)`).  The structure records the remaining properties. -/
structure CommutingAction (D : KMData k I Λ V) (ℬ : Type u₁) [Category.{v₁} ℬ] [MonoidalCategory ℬ]
    [MonoidalRightAction ℬ V] [∀ i, (D.E i).RightLinear ℬ] [∀ i, (D.F i).RightLinear ℬ] :
    Prop where
  /-- `- ⊙ᵣ B` is additive -/
  actionRight_additive : ∀ B : ℬ, (actionRight V B).Additive
  /-- `- ⊙ᵣ B` is `k`-linear -/
  actionRight_linear : ∀ B : ℬ, (actionRight V B).Linear k
  /-- the action preserves the weight subcategories -/
  action_wt : ∀ (lam : Λ) (M : V) (B : ℬ), D.wt lam M → D.wt lam (M ⊙ᵣ B)
  /-- the dot `x_i` is a module natural transformation -/
  x_linear : ∀ (i : I) (M : V) (B : ℬ),
    (D.x i).app M ⊵ᵣ B ≫ μᵣ (D.E i) M B = μᵣ (D.E i) M B ≫ (D.x i).app (M ⊙ᵣ B)
  /-- the crossing `τ_ij : E_i E_j ⇒ E_j E_i` is a module natural transformation (for the
  composite lineators of `E_i E_j` and `E_j E_i`) -/
  τ_linear : ∀ (i j : I) (M : V) (B : ℬ),
    (D.τ i j).app M ⊵ᵣ B ≫ μᵣ (D.E j) ((D.E i).obj M) B ≫ (D.E j).map (μᵣ (D.E i) M B) =
      μᵣ (D.E i) ((D.E j).obj M) B ≫ (D.E i).map (μᵣ (D.E j) M B) ≫ (D.τ i j).app (M ⊙ᵣ B)
  /-- the counit `ε_i : E_i F_i ⇒ 1` is a module natural transformation.  (The corresponding
  statement for the unit `η_i` is not needed: it follows by taking mates.) -/
  ε_linear : ∀ (i : I) (M : V) (B : ℬ),
    μᵣ (D.E i) ((D.F i).obj M) B ≫ (D.E i).map (μᵣ (D.F i) M B) ≫ (D.ε i).app (M ⊙ᵣ B) =
      (D.ε i).app M ⊵ᵣ B

namespace CommutingAction

variable {D : KMData k I Λ V} {ℬ : Type u₁} [Category.{v₁} ℬ] [MonoidalCategory ℬ]
  [MonoidalRightAction ℬ V] [∀ i, (D.E i).RightLinear ℬ]

/-! ### The strongly equivariant functor `F(B) = (- ⊙ᵣ B, ζ^B)` (Lemma 6.2) -/

section obj

variable (B : ℬ)

/-- The equivariant structure `ζ_i : E_i F_B ⇒ F_B E_i` of `F_B = - ⊙ᵣ B`: its components
`E_i(M ⊙ᵣ B) ≅ E_i(M) ⊙ᵣ B` are the inverse lineators of `E_i` (paper: "associativity of the
tensor product"). -/
def objζ (B : ℬ) (i : I) : actionRight V B ⋙ D.E i ≅ D.E i ⋙ actionRight V B :=
  NatIso.ofComponents (fun M => (μᵣIso (D.E i) M B).symm) (fun {M N} f => by
    simp only [Functor.comp_obj, Functor.comp_map, curriedAction_obj_map, Iso.symm_hom]
    exact δᵣ_naturality_left (D.E i) f B)

@[simp] lemma objζ_hom_app (i : I) (M : V) :
    (objζ (D := D) B i).hom.app M = δᵣ (D.E i) M B := rfl

@[simp] lemma objζ_inv_app (i : I) (M : V) :
    (objζ (D := D) B i).inv.app M = μᵣ (D.E i) M B := rfl

variable [∀ i, (D.F i).RightLinear ℬ] (h : CommutingAction D ℬ)

include h in
/-- **(E1) for `F(B)`, the key computation of Lemma 6.2**: the mate
`ζ̄_i : F_B F_i ⇒ F_i F_B` of `ζ_i` has components the lineator
`μᵣ (D.F i) M B : F_i(M) ⊙ᵣ B ⟶ F_i(M ⊙ᵣ B)` of `F_i` ("the mate is again given by
associativity").  Only the compatibility of the counit `ε_i` with the lineators
(`CommutingAction.ε_linear`) and a triangle identity of `E_i ⊣ F_i` are used. -/
lemma mateEquiv_objζ_app (i : I) (M : V) :
    (mateEquiv (D.adj i) (D.adj i) (objζ (D := D) B i).hom).app M = μᵣ (D.F i) M B := by
  have hε := h.ε_linear i M B
  have hη := (D.η i).naturality (μᵣ (D.F i) M B)
  have htri := (D.adj i).right_triangle_components (M ⊙ᵣ B)
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hη htri
  have e : (mateEquiv (D.adj i) (D.adj i) (objζ (D := D) B i).hom).app M =
      (D.η i).app ((D.F i).obj M ⊙ᵣ B) ≫ (D.F i).map (δᵣ (D.E i) ((D.F i).obj M) B) ≫
        (D.F i).map ((D.ε i).app M ⊵ᵣ B) := by
    simp [mateEquiv]
    rfl
  rw [e, ← hε, Functor.map_comp, Functor.map_comp, ← Functor.map_comp_assoc, δᵣ_comp_μᵣ,
    CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, ← hη, Category.assoc, htri,
    Category.comp_id]

include h in
lemma isIso_mateEquiv_objζ (i : I) :
    IsIso (mateEquiv (D.adj i) (D.adj i) (objζ (D := D) B i).hom) := by
  have : ∀ M, IsIso ((mateEquiv (D.adj i) (D.adj i) (objζ (D := D) B i).hom).app M) :=
    fun M => by rw [h.mateEquiv_objζ_app B i M]; exact (μᵣIso (D.F i) M B).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- **Lemma 6.2**: the functor `F_B = - ⊙ᵣ B` with the equivariant structure `ζ^B` given by the
inverse lineators of the `E_i` is strongly equivariant.  This is the paper's `F(B)`. -/
def obj : StrEquivEnd D where
  G := actionRight V B
  additive := h.actionRight_additive B
  linear := h.actionRight_linear B
  map_wt lam M hM := h.action_wt lam M B hM
  ζ := objζ B
  isIso_mate := h.isIso_mateEquiv_objζ B
  dot i M := by
    change δᵣ (D.E i) M B ≫ (D.x i).app M ⊵ᵣ B = (D.x i).app (M ⊙ᵣ B) ≫ δᵣ (D.E i) M B
    rw [← cancel_epi (μᵣ (D.E i) M B), μᵣ_comp_δᵣ_assoc, ← cancel_mono (μᵣ (D.E i) M B)]
    simp only [Category.assoc, δᵣ_comp_μᵣ, Category.comp_id]
    exact h.x_linear i M B
  cross i j M := by
    change (D.E i).map (δᵣ (D.E j) M B) ≫ δᵣ (D.E i) ((D.E j).obj M) B ≫ (D.τ i j).app M ⊵ᵣ B =
      (D.τ i j).app (M ⊙ᵣ B) ≫ (D.E j).map (δᵣ (D.E i) M B) ≫ δᵣ (D.E j) ((D.E i).obj M) B
    have hτ := h.τ_linear i j M B
    have h1 : (D.τ i j).app M ⊵ᵣ B = μᵣ (D.E i) ((D.E j).obj M) B ≫
        (D.E i).map (μᵣ (D.E j) M B) ≫ (D.τ i j).app (M ⊙ᵣ B) ≫
          (D.E j).map (δᵣ (D.E i) M B) ≫ δᵣ (D.E j) ((D.E i).obj M) B := by
      rw [← reassoc_of% hτ]
      simp [← Functor.map_comp_assoc]
    rw [h1]
    simp [← Functor.map_comp_assoc]

@[simp] lemma obj_G : (h.obj B).G = actionRight V B := rfl

@[simp] lemma obj_G_obj (M : V) : (h.obj B).G.obj M = M ⊙ᵣ B := rfl

@[simp] lemma obj_G_map {M N : V} (f : M ⟶ N) : (h.obj B).G.map f = f ⊵ᵣ B := rfl

@[simp] lemma obj_ζ_hom_app (i : I) (M : V) :
    ((h.obj B).ζ i).hom.app M = δᵣ (D.E i) M B := rfl

@[simp] lemma obj_ζ_inv_app (i : I) (M : V) :
    ((h.obj B).ζ i).inv.app M = μᵣ (D.E i) M B := rfl

/-- **Lemma 6.2, (E1)**: the mate `ζ̄_i` of the equivariant structure of `F(B)` is the lineator
of `F_i`, `F_i(M) ⊙ᵣ B ⟶ F_i(M ⊙ᵣ B)`; in particular it is an isomorphism. -/
@[simp] lemma mate_obj_app (i : I) (M : V) : ((h.obj B).mate i).app M = μᵣ (D.F i) M B :=
  h.mateEquiv_objζ_app B i M

end obj

/-! ### The functor `F : ℬ ⥤ End_𝒜(𝒱)^rev` (Lemma 6.3) -/

section functor

variable [∀ i, (D.F i).RightLinear ℬ] (h : CommutingAction D ℬ)

/-- **Lemma 6.3**: for `f : B ⟶ B'`, the natural transformation `F(f) : F_B ⇒ F_{B'}` with
components `M ⊴ᵣ f : M ⊙ᵣ B ⟶ M ⊙ᵣ B'` (paper: `F(f)_M = 1_M ⊗ f`) is strongly equivariant;
this is the naturality of the lineators of the `E_i` in the acting variable. -/
def map {B B' : ℬ} (f : B ⟶ B') : h.obj B ⟶ h.obj B' where
  nat := (curriedAction ℬ V).map f
  comm i M := by
    change δᵣ (D.E i) M B ≫ (D.E i).obj M ⊴ᵣ f = (D.E i).map (M ⊴ᵣ f) ≫ δᵣ (D.E i) M B'
    exact (δᵣ_naturality_right (D.E i) M f).symm

/-- The functor `F : ℬ ⥤ End_𝒜(𝒱)^rev`, `B ↦ F(B) = (- ⊙ᵣ B, ζ^B)`, `f ↦ (M ⊴ᵣ f)_M`
(Section 6 of the paper, after Lemma 6.3). -/
def functor : ℬ ⥤ StrEquivEnd D where
  obj := h.obj
  map := h.map
  map_id B := by
    ext M
    change M ⊴ᵣ 𝟙 B = 𝟙 _
    simp
  map_comp f g := by
    ext M
    change M ⊴ᵣ (f ≫ g) = M ⊴ᵣ f ≫ M ⊴ᵣ g
    simp

@[simp] lemma functor_obj (B : ℬ) : h.functor.obj B = h.obj B := rfl

@[simp] lemma functor_obj_G_obj (B : ℬ) (M : V) : (h.functor.obj B).G.obj M = M ⊙ᵣ B := rfl

@[simp] lemma functor_obj_G_map (B : ℬ) {M N : V} (f : M ⟶ N) :
    (h.functor.obj B).G.map f = f ⊵ᵣ B := rfl

@[simp] lemma functor_obj_ζ_hom_app (B : ℬ) (i : I) (M : V) :
    ((h.functor.obj B).ζ i).hom.app M = δᵣ (D.E i) M B := rfl

@[simp] lemma functor_obj_ζ_inv_app (B : ℬ) (i : I) (M : V) :
    ((h.functor.obj B).ζ i).inv.app M = μᵣ (D.E i) M B := rfl

@[simp] lemma functor_map_nat_app {B B' : ℬ} (f : B ⟶ B') (M : V) :
    (h.functor.map f).nat.app M = M ⊴ᵣ f := rfl

/-- The composite `ℬ ⥤ End_𝒜(𝒱)^rev ⥤ (V ⥤ V)` is Mathlib's curried action functor. -/
lemma functor_comp_forget : h.functor ⋙ StrEquivEnd.forget D = curriedAction ℬ V := rfl

/-! ### Monoidality (Proposition 6.4) -/

/-- The structure isomorphism `φ_{B,B'} : F_B ⋆ F_{B'} ≅ F_{B ⊗ B'}` of Proposition 6.4, with
components the action associator `(M ⊙ᵣ B) ⊙ᵣ B' ≅ M ⊙ᵣ (B ⊗ B')`.  Its strong equivariance
is the associativity of the lineators of the `E_i` (the paper's "pentagon"). -/
def μIso (B B' : ℬ) : h.functor.obj B ⊗ h.functor.obj B' ≅ h.functor.obj (B ⊗ B') :=
  StrEquivEnd.isoMk (NatIso.ofComponents (fun M => (αᵣ M B B').symm) (fun {M N} f => by
      change (f ⊵ᵣ B) ⊵ᵣ B' ≫ (αᵣ N B B').inv = (αᵣ M B B').inv ≫ f ⊵ᵣ (B ⊗ B')
      simp))
    (fun i M => by
      change (δᵣ (D.E i) (M ⊙ᵣ B) B' ≫ δᵣ (D.E i) M B ⊵ᵣ B') ≫ (αᵣ ((D.E i).obj M) B B').inv =
        (D.E i).map (αᵣ M B B').inv ≫ δᵣ (D.E i) M (B ⊗ B')
      rw [Category.assoc]
      exact δᵣ_associativity_inv (D.E i) M B B')

@[simp] lemma μIso_hom_nat_app (B B' : ℬ) (M : V) :
    (h.μIso B B').hom.nat.app M = (αᵣ M B B').inv := rfl

@[simp] lemma μIso_inv_nat_app (B B' : ℬ) (M : V) :
    (h.μIso B B').inv.nat.app M = (αᵣ M B B').hom := rfl

/-- The unit isomorphism `φ_0 : id ≅ F_{𝟙}` of Proposition 6.4, with components
`(ρᵣ[ℬ] M)⁻¹ : M ≅ M ⊙ᵣ 𝟙_ ℬ`.  Its strong equivariance is the unitality of the lineators of the
`E_i`. -/
def εIso : 𝟙_ (StrEquivEnd D) ≅ h.functor.obj (𝟙_ ℬ) :=
  StrEquivEnd.isoMk (NatIso.ofComponents (fun M => (ρᵣ[ℬ] M).symm) (fun {M N} f => by
      change f ≫ (ρᵣ[ℬ] N).inv = (ρᵣ[ℬ] M).inv ≫ f ⊵ᵣ 𝟙_ ℬ
      simp))
    (fun i M => by
      rw [StrEquivEnd.tensorUnit_ζ_hom_app, Category.id_comp]
      exact δᵣ_unitality_inv (D.E i) M)

@[simp] lemma εIso_hom_nat_app (M : V) : h.εIso.hom.nat.app M = (ρᵣ[ℬ] M).inv := rfl

@[simp] lemma εIso_inv_nat_app (M : V) : h.εIso.inv.nat.app M = (ρᵣ[ℬ] M).hom := rfl

/-- **Proposition 6.4**: the functor `F : ℬ ⥤ End_𝒜(𝒱)^rev` is monoidal, with structure
isomorphisms `h.μIso` (action associator) and `h.εIso` (action unitor).  Under
`StrEquivEnd.forget D` this is Mathlib's `curriedActionMonoidal`. -/
def coreMonoidal : h.functor.CoreMonoidal where
  εIso := h.εIso
  μIso := h.μIso
  μIso_hom_natural_left {B₁ B₂} f B' := by
    ext M
    change (M ⊴ᵣ f) ⊵ᵣ B' ≫ (αᵣ M B₂ B').inv = (αᵣ M B₁ B').inv ≫ M ⊴ᵣ (f ▷ B')
    simp
  μIso_hom_natural_right {B₁ B₂} B f := by
    ext M
    change (M ⊙ᵣ B) ⊴ᵣ f ≫ (αᵣ M B B₂).inv = (αᵣ M B B₁).inv ≫ M ⊴ᵣ (B ◁ f)
    simp
  associativity B B' B'' := by
    ext M
    change (αᵣ M B B').inv ⊵ᵣ B'' ≫ (αᵣ M (B ⊗ B') B'').inv ≫ M ⊴ᵣ (α_ B B' B'').hom =
      𝟙 _ ≫ (αᵣ (M ⊙ᵣ B) B' B'').inv ≫ (αᵣ M B (B' ⊗ B'')).inv
    rw [← cancel_mono ((αᵣ M B (B' ⊗ B'')).hom ≫ (αᵣ (M ⊙ᵣ B) B' B'').hom)]
    simp
  left_unitality B := by
    ext M
    change 𝟙 _ = (ρᵣ[ℬ] M).inv ⊵ᵣ B ≫ (αᵣ M (𝟙_ ℬ) B).inv ≫ M ⊴ᵣ (λ_ B).hom
    simp
  right_unitality B := by
    ext M
    change 𝟙 _ = (ρᵣ[ℬ] (M ⊙ᵣ B)).inv ≫ (αᵣ M B (𝟙_ ℬ)).inv ≫ M ⊴ᵣ (ρ_ B).hom
    simp

/-- **Proposition 6.4**: `F : ℬ ⥤ End_𝒜(𝒱)^rev` is a monoidal functor. -/
instance functorMonoidal : h.functor.Monoidal := h.coreMonoidal.toMonoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

@[simp] lemma functor_μ_nat_app (B B' : ℬ) (M : V) :
    (μ h.functor B B').nat.app M = (αᵣ M B B').inv := rfl

@[simp] lemma functor_δ_nat_app (B B' : ℬ) (M : V) :
    (δ h.functor B B').nat.app M = (αᵣ M B B').hom := rfl

@[simp] lemma functor_ε_nat_app (M : V) : (ε h.functor).nat.app M = (ρᵣ[ℬ] M).inv := rfl

@[simp] lemma functor_η_nat_app (M : V) : (η h.functor).nat.app M = (ρᵣ[ℬ] M).hom := rfl

section

attribute [local instance] endofunctorMonoidalCategory

/-- Compatibility with Mathlib: the structure maps of the monoidal functor `h.functor` are
those of `curriedActionMonoidal : (curriedAction ℬ V).Monoidal`. -/
lemma functor_μ_nat (B B' : ℬ) : (μ h.functor B B').nat = μ (curriedAction ℬ V) B B' := by
  ext M
  rfl

/-- Compatibility with Mathlib: the unit of the monoidal functor `h.functor` is that of
`curriedActionMonoidal : (curriedAction ℬ V).Monoidal`. -/
lemma functor_ε_nat : (ε h.functor).nat = ε (curriedAction ℬ V) := by
  ext M
  rfl

end

end functor

end CommutingAction

end CatSW

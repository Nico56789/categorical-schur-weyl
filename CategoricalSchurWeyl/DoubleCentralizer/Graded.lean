/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.DoubleCentralizer.Main
public import CategoricalSchurWeyl.TwoRep.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Widesubcategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Graded strongly equivariant functors (paper, Section 7.1, abstract layer)

Section 7.1 of the paper ("Keeping track of the grading") refines Theorem A to a statement about
*graded* categories.  This file contains the part of that refinement which does not depend on
singular Soergel bimodules.

## Gradings on morphisms

* `HomGrading C`: a preadditive category `C` whose morphisms carry a notion of *homogeneous of
  degree `d`* (`IsDeg f d`), stable under identities (degree `0`), composition (degrees add),
  zero, sums, and inverses (degree `-d`).  In the paper, `C` is a category of graded bimodules
  with morphisms of all degrees (finite sums of homogeneous maps), and `IsDeg f d` means that
  `f` is homogeneous of degree `d`.
* `HomGrading.MonoidalCompat C`: compatibility with a monoidal structure (whiskerings preserve
  degrees, associators and unitors have degree `0`).
* `Deg0 C`: the wide subcategory of degree-`0` morphisms (the paper's `C^gr`: "same objects, only
  degree-zero morphisms"), a monoidal category when `C` is.

## Graded strongly equivariant functors

For a 2-representation datum `D` on a graded category `𝒱`:

* `KMData.IsGradedDatum D`: `E_i` and `F_i` preserve degrees, every object is a finite sum of
  objects of a single weight (with degree-`0` structure maps), and on an object of weight `λ` the
  cap `ε_i` and the cup `η_i` occurring in the mate (the latter at weight `λ - α_i`) have opposite
  degrees.  (Paper: "On the weight space of weight `λ`, the cup and cap occurring in the mate have
  degrees `1+⟨λ-α_i,α_i^∨⟩` and `1-⟨λ,α_i^∨⟩`, respectively.  These add up to zero.")
* `StrEquivEnd.IsGraded G` (**definition in §7.1**): `G` preserves the degrees of homogeneous
  morphisms (of all degrees) and the components of the `ζ_i` have degree zero.
* `StrEquivEnd.IsGraded.ζ'_hom_deg`: then `ζ'_i` also has degree zero (paper, §7.1), and so
  has `ζ_{G,W}` for every word `W` (`IsGraded.ζW_hom_deg`).
* `StrEquivEnd.transport G F e`: the strongly equivariant structure of `G` transported along a
  natural isomorphism `e : G ≅ F` (used to equip the grading shift of `𝒱` with its canonical
  strongly equivariant structure); `IsGraded.transport`.
* `EndGr D`: the category `End^gr_𝒜(𝒱)` of graded strongly equivariant endofunctors, with
  strongly equivariant natural transformations whose components have degree zero; it is a
  monoidal category (a monoidal full subcategory of `StrEquivEnd D`, then a monoidal wide
  subcategory).

## The graded functor and the abstract graded Theorem A

* `GradedFunctorHyp Φ`: for `Φ : ℬ ⥤ StrEquivEnd D`, every `Φ(B)` is graded, `Φ` maps degree-`0`
  morphisms to transformations with degree-`0` components, and the monoidal structure maps of `Φ`
  have degree-`0` components.
* `Φgr Φ hΦ : Deg0 ℬ ⥤ EndGr D`, a monoidal functor.
* `Φgr_faithful`, `Φgr_full` (full faithfulness, paper: "`η` has degree zero if and only if `g`
  does").
* `StrEquivEnd.Hom.isDeg_app_of_retracts` (**degree propagation**): a strongly equivariant natural
  transformation between graded functors whose component at a generator `R₀` has degree `0` has
  all components of degree `0`, provided every object is a *graded* retract-sum of objects
  `W(R₀)`.  This fills in the argument "by naturality with respect to the shift maps, the same holds
  on shifts of these objects.  It therefore holds on finite direct sums and on graded direct
  summands" of the paper.
* `exists_iso_of_generator_app`: a strengthening of `nonempty_iso_of_generator` which records the
  component at `R₀` of the isomorphism `Φ(B) ≅ G`.
* `Φgr_essSurj`, `Φgr_isEquivalence`: essential surjectivity and equivalence.
-/

@[expose] public section

namespace CatSW

open CategoryTheory MonoidalCategory

universe w v u

/-! ## Gradings on the morphisms of a preadditive category -/

/-- A *grading on morphisms* of a preadditive category: a predicate `IsDeg f d`
("`f` is homogeneous of degree `d`"), stable under identities (degree `0`), composition
(degrees add), zero, sums and inverses. -/
class HomGrading (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- `IsDeg f d`: the morphism `f` is homogeneous of degree `d`. -/
  IsDeg : ∀ {M N : C}, (M ⟶ N) → ℤ → Prop
  isDeg_id : ∀ M : C, IsDeg (𝟙 M) 0
  isDeg_comp : ∀ {M N P : C} {f : M ⟶ N} {g : N ⟶ P} {d e : ℤ},
    IsDeg f d → IsDeg g e → IsDeg (f ≫ g) (d + e)
  isDeg_zero : ∀ {M N : C} (d : ℤ), IsDeg (0 : M ⟶ N) d
  isDeg_add : ∀ {M N : C} {f g : M ⟶ N} {d : ℤ}, IsDeg f d → IsDeg g d → IsDeg (f + g) d
  isDeg_inv : ∀ {M N : C} (e : M ≅ N) {d : ℤ}, IsDeg e.hom d → IsDeg e.inv (-d)

export HomGrading (IsDeg)

namespace HomGrading

variable {C : Type u} [Category.{v} C] [Preadditive C] [HomGrading C]

lemma isDeg_of_eq {M N : C} {f : M ⟶ N} {d e : ℤ} (h : IsDeg f d) (hde : d = e) : IsDeg f e :=
  hde ▸ h

lemma isDeg_comp₀ {M N P : C} {f : M ⟶ N} {g : N ⟶ P} (hf : IsDeg f 0) (hg : IsDeg g 0) :
    IsDeg (f ≫ g) 0 := by
  simpa using isDeg_comp hf hg

lemma isDeg_comp' {M N P : C} {f : M ⟶ N} {g : N ⟶ P} {d e c : ℤ} (hf : IsDeg f d)
    (hg : IsDeg g e) (h : d + e = c) : IsDeg (f ≫ g) c :=
  isDeg_of_eq (isDeg_comp hf hg) h

lemma isDeg_sum {M N : C} {ι : Type*} (s : Finset ι) {f : ι → (M ⟶ N)} {d : ℤ}
    (hf : ∀ j ∈ s, IsDeg (f j) d) : IsDeg (∑ j ∈ s, f j) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDeg_zero (M := M) (N := N) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma isDeg_inv₀ {M N : C} (e : M ≅ N) (h : IsDeg e.hom 0) : IsDeg e.inv 0 := by
  simpa using isDeg_inv e h

/-- Morphisms out of a zero object are homogeneous of every degree. -/
lemma isDeg_of_isZero_src {M N : C} (hM : Limits.IsZero M) (f : M ⟶ N) (d : ℤ) : IsDeg f d := by
  rw [hM.eq_of_src f 0]; exact isDeg_zero d

/-- Morphisms into a zero object are homogeneous of every degree. -/
lemma isDeg_of_isZero_tgt {M N : C} (hN : Limits.IsZero N) (f : M ⟶ N) (d : ℤ) : IsDeg f d := by
  rw [hN.eq_of_tgt f 0]; exact isDeg_zero d

/-- Compatibility of a grading on morphisms with a monoidal structure: whiskerings preserve
degrees, and the associators and unitors have degree `0`. -/
class MonoidalCompat (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [HomGrading C] : Prop where
  whiskerLeft : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z) (d : ℤ), IsDeg f d → IsDeg (X ◁ f) d
  whiskerRight : ∀ {X Y : C} (f : X ⟶ Y) (Z : C) (d : ℤ), IsDeg f d → IsDeg (f ▷ Z) d
  associator : ∀ X Y Z : C, IsDeg (α_ X Y Z).hom 0
  leftUnitor : ∀ X : C, IsDeg (λ_ X).hom 0
  rightUnitor : ∀ X : C, IsDeg (ρ_ X).hom 0

/-! ### The degree-`0` subcategory -/

variable (C) in
/-- The morphism property "homogeneous of degree `0`". -/
def deg0 : MorphismProperty C := fun _ _ f => IsDeg f 0

instance : (deg0 C).IsMultiplicative where
  id_mem M := isDeg_id M
  comp_mem _ _ hf hg := isDeg_comp₀ hf hg

section Monoidal

variable [MonoidalCategory C] [MonoidalCompat C]

instance : (deg0 C).IsMonoidal where
  whiskerLeft X _ _ g hg := MonoidalCompat.whiskerLeft X g 0 hg
  whiskerRight f hf Y := MonoidalCompat.whiskerRight f Y 0 hf

instance : (deg0 C).IsMonoidalStable where
  associator_hom_mem X Y Z := MonoidalCompat.associator X Y Z
  associator_inv_mem X Y Z := isDeg_inv₀ _ (MonoidalCompat.associator X Y Z)
  leftUnitor_hom_mem X := MonoidalCompat.leftUnitor X
  leftUnitor_inv_mem X := isDeg_inv₀ _ (MonoidalCompat.leftUnitor X)
  rightUnitor_hom_mem X := MonoidalCompat.rightUnitor X
  rightUnitor_inv_mem X := isDeg_inv₀ _ (MonoidalCompat.rightUnitor X)

end Monoidal

end HomGrading

open HomGrading

variable (C : Type u) [Category.{v} C] [Preadditive C] [HomGrading C] in
/-- The category `C^gr` (paper, §7.1): the same objects as `C`, only morphisms of degree zero.
It is monoidal when the grading is compatible with a monoidal structure on `C`
(Mathlib's monoidal structure on wide subcategories). -/
abbrev Deg0 := WideSubcategory (deg0 C)

/-! ## Graded 2-representation data and graded strongly equivariant functors -/

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V] [HomGrading V]

/-- A 2-representation datum on a category with graded morphisms is *graded* if

* `E_i`, `F_i` preserve the degrees of homogeneous morphisms;
* every object is a finite sum of objects of a single weight, with degree-`0` structure maps
  (paper: `𝒱 = ⨁_λ 𝒱_λ`);
* on an object `M` of weight `λ`, the cap `ε_i` at `M` and the cup `η_i` at objects of the
  weight `μ = λ - α_i` of `F_i M` have opposite degrees (paper, §7.1: "the cup and cap occurring
  in the mate have degrees `1+⟨λ-α_i,α_i^∨⟩` and `1-⟨λ,α_i^∨⟩`; these add up to zero").

Only these properties of the datum enter the definition of graded strongly equivariant functors
and the proof that `ζ'_i` has degree zero; the dots and crossings play no role. -/
structure KMData.IsGradedDatum (D : KMData k I Λ V) : Prop where
  E_deg : ∀ (i : I) {M N : V} (f : M ⟶ N) (d : ℤ), IsDeg f d → IsDeg ((D.E i).map f) d
  F_deg : ∀ (i : I) {M N : V} (f : M ⟶ N) (d : ℤ), IsDeg f d → IsDeg ((D.F i).map f) d
  wt_decomp : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (N : ι → V) (lam : ι → Λ)
    (p : ∀ j, M ⟶ N j) (q : ∀ j, N j ⟶ M), (∀ j, D.wt (lam j) (N j)) ∧ (∀ j, IsDeg (p j) 0) ∧
      (∀ j, IsDeg (q j) 0) ∧ ∑ j, p j ≫ q j = 𝟙 M
  cup_cap : ∀ (i : I) (lam : Λ) (M : V), D.wt lam M → ∃ (mu : Λ) (a : ℤ),
    D.wt mu ((D.F i).obj M) ∧ IsDeg ((D.ε i).app M) (-a) ∧
      ∀ N : V, D.wt mu N → IsDeg ((D.η i).app N) a

/-! ### Degree-preserving functors -/

/-- A functor `V ⥤ V` *preserves degrees* if it maps homogeneous morphisms of degree `d` to
homogeneous morphisms of degree `d`, for all `d`. -/
def PreservesDeg (F : V ⥤ V) : Prop :=
  ∀ {M N : V} (f : M ⟶ N) (d : ℤ), IsDeg f d → IsDeg (F.map f) d

lemma PreservesDeg.id : PreservesDeg (𝟭 V) := fun _ _ h => h

lemma PreservesDeg.comp {F F' : V ⥤ V} (hF : PreservesDeg F) (hF' : PreservesDeg F') :
    PreservesDeg (F ⋙ F') := fun f d h => hF' _ d (hF f d h)

omit [HomGrading V] in
/-- A natural transformation between additive functors, evaluated at an object `M` written as a
retract-sum `∑ p_j ≫ q_j = 𝟙 M` of objects `N_j`. -/
lemma natTrans_app_eq_sum {F₁ F₂ : V ⥤ V} [F₁.Additive] (θ : F₁ ⟶ F₂) {M : V} {ι : Type}
    [Fintype ι] (N : ι → V) (p : ∀ j, M ⟶ N j) (q : ∀ j, N j ⟶ M)
    (h : ∑ j, p j ≫ q j = 𝟙 M) :
    θ.app M = ∑ j, F₁.map (p j) ≫ θ.app (N j) ≫ F₂.map (q j) := by
  conv_lhs => rw [← Category.id_comp (θ.app M), ← F₁.map_id, ← h, F₁.map_sum,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F₁.map_comp, Category.assoc, θ.naturality]

/-- Degree propagation along retract-sums with homogeneous structure maps of opposite degrees. -/
lemma isDeg_app_of_sum {F₁ F₂ : V ⥤ V} [F₁.Additive] (hF₁ : PreservesDeg F₁)
    (hF₂ : PreservesDeg F₂) (θ : F₁ ⟶ F₂) {M : V} {ι : Type} [Fintype ι] (N : ι → V)
    (p : ∀ j, M ⟶ N j) (q : ∀ j, N j ⟶ M) (t : ι → ℤ) (hp : ∀ j, IsDeg (p j) (t j))
    (hq : ∀ j, IsDeg (q j) (-t j)) (h : ∑ j, p j ≫ q j = 𝟙 M)
    (hθ : ∀ j, IsDeg (θ.app (N j)) 0) : IsDeg (θ.app M) 0 := by
  rw [natTrans_app_eq_sum θ N p q h]
  refine isDeg_sum _ fun j _ => isDeg_comp' (hF₁ _ _ (hp j))
    (isDeg_comp' (hθ j) (hF₂ _ _ (hq j)) rfl) (by omega)

namespace KMData.IsGradedDatum

variable {D : KMData k I Λ V} (hD : D.IsGradedDatum)
include hD

lemma E_preservesDeg (i : I) : PreservesDeg (D.E i) := hD.E_deg i

lemma F_preservesDeg (i : I) : PreservesDeg (D.F i) := hD.F_deg i

/-- The functor of a word preserves degrees. -/
lemma word_preservesDeg (W : Word I) : PreservesDeg (W.functor D) := by
  induction W with
  | one => exact PreservesDeg.id
  | E i => exact hD.E_preservesDeg i
  | F i => exact hD.F_preservesDeg i
  | comp W W' ihW ihW' => exact PreservesDeg.comp ihW' ihW

end KMData.IsGradedDatum

namespace StrEquivEnd

variable {D : KMData k I Λ V}

/-- **Definition (paper, §7.1).** A strongly equivariant endofunctor `(G, ζ)` is *graded* if `G`
preserves the degrees of homogeneous morphisms (of all degrees: `G` is still defined on morphisms
of all degrees) and the components of the `ζ_i` have degree zero. -/
structure IsGraded (G : StrEquivEnd D) : Prop where
  map_deg : ∀ {M N : V} (f : M ⟶ N) (d : ℤ), IsDeg f d → IsDeg (G.G.map f) d
  ζ_deg : ∀ (i : I) (M : V), IsDeg ((G.ζ i).hom.app M) 0

namespace IsGraded

variable {G : StrEquivEnd D} (hG : G.IsGraded)
include hG

lemma ζ_inv_deg (i : I) (M : V) : IsDeg ((G.ζ i).inv.app M) 0 :=
  isDeg_inv₀ ((G.ζ i).app M) (hG.ζ_deg i M)

lemma preservesDeg : PreservesDeg G.G := hG.map_deg

variable (hD : D.IsGradedDatum)
include hD

/-- The mate `ζ̄_i` of a graded strongly equivariant functor has degree-zero components
(paper, §7.1: on weight `λ` it is `cap ∘ ζ_i ∘ cup` with cup and cap of opposite degrees; in
general one decomposes an object into its weight components). -/
lemma mate_deg (i : I) (M : V) : IsDeg ((G.mate i).app M) 0 := by
  have hwt : ∀ (lam : Λ) (M : V), D.wt lam M → IsDeg ((G.mate i).app M) 0 := by
    intro lam M hM
    obtain ⟨mu, a, hFM, hε, hη⟩ := hD.cup_cap i lam M hM
    rw [mate_app]
    exact isDeg_comp' (hη _ (G.map_wt mu _ hFM))
      (isDeg_comp' (hD.F_deg i _ 0 (hG.ζ_deg i _)) (hD.F_deg i _ _ (hG.map_deg _ _ hε)) rfl)
      (by omega)
  obtain ⟨ι, _, N, lam, p, q, hN, hp, hq, hsum⟩ := hD.wt_decomp M
  exact isDeg_app_of_sum (PreservesDeg.comp (hD.F_preservesDeg i) hG.preservesDeg)
    (PreservesDeg.comp hG.preservesDeg (hD.F_preservesDeg i)) (G.mate i) N p q (fun _ => 0)
    (fun j => hp j) (fun j => by simpa using hq j) hsum (fun j => hwt _ _ (hN j))

/-- `ζ'_i = ζ̄_i⁻¹` has degree-zero components (paper, §7.1: "so `ζ'_i` also has degree zero"). -/
lemma ζ'_hom_deg (i : I) (M : V) : IsDeg ((G.ζ' i).hom.app M) 0 := by
  have h := isDeg_inv₀ ((G.ζ' i).app M).symm (by
    change IsDeg ((G.mate i).app M) 0
    exact hG.mate_deg hD i M)
  simpa using h

lemma ζ'_inv_deg (i : I) (M : V) : IsDeg ((G.ζ' i).inv.app M) 0 :=
  isDeg_inv₀ ((G.ζ' i).app M) (hG.ζ'_hom_deg hD i M)

/-- `ζ_{G,W}` has degree-zero components for every word `W`. -/
lemma ζW_hom_deg (W : Word I) (M : V) : IsDeg ((G.ζW W).hom.app M) 0 := by
  induction W generalizing M with
  | one => simpa using isDeg_id (G.G.obj M)
  | E i => exact hG.ζ_deg i M
  | F i => exact hG.ζ'_hom_deg hD i M
  | comp W W' ihW ihW' =>
    rw [ζW_comp_hom_app]
    exact isDeg_comp₀ (hD.word_preservesDeg W _ _ (ihW' M)) (ihW _)

lemma ζW_inv_deg (W : Word I) (M : V) : IsDeg ((G.ζW W).inv.app M) 0 :=
  isDeg_inv₀ ((G.ζW W).app M) (hG.ζW_hom_deg hD W M)

end IsGraded

/-- The identity functor is graded. -/
lemma isGraded_tensorUnit : (𝟙_ (StrEquivEnd D)).IsGraded where
  map_deg _ _ h := h
  ζ_deg i M := by simpa using isDeg_id (C := V) _

/-- The composite of graded strongly equivariant functors is graded. -/
lemma IsGraded.tensor {G H : StrEquivEnd D} (hG : G.IsGraded) (hH : H.IsGraded) :
    (G ⊗ H).IsGraded where
  map_deg f d h := hH.map_deg _ d (hG.map_deg f d h)
  ζ_deg i M := by
    rw [tensorObj_ζ_hom_app]
    exact isDeg_comp₀ (hH.ζ_deg i _) (hH.map_deg _ 0 (hG.ζ_deg i M))

/-! ### Degree propagation -/

/-- **Degree propagation.**  Let `θ : G ⟶ H` be a strongly equivariant natural transformation
between graded strongly equivariant functors, and `R₀` an object such that every object `M` is a
*graded* retract-sum of objects `W_j(R₀)` (`inc_j : M ⟶ W_j(R₀)` of degree `t_j`,
`pr_j : W_j(R₀) ⟶ M` of degree `-t_j`, `∑ inc_j ≫ pr_j = 𝟙`).  If `θ_{R₀}` has degree `0`, then
all components of `θ` have degree `0`.

Proof: `θ_{W R₀} = ζ_{G,W}⁻¹ ∘ W(θ_{R₀}) ∘ ζ_{H,W}` (`Hom.commW`) has degree `0`, and
`θ_M = ∑_j G(inc_j) ≫ θ_{W_j R₀} ≫ H(pr_j)` by naturality.  This is the precise form of the
paper's argument "by naturality with respect to the shift maps, the same holds on shifts of these
objects.  It therefore holds on finite direct sums and on graded direct summands" (proof of
Theorem 7.2): shifts, finite direct sums and graded summands are all encoded in the graded
retract-sum presentation. -/
theorem Hom.isDeg_app_of_retracts (hD : D.IsGradedDatum) {G H : StrEquivEnd D}
    (hG : G.IsGraded) (hH : H.IsGraded) (θ : G ⟶ H) (R₀ : V) (h₀ : IsDeg (θ.nat.app R₀) 0)
    (h_gen : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M)
      (t : ι → ℤ), (∀ j, IsDeg (inc j) (t j)) ∧ (∀ j, IsDeg (pr j) (-t j)) ∧
        ∑ j, inc j ≫ pr j = 𝟙 M)
    (M : V) : IsDeg (θ.nat.app M) 0 := by
  have hW : ∀ W : Word I, IsDeg (θ.nat.app ((W.functor D).obj R₀)) 0 := by
    intro W
    have h := Hom.commW θ W R₀
    have h' : θ.nat.app ((W.functor D).obj R₀) =
        (G.ζW W).inv.app R₀ ≫ (W.functor D).map (θ.nat.app R₀) ≫ (H.ζW W).hom.app R₀ := by
      rw [← h, Iso.inv_hom_id_app_assoc]
    rw [h']
    exact isDeg_comp₀ (hG.ζW_inv_deg hD W R₀)
      (isDeg_comp₀ (hD.word_preservesDeg W _ 0 h₀) (hH.ζW_hom_deg hD W R₀))
  obtain ⟨ι, _, W, inc, pr, t, hinc, hpr, hsum⟩ := h_gen M
  exact isDeg_app_of_sum hG.preservesDeg hH.preservesDeg θ.nat _ inc pr t hinc hpr hsum
    (fun j => hW (W j))

end StrEquivEnd

/-! ### Transport of a strongly equivariant structure along a natural isomorphism -/

namespace StrEquivEnd

variable {D : KMData k I Λ V}

/-- The equivariant structure transported along `e : G ≅ F`:
`E_i F ⟶ E_i G ⟶ G E_i ⟶ F E_i`. -/
def transportζ (G : StrEquivEnd D) {F : V ⥤ V} (e : G.G ≅ F) (i : I) :
    F ⋙ D.E i ≅ D.E i ⋙ F :=
  Functor.isoWhiskerRight e.symm (D.E i) ≪≫ G.ζ i ≪≫ Functor.isoWhiskerLeft (D.E i) e

omit [HomGrading V] in
@[simp] lemma transportζ_hom_app (G : StrEquivEnd D) {F : V ⥤ V} (e : G.G ≅ F) (i : I) (M : V) :
    (G.transportζ e i).hom.app M =
      (D.E i).map (e.inv.app M) ≫ (G.ζ i).hom.app M ≫ e.hom.app ((D.E i).obj M) := by
  simp [transportζ]

omit [HomGrading V] in
lemma mateEquiv_transportζ_app (G : StrEquivEnd D) {F : V ⥤ V} (e : G.G ≅ F) (i : I) (M : V) :
    (mateEquiv (D.adj i) (D.adj i) (G.transportζ e i).hom).app M =
      e.inv.app ((D.F i).obj M) ≫ (G.mate i).app M ≫ (D.F i).map (e.hom.app M) := by
  rw [mate_app]
  have h₁ := (D.η i).naturality (e.inv.app ((D.F i).obj M))
  have h₂ := e.hom.naturality ((D.ε i).app M)
  dsimp at h₁ h₂
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.id_obj, Functor.comp_map, Category.id_comp, Category.comp_id, transportζ_hom_app,
    Functor.map_comp, Category.assoc, Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app]
  rw [reassoc_of% h₁]
  congr 2
  simp only [← Functor.map_comp]
  congr 1
  rw [← h₂]

/-- Transport of a strongly equivariant endofunctor `G` along a natural isomorphism
`e : G ≅ F` to an additive `k`-linear functor `F`. -/
def transport (G : StrEquivEnd D) (F : V ⥤ V) [F.Additive] [F.Linear k] (e : G.G ≅ F) :
    StrEquivEnd D where
  G := F
  additive := inferInstance
  linear := inferInstance
  map_wt lam M h := (D.wt lam).prop_of_iso (e.app M) (G.map_wt lam M h)
  ζ := G.transportζ e
  isIso_mate i := by
    have : ∀ M, IsIso ((mateEquiv (D.adj i) (D.adj i) (G.transportζ e i).hom).app M) := by
      intro M
      rw [mateEquiv_transportζ_app]
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  dot i M := by
    have h₁ := e.hom.naturality ((D.x i).app M)
    have h₂ := (D.x i).naturality (e.inv.app M)
    simp only [transportζ_hom_app, Category.assoc, ← h₁, reassoc_of% (G.dot i M)]
    rw [← reassoc_of% h₂]
  cross i j M := by
    have h₁ := e.hom.naturality ((D.τ i j).app M)
    have h₂ := (D.τ i j).naturality (e.inv.app M)
    dsimp at h₁ h₂
    have c₁ : (D.E i).map (e.hom.app ((D.E j).obj M)) ≫ (D.E i).map (e.inv.app ((D.E j).obj M))
        = 𝟙 _ := by rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    have c₂ : (D.E j).map (e.hom.app ((D.E i).obj M)) ≫ (D.E j).map (e.inv.app ((D.E i).obj M))
        = 𝟙 _ := by rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    simp only [transportζ_hom_app, Functor.map_comp, Category.assoc]
    rw [reassoc_of% c₁, reassoc_of% c₂, ← h₁, reassoc_of% (G.cross i j M), reassoc_of% h₂]

omit [HomGrading V] in
@[simp] lemma transport_G (G : StrEquivEnd D) (F : V ⥤ V) [F.Additive] [F.Linear k]
    (e : G.G ≅ F) : (G.transport F e).G = F := rfl

/-- The isomorphism `G ≅ G.transport F e` (with underlying natural isomorphism `e`). -/
def transportIso (G : StrEquivEnd D) (F : V ⥤ V) [F.Additive] [F.Linear k] (e : G.G ≅ F) :
    G ≅ G.transport F e :=
  isoMk e fun i M => by
    change _ = _ ≫ (D.E i).map (e.inv.app M) ≫ (G.ζ i).hom.app M ≫ e.hom.app ((D.E i).obj M)
    simp [← Functor.map_comp_assoc]

omit [HomGrading V] in
@[simp] lemma transportIso_hom_nat (G : StrEquivEnd D) (F : V ⥤ V) [F.Additive] [F.Linear k]
    (e : G.G ≅ F) : (G.transportIso F e).hom.nat = e.hom := rfl

omit [HomGrading V] in
@[simp] lemma transportIso_inv_nat (G : StrEquivEnd D) (F : V ⥤ V) [F.Additive] [F.Linear k]
    (e : G.G ≅ F) : (G.transportIso F e).inv.nat = e.inv := rfl

/-- The transport of a graded functor along a degree-`0` isomorphism to a degree-preserving
functor is graded. -/
lemma IsGraded.transport (hD : D.IsGradedDatum) {G : StrEquivEnd D} (hG : G.IsGraded)
    {F : V ⥤ V} [F.Additive] [F.Linear k] (hF : PreservesDeg F) (e : G.G ≅ F)
    (he : ∀ M, IsDeg (e.hom.app M) 0) : (G.transport F e).IsGraded where
  map_deg := hF
  ζ_deg i M := by
    change IsDeg ((G.transportζ e i).hom.app M) 0
    rw [transportζ_hom_app]
    exact isDeg_comp₀ (hD.E_deg i _ 0 (isDeg_inv₀ (e.app M) (he M)))
      (isDeg_comp₀ (hG.ζ_deg i M) (he _))

end StrEquivEnd

/-! ## The category `End^gr_𝒜(𝒱)` -/

section EndGr

variable (D : KMData k I Λ V)

/-- The property "graded" of strongly equivariant endofunctors. -/
def gradedObj : ObjectProperty (StrEquivEnd D) := fun G => G.IsGraded

instance : (gradedObj D).IsMonoidal where
  prop_unit := StrEquivEnd.isGraded_tensorUnit
  prop_tensor _ _ h h' := StrEquivEnd.IsGraded.tensor h h'

/-- The property "all components have degree `0`" of strongly equivariant natural
transformations between graded functors. -/
def gradedMor : MorphismProperty (gradedObj D).FullSubcategory :=
  fun _ _ θ => ∀ M : V, IsDeg (θ.hom.nat.app M) 0

instance : (gradedMor D).IsMultiplicative where
  id_mem _ _ := isDeg_id (C := V) _
  comp_mem _ _ hf hg M := isDeg_comp₀ (hf M) (hg M)

instance : (gradedMor D).IsMonoidal where
  whiskerLeft X _ _ _ hg M := hg (X.obj.G.obj M)
  whiskerRight _ hf Y M := Y.property.map_deg _ 0 (hf M)

instance : (gradedMor D).IsMonoidalStable where
  associator_hom_mem _ _ _ _ := isDeg_id (C := V) _
  associator_inv_mem _ _ _ _ := isDeg_id (C := V) _
  leftUnitor_hom_mem _ _ := isDeg_id (C := V) _
  leftUnitor_inv_mem _ _ := isDeg_id (C := V) _
  rightUnitor_hom_mem _ _ := isDeg_id (C := V) _
  rightUnitor_inv_mem _ _ := isDeg_id (C := V) _

/-- **The category `End^gr_𝒜(𝒱)`** (paper, §7.1, in the reversed convention of
`StrEquivEnd D`, i.e. `End^gr_𝒜(𝒱)^rev`): graded strongly equivariant endofunctors, with
strongly equivariant natural transformations whose components have degree zero.  It is a monoidal
category (composition of functors). -/
abbrev EndGr := WideSubcategory (gradedMor D)

/-- The forgetful functor `End^gr_𝒜(𝒱) ⥤ End_𝒜(𝒱)`. -/
abbrev EndGr.forget : EndGr D ⥤ StrEquivEnd D :=
  wideSubcategoryInclusion (gradedMor D) ⋙ (gradedObj D).ι

instance : (wideSubcategoryInclusion (gradedMor D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

instance : (EndGr.forget D).Faithful := inferInstanceAs
  (wideSubcategoryInclusion (gradedMor D) ⋙ (gradedObj D).ι).Faithful

/-- The forgetful functor `End^gr_𝒜(𝒱) ⥤ End_𝒜(𝒱)` is monoidal. -/
instance : (EndGr.forget D).Monoidal := inferInstanceAs
  (wideSubcategoryInclusion (gradedMor D) ⋙ (gradedObj D).ι).Monoidal

end EndGr

/-! ## The graded functor `Φ^gr : ℬ^gr ⥤ End^gr_𝒜(𝒱)` -/

section Φgr

variable {D : KMData k I Λ V} {pairing : Λ → I → ℤ} {ℬ : Type*} [Category ℬ] [Preadditive ℬ]
  [HomGrading ℬ]

/-- Hypotheses on `Φ : ℬ ⥤ End_𝒜(𝒱)` under which it induces a functor between the graded
categories: every `Φ(B)` is graded, and `Φ` maps degree-`0` morphisms to natural transformations
with degree-`0` components. -/
structure GradedFunctorHyp (Φ : ℬ ⥤ StrEquivEnd D) : Prop where
  obj_graded : ∀ B : ℬ, (Φ.obj B).IsGraded
  map_deg : ∀ {B B' : ℬ} (f : B ⟶ B'), IsDeg f 0 → ∀ M : V, IsDeg ((Φ.map f).nat.app M) 0

/-- The functor `Φ^gr : ℬ^gr ⥤ End^gr_𝒜(𝒱)` induced by `Φ`. -/
@[simps]
def Φgr (Φ : ℬ ⥤ StrEquivEnd D) (hΦ : GradedFunctorHyp Φ) : Deg0 ℬ ⥤ EndGr D where
  obj B := ⟨⟨Φ.obj B.obj, hΦ.obj_graded B.obj⟩⟩
  map f := ⟨ObjectProperty.homMk (Φ.map f.hom), hΦ.map_deg f.hom f.property⟩
  map_id B := by
    ext1; ext1
    exact Φ.map_id B.obj
  map_comp f g := by
    ext1; ext1
    exact Φ.map_comp f.hom g.hom

variable (Φ : ℬ ⥤ StrEquivEnd D) (hΦ : GradedFunctorHyp Φ)

/-- `Φ^gr` followed by the forgetful functor is `Φ` on `ℬ^gr`. -/
lemma Φgr_comp_forget :
    Φgr Φ hΦ ⋙ EndGr.forget D = wideSubcategoryInclusion (HomGrading.deg0 ℬ) ⋙ Φ := rfl

/-- `Φ^gr` is faithful if `Φ` is. -/
theorem Φgr_faithful [Φ.Faithful] : (Φgr Φ hΦ).Faithful where
  map_injective {B B'} f g h := by
    ext1
    apply Φ.map_injective
    exact congrArg (fun x => x.hom.hom) h

/-- **Fullness of `Φ^gr`** (paper, proof of Theorem 7.2): if `Φ` is full and a morphism `g` such
that all components of `Φ(g)` have degree `0` has itself degree `0` ("since `η_M = 1_M ⊗ g`, we
see that `η` has degree zero if and only if `g` does"), then `Φ^gr` is full. -/
theorem Φgr_full [Φ.Full]
    (h_deg : ∀ {B B' : ℬ} (f : B ⟶ B'), (∀ M : V, IsDeg ((Φ.map f).nat.app M) 0) → IsDeg f 0) :
    (Φgr Φ hΦ).Full where
  map_surjective {B B'} θ := by
    obtain ⟨f, hf⟩ := Φ.map_surjective θ.hom.hom
    refine ⟨⟨f, h_deg f ?_⟩, ?_⟩
    · intro M
      rw [hf]
      exact θ.property M
    · ext1; ext1
      exact hf

/-! ### Monoidality of `Φ^gr` -/

section Monoidal

variable [MonoidalCategory ℬ] [HomGrading.MonoidalCompat ℬ]

/-- The structure maps of a monoidal functor `Φ : ℬ ⥤ End_𝒜(𝒱)` have degree-`0` components
(paper, proof of Theorem 7.2: "The associativity and unit isomorphisms of Section 6 have degree
zero"). -/
structure GradedMonoidalHyp [Φ.Monoidal] : Prop where
  μ_deg : ∀ (B B' : ℬ) (M : V), IsDeg ((Functor.LaxMonoidal.μ Φ B B').nat.app M) 0
  ε_deg : ∀ M : V, IsDeg ((Functor.LaxMonoidal.ε Φ).nat.app M) 0

variable [Φ.Monoidal]

/-- The monoidal structure of `Φ^gr`, induced by that of `Φ`. -/
noncomputable def Φgr.coreMonoidal (hΦm : GradedMonoidalHyp Φ) : (Φgr Φ hΦ).CoreMonoidal where
  εIso := WideSubcategory.isoMk ((gradedObj D).isoMk (Functor.Monoidal.εIso Φ))
    (fun M => hΦm.ε_deg M)
    (fun M => isDeg_inv₀ (((StrEquivEnd.forget D).mapIso (Functor.Monoidal.εIso Φ)).app M)
      (hΦm.ε_deg M))
  μIso B B' := WideSubcategory.isoMk ((gradedObj D).isoMk (Functor.Monoidal.μIso Φ B.obj B'.obj))
    (fun M => hΦm.μ_deg B.obj B'.obj M)
    (fun M => isDeg_inv₀
      (((StrEquivEnd.forget D).mapIso (Functor.Monoidal.μIso Φ B.obj B'.obj)).app M)
      (hΦm.μ_deg B.obj B'.obj M))
  μIso_hom_natural_left f X := by
    ext1; ext1
    exact Functor.LaxMonoidal.μ_natural_left Φ f.hom X.obj
  μIso_hom_natural_right X f := by
    ext1; ext1
    exact Functor.LaxMonoidal.μ_natural_right Φ X.obj f.hom
  associativity X Y Z := by
    ext1; ext1
    exact Functor.LaxMonoidal.associativity Φ X.obj Y.obj Z.obj
  left_unitality X := by
    ext1; ext1
    exact Functor.LaxMonoidal.left_unitality Φ X.obj
  right_unitality X := by
    ext1; ext1
    exact Functor.LaxMonoidal.right_unitality Φ X.obj

/-- **`Φ^gr` is a monoidal functor** (paper, Theorem 7.2). -/
@[instance_reducible]
noncomputable def Φgr.monoidal (hΦm : GradedMonoidalHyp Φ) : (Φgr Φ hΦ).Monoidal :=
  (Φgr.coreMonoidal Φ hΦ hΦm).toMonoidal

end Monoidal

/-! ### Essential surjectivity -/

omit [HomGrading V] [Preadditive ℬ] [HomGrading ℬ] in
/-- **Abstract Proposition 6.11, with control of the component at `R₀`.**  Same hypotheses as
`nonempty_iso_of_generator`; the isomorphism `Φ(B) ≅ G` constructed in the proof has component
`β` at `R₀`.  (The proof is that of `nonempty_iso_of_generator`.) -/
theorem exists_iso_of_generator_app (Φ : ℬ ⥤ StrEquivEnd D)
    (Z : CentralSystem D) (hZnat : Z.IsNatural)
    (mu0 : Λ) (R₀ : V) (hR₀ : D.wt mu0 R₀)
    (h_gen : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M)
    (h_full : ∀ (W W' : Word I) (φ : (W.functor D).obj R₀ ⟶ (W'.functor D).obj R₀),
      ∃ a : WtFamily D mu0 W W', Diag D pairing Z mu0 W W' a ∧ a R₀ hR₀ = φ)
    (G : StrEquivEnd D) (hG : G.RespectsCentral Z)
    (B : ℬ) (hB : (Φ.obj B).RespectsCentral Z) (β : (Φ.obj B).G.obj R₀ ≅ G.G.obj R₀) :
    ∃ e : Φ.obj B ≅ G, e.hom.nat.app R₀ = β.hom := by
  let P := Φ.obj B
  let θ : ∀ W : Word I, P.G.obj ((W.functor D).obj R₀) ⟶ G.G.obj ((W.functor D).obj R₀) :=
    fun W => (P.ζW W).inv.app R₀ ≫ (W.functor D).map β.hom ≫ (G.ζW W).hom.app R₀
  let θ' : ∀ W : Word I, G.G.obj ((W.functor D).obj R₀) ⟶ P.G.obj ((W.functor D).obj R₀) :=
    fun W => (G.ζW W).inv.app R₀ ≫ (W.functor D).map β.inv ≫ (P.ζW W).hom.app R₀
  have hinv : ∀ W, θ W ≫ θ' W = 𝟙 _ := fun W => by
    simp [θ, θ', ← Functor.map_comp_assoc]
  have hinv' : ∀ W, θ' W ≫ θ W = 𝟙 _ := fun W => by
    simp [θ, θ', ← Functor.map_comp_assoc]
  have hθ : IsNaturalOnWords D R₀ θ := by
    intro W W' φ
    obtain ⟨a, ha, rfl⟩ := h_full W W' φ
    have h1 := P.diag_compat hB hZnat ha R₀ hR₀
    have h2 := Diag.naturality hZnat ha _ _ (P.map_wt mu0 R₀ hR₀) (G.map_wt mu0 R₀ hR₀) β.hom
    have h3 := G.diag_compat hG hZnat ha R₀ hR₀
    have h1' : P.G.map (a R₀ hR₀) =
        (P.ζW W).inv.app R₀ ≫ a _ (P.map_wt mu0 R₀ hR₀) ≫ (P.ζW W').hom.app R₀ := by
      rw [← h1]; simp
    simp only [θ, h1', Category.assoc, Iso.hom_inv_id_app_assoc, h3]
    rw [reassoc_of% h2]
  have dec : ∀ M : V, Decomp D R₀ M := fun M => (Decomp.nonempty_of h_gen M).some
  let e : P.G ≅ G.G := natIsoOfWords θ' hθ hinv hinv' dec
  have he : ∀ W : Word I, e.hom.app ((W.functor D).obj R₀) = θ W :=
    natIsoOfWords_hom_app_word θ' hθ hinv hinv' dec
  refine ⟨StrEquivEnd.isoMk' e fun i M => ?_, ?_⟩
  · let X : P.G ⋙ D.E i ⟶ D.E i ⋙ G.G := (P.ζ i).hom ≫ Functor.whiskerLeft (D.E i) e.hom
    let Y : P.G ⋙ D.E i ⟶ D.E i ⋙ G.G := Functor.whiskerRight e.hom (D.E i) ≫ (G.ζ i).hom
    refine natTrans_app_eq_of_decomp X Y (fun W => ?_) (dec M)
    have hE : e.hom.app ((D.E i).obj ((W.functor D).obj R₀)) = θ (.comp (.E i) W) :=
      he (.comp (.E i) W)
    simp only [X, Y, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, hE, he,
      θ, StrEquivEnd.ζW_comp_hom_app, StrEquivEnd.ζW_comp_inv_app, StrEquivEnd.ζW_E,
      Word.functor_comp, Word.functor_E, Functor.comp_map, Functor.map_comp, Category.assoc,
      Iso.hom_inv_id_app_assoc]
  · refine (he .one).trans ?_
    simp [θ]

/-- **Graded essential surjectivity** (paper, proof of Theorem 7.2, abstract form).  Assume the
hypotheses `ESHyp` of the ungraded abstract Proposition 6.11 and moreover

* `h_img_gr`: every object `M` of weight `μ₀` is isomorphic to `Φ_B(R₀)` by an isomorphism of
  degree `0` (paper: `𝒱_{μ₀} = 𝓑`, `R_{μ₀} ⊗ B ≅ B` in degree `0`);
* `h_gen_gr`: every object is a *graded* retract-sum of objects `W(R₀)` (Lemma 6.8 keeps track
  of the grading).

Then `Φ^gr` is essentially surjective: the isomorphism `η : Φ(B) ≅ G` constructed in the proof
of Proposition 6.11 has degree zero at `R₀` (it is `β` there), hence everywhere by
`StrEquivEnd.Hom.isDeg_app_of_retracts`. -/
theorem Φgr_essSurj (hD : D.IsGradedDatum) {Z : CentralSystem D} {mu0 : Λ} {R₀ : V}
    (hes : ESHyp Φ pairing Z mu0 R₀)
    (h_img_gr : ∀ M : V, D.wt mu0 M →
      ∃ (B : ℬ) (β : (Φ.obj B).G.obj R₀ ≅ M), IsDeg β.hom 0)
    (h_gen_gr : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M)
      (t : ι → ℤ), (∀ j, IsDeg (inc j) (t j)) ∧ (∀ j, IsDeg (pr j) (-t j)) ∧
        ∑ j, inc j ≫ pr j = 𝟙 M) :
    (Φgr Φ hΦ).EssSurj := by
  refine ⟨fun G' => ?_⟩
  obtain ⟨⟨G, hG⟩⟩ := G'
  obtain ⟨B, β, hβ⟩ := h_img_gr (G.G.obj R₀) (G.map_wt mu0 R₀ hes.hR₀)
  obtain ⟨e, he⟩ := exists_iso_of_generator_app Φ Z hes.hZnat mu0 R₀ hes.hR₀ hes.h_gen
    hes.h_full G (hes.hZ G) B (hes.hZ _) β
  have hhom : ∀ M, IsDeg (e.hom.nat.app M) 0 :=
    StrEquivEnd.Hom.isDeg_app_of_retracts hD (hΦ.obj_graded B) hG e.hom R₀ (he ▸ hβ) h_gen_gr
  refine ⟨⟨B⟩, ⟨WideSubcategory.isoMk ((gradedObj D).isoMk e) hhom fun M => ?_⟩⟩
  exact isDeg_inv₀ (((StrEquivEnd.forget D).mapIso e).app M) (hhom M)

/-- **Abstract graded Theorem A** (paper, Theorem 7.2, abstract form): under the hypotheses of
the ungraded abstract Theorem 6.12 (`FFHyp`, `ESHyp`) and their graded strengthenings, `Φ^gr` is
an equivalence of categories. -/
theorem Φgr_isEquivalence (hD : D.IsGradedDatum) {om : Λ} {Rω : V} (hff : FFHyp Φ om Rω)
    (h_deg : ∀ {B B' : ℬ} (f : B ⟶ B'), (∀ M : V, IsDeg ((Φ.map f).nat.app M) 0) → IsDeg f 0)
    {Z : CentralSystem D} {mu0 : Λ} {R₀ : V} (hes : ESHyp Φ pairing Z mu0 R₀)
    (h_img_gr : ∀ M : V, D.wt mu0 M →
      ∃ (B : ℬ) (β : (Φ.obj B).G.obj R₀ ≅ M), IsDeg β.hom 0)
    (h_gen_gr : ∀ M : V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor D).obj R₀) (pr : ∀ j, ((W j).functor D).obj R₀ ⟶ M)
      (t : ι → ℤ), (∀ j, IsDeg (inc j) (t j)) ∧ (∀ j, IsDeg (pr j) (-t j)) ∧
        ∑ j, inc j ≫ pr j = 𝟙 M) :
    (Φgr Φ hΦ).IsEquivalence := by
  have := hff.faithful
  have := hff.full
  have := Φgr_faithful Φ hΦ
  have := Φgr_full Φ hΦ h_deg
  have := Φgr_essSurj Φ hΦ hD hes h_img_gr h_gen_gr
  exact { }

end Φgr

end CatSW

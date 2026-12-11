/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Rings
public import CategoricalSchurWeyl.Graded.TensorSums
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Bott–Samelson bimodules and singular Soergel bimodules (paper, Section 3.2)

Throughout, `S = {s_0, …, s_{m-2}}` is the set of simple reflections of `S_m`, indexed by
`Fin (m - 1)`, and `R^J = Rinv k m J` (Soergel/Rings.lean).  Bimodules are 1-morphisms of the
bicategory `GrAlg k` of graded algebras and graded bimodules (Graded/Bicategory.lean), so that
`M ≫ N` is the tensor product `M ⊗_{R^K} N`.

## Main declarations

* `CatSW.DifferByOne J J'` : `|J △ J'| = 1`; `DifferByOne.cases` (the step is upward
  `J' = J ∪ {s}` or downward `J = J' ∪ {s}`).
* `CatSW.SingExpr m J K` : singular expressions `(J = J_0, J_1, …, J_d = K)`, with
  `append`, `length`, `single`, `sets`.
* `CatSW.stepBimod k m J J'` : the ring `R^{J ∩ J'}` as an `(R^J, R^{J'})`-bimodule.
* `CatSW.BS k e` : the Bott–Samelson bimodule of a singular expression (equation (3.1)).
* `CatSW.IsSingSoergel k m J K` : the objects of the paper's category `^J𝓑^K`;
  `CatSW.SBim k m J K` the corresponding full subcategory (morphisms of all degrees).
* `CatSW.Pℬ k m` : the case `J = K = ∅`, a monoidal subcategory (`instance : (Pℬ k m).IsMonoidal`).

## Main results

* `BSAppendIso e e' : BS k (e.append e') ≅ BS k e ≫ BS k e'` (degree `0`);
* closure properties of `IsSingSoergel` (`of_BS`, `of_iso`, `shift`, `directSum`, `zeroObj`,
  `of_isGradedSummand`, `comp`, `id`);
* `BSSingleIso` : `BS (single h) ≅ stepBimod J J'`;
* `BSClassicalIso` : Remark 3.1 for one step, `BS(∅, {s}, ∅) ≅ R ⊗_{R^s} R`, and
  `classicalExprIso` : Remark 3.1 in general, `BS(∅, {s_1}, ∅, …, {s_r}, ∅) ≅ R ⊗_{R^{s_1}} ⋯ ⊗ R`;
* `BS_lactEqRact`, `IsSingSoergel.lact_eq_ract` : symmetric polynomials act in the same way on the
  left and on the right of a singular Soergel bimodule.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory MvPolynomial

universe u

variable {k : Type u} [CommRing k] {m : ℕ}

/-! ### Subsets differing by one element -/

/-- Two subsets `J, J'` of the simple reflections differ by exactly one element:
`|J △ J'| = 1`. -/
def DifferByOne (J J' : Set (Fin (m - 1))) : Prop :=
  ∃ s, symmDiff J J' = {s}

namespace DifferByOne

variable {J J' : Set (Fin (m - 1))}

lemma symm (h : DifferByOne J J') : DifferByOne J' J := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by rw [symmDiff_comm, hs]⟩

/-- An upward step: adding one simple reflection. -/
lemma insert_right {s : Fin (m - 1)} (hs : s ∉ J) : DifferByOne J (insert s J) := by
  refine ⟨s, ?_⟩
  ext x
  simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact absurd (Or.inr h1) h2
    · tauto
  · rintro rfl; exact Or.inr ⟨Or.inl rfl, hs⟩

/-- A downward step: removing one simple reflection. -/
lemma insert_left {s : Fin (m - 1)} (hs : s ∉ J) : DifferByOne (insert s J) J :=
  (insert_right hs).symm

/-- Every step is either upward (`J' = J ∪ {s}`, `s ∉ J`) or downward (`J = J' ∪ {s}`,
`s ∉ J'`). -/
lemma cases (h : DifferByOne J J') :
    ∃ s, (s ∉ J ∧ J' = insert s J) ∨ (s ∉ J' ∧ J = insert s J') := by
  obtain ⟨s, hs⟩ := h
  have H : ∀ x, (x ∈ J ∧ x ∉ J' ∨ x ∈ J' ∧ x ∉ J) ↔ x = s := fun x => by
    rw [← Set.mem_symmDiff, hs, Set.mem_singleton_iff]
  refine ⟨s, ?_⟩
  by_cases hsJ : s ∈ J
  · have hsJ' : s ∉ J' := by have := (H s).2 rfl; tauto
    refine Or.inr ⟨hsJ', ?_⟩
    ext x
    simp only [Set.mem_insert_iff]
    have := H x
    by_cases hx : x = s
    · subst hx; tauto
    · tauto
  · refine Or.inl ⟨hsJ, ?_⟩
    ext x
    simp only [Set.mem_insert_iff]
    have := H x
    by_cases hx : x = s
    · subst hx; tauto
    · tauto

end DifferByOne

/-! ### Singular expressions -/

/-- A (single-step) singular expression `(J = J_0, J_1, …, J_d = K)`: a sequence of subsets of
the simple reflections in which consecutive subsets differ by exactly one element. -/
inductive SingExpr (m : ℕ) : Set (Fin (m - 1)) → Set (Fin (m - 1)) → Type
  /-- The expression `(J)` of length `0`. -/
  | nil (J : Set (Fin (m - 1))) : SingExpr m J J
  /-- The expression `(J, J', …, K)` obtained by prepending `J` to `(J', …, K)`. -/
  | cons {J J' K : Set (Fin (m - 1))} (h : DifferByOne J J') (e : SingExpr m J' K) : SingExpr m J K

namespace SingExpr

variable {J J' K L : Set (Fin (m - 1))}

/-- Concatenation `(J_0, …, J_d) ∘ (J_d, …, J_{d+d'})` (the common subset is not repeated). -/
def append : {J K L : Set (Fin (m - 1))} → SingExpr m J K → SingExpr m K L → SingExpr m J L
  | _, _, _, nil _, e' => e'
  | _, _, _, cons h e, e' => cons h (append e e')

/-- The length `d` of `(J_0, …, J_d)`. -/
def length : {J K : Set (Fin (m - 1))} → SingExpr m J K → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ e => length e + 1

/-- The expression `(J, J')` of length one. -/
def single (h : DifferByOne J J') : SingExpr m J J' := cons h (nil J')

/-- The list `[J_0, J_1, …, J_d]` of subsets of the expression. -/
def sets : {J K : Set (Fin (m - 1))} → SingExpr m J K → List (Set (Fin (m - 1)))
  | _, _, nil J => [J]
  | _, _, cons (J := J) _ e => J :: sets e

@[simp] lemma nil_append (e' : SingExpr m J K) : (nil J).append e' = e' := rfl

@[simp] lemma cons_append (h : DifferByOne J J') (e : SingExpr m J' K) (e' : SingExpr m K L) :
    (cons h e).append e' = cons h (e.append e') := rfl

@[simp] lemma length_nil : (nil J).length = 0 := rfl

@[simp] lemma length_cons (h : DifferByOne J J') (e : SingExpr m J' K) :
    (cons h e).length = e.length + 1 := rfl

lemma length_append (e : SingExpr m J K) (e' : SingExpr m K L) :
    (e.append e').length = e.length + e'.length := by
  induction e with
  | nil => simp
  | cons h e ih => simp [ih]; omega

@[simp] lemma length_single (h : DifferByOne J J') : (single h).length = 1 := rfl

lemma append_assoc {M : Set (Fin (m - 1))} (e : SingExpr m J K) (e' : SingExpr m K L)
    (e'' : SingExpr m L M) : (e.append e').append e'' = e.append (e'.append e'') := by
  induction e with
  | nil => rfl
  | cons h e ih => simp [ih]

@[simp] lemma sets_nil : (nil J).sets = [J] := rfl

@[simp] lemma sets_cons (h : DifferByOne J J') (e : SingExpr m J' K) :
    (cons h e).sets = J :: e.sets := rfl

/-- The first subset `J_0` occurs in `sets`. -/
lemma start_mem_sets (e : SingExpr m J K) : J ∈ e.sets := by
  cases e <;> simp

/-- The last subset `J_d` occurs in `sets`. -/
lemma end_mem_sets (e : SingExpr m J K) : K ∈ e.sets := by
  induction e with
  | nil => simp
  | cons h e ih => exact List.mem_cons_of_mem _ ih

end SingExpr

/-! ### Bott–Samelson bimodules -/

variable (k m) in
/-- The ring `R^{J ∩ J'}` as a graded `(R^J, R^{J'})`-bimodule (both actions by
multiplication, through the inclusions `R^J, R^{J'} ⊆ R^{J ∩ J'}`).  This is defined for all
`J, J'`; it is a step of a Bott–Samelson bimodule when `DifferByOne J J'`. -/
noncomputable def stepBimod (J J' : Set (Fin (m - 1))) : Rinv k m J ⟶ Rinv k m J' :=
  GrBimod.ofAlgHoms (Rinv.incl Set.inter_subset_left) (Rinv.incl Set.inter_subset_right)

lemma stepBimod_lact_apply (J J' : Set (Fin (m - 1))) (a : Rinv k m J)
    (x : Rinv k m (J ∩ J')) :
    (stepBimod k m J J').lact a x = Rinv.incl Set.inter_subset_left a * x := rfl

lemma stepBimod_ract_apply (J J' : Set (Fin (m - 1))) (b : Rinv k m J')
    (x : Rinv k m (J ∩ J')) :
    (stepBimod k m J J').ract b x = x * Rinv.incl Set.inter_subset_right b :=
  GrBimod.ofAlgHoms_ract_apply _ _ b x

variable (k) in
/-- The Bott–Samelson bimodule (equation (3.1) of the paper)
`BS(J_•) = R^{J_0∩J_1} ⊗_{R^{J_1}} R^{J_1∩J_2} ⊗ ⋯ ⊗_{R^{J_{d-1}}} R^{J_{d-1}∩J_d}`,
an `(R^{J_0}, R^{J_d})`-bimodule; for `d = 0` it is `R^{J_0}` (the identity 1-morphism). -/
noncomputable def BS : {J K : Set (Fin (m - 1))} → SingExpr m J K → (Rinv k m J ⟶ Rinv k m K)
  | _, _, .nil J => 𝟙 (Rinv k m J)
  | _, _, .cons (J := J) (J' := J') _ e => stepBimod k m J J' ≫ BS e

section BSLemmas

variable {J J' K L : Set (Fin (m - 1))}

@[simp] lemma BS_nil (J : Set (Fin (m - 1))) : BS k (SingExpr.nil (m := m) J) = 𝟙 (Rinv k m J) :=
  rfl

@[simp] lemma BS_cons (h : DifferByOne J J') (e : SingExpr m J' K) :
    BS k (SingExpr.cons h e) = stepBimod k m J J' ≫ BS k e := rfl

/-- Concatenation of Bott–Samelson bimodules: `BS(e ∘ e') ≅ BS(e) ⊗ BS(e')`, built from the
unitors and associators of the bicategory `GrAlg k`. -/
noncomputable def BSAppendIso :
    {J K L : Set (Fin (m - 1))} → (e : SingExpr m J K) → (e' : SingExpr m K L) →
      (BS k (e.append e') ≅ BS k e ≫ BS k e')
  | _, _, _, .nil _, e' => (λ_ (BS k e')).symm
  | _, _, _, .cons (J := J) (J' := J') _ e, e' =>
      whiskerLeftIso (stepBimod k m J J') (BSAppendIso e e') ≪≫
        (α_ (stepBimod k m J J') (BS k e) (BS k e')).symm

/-- `BSAppendIso` is homogeneous of degree `0`. -/
lemma BSAppendIso_hom_isHomogeneous :
    {J K L : Set (Fin (m - 1))} → (e : SingExpr m J K) → (e' : SingExpr m K L) →
      (BSAppendIso (k := k) e e').hom.IsHomogeneous 0
  | _, _, _, .nil _, e' => GrAlg.leftUnitor_inv_isHomogeneous (BS k e')
  | _, _, _, .cons _ e, e' =>
      GrBimod.Iso.trans_hom_isHomogeneous₀
        (GrAlg.whiskerLeft_isHomogeneous _ (BSAppendIso_hom_isHomogeneous e e'))
        (GrAlg.associator_inv_isHomogeneous _ _ _)

/-- **Result A.** `BS(e ∘ e') ≅ BS(e) ⊗_{R^K} BS(e')` in degree `0`. -/
lemma BS_append (e : SingExpr m J K) (e' : SingExpr m K L) :
    ∃ i : BS k (e.append e') ≅ BS k e ≫ BS k e', i.hom.IsHomogeneous 0 :=
  ⟨BSAppendIso e e', BSAppendIso_hom_isHomogeneous e e'⟩

/-- **Result G.** `BS(J, J') ≅ R^{J ∩ J'}` (right unitor), in degree `0`. -/
noncomputable def BSSingleIso (h : DifferByOne J J') :
    BS k (SingExpr.single h) ≅ stepBimod k m J J' :=
  ρ_ (stepBimod k m J J')

lemma BSSingleIso_hom_isHomogeneous (h : DifferByOne J J') :
    (BSSingleIso (k := k) h).hom.IsHomogeneous 0 :=
  GrAlg.rightUnitor_hom_isHomogeneous _

end BSLemmas

/-! ### Singular Soergel bimodules -/

variable (k m) in
/-- The objects of the paper's category `^J𝓑^K`: graded `(R^J, R^K)`-bimodules which are (up to
degree-`0` isomorphism) finite direct sums of grading shifts of graded direct summands of
Bott–Samelson bimodules `BS(J_•)` with `J_0 = J` and `J_d = K`. -/
def IsSingSoergel (J K : Set (Fin (m - 1))) : ObjectProperty (Rinv k m J ⟶ Rinv k m K) :=
  fun M => GrBimod.AddShiftSummandClosure
    (Set.range (BS k : SingExpr m J K → (Rinv k m J ⟶ Rinv k m K))) M

variable (k m) in
/-- The paper's category `^J𝓑^K` of singular Soergel bimodules, with morphisms of all degrees. -/
abbrev SBim (J K : Set (Fin (m - 1))) : Type (u + 1) := (IsSingSoergel k m J K).FullSubcategory

namespace IsSingSoergel

variable {J K L : Set (Fin (m - 1))} {M M' : Rinv k m J ⟶ Rinv k m K}

/-- Bott–Samelson bimodules are singular Soergel bimodules. -/
lemma of_BS (e : SingExpr m J K) : IsSingSoergel k m J K (BS k e) :=
  GrBimod.AddShiftSummandClosure.of_mem ⟨e, rfl⟩

/-- Closure under degree-`0` isomorphisms. -/
lemma of_iso (h : IsSingSoergel k m J K M) (e : M' ≅ M) (he : e.hom.IsHomogeneous 0) :
    IsSingSoergel k m J K M' :=
  GrBimod.AddShiftSummandClosure.of_iso h e he

/-- Graded direct summands of Bott–Samelson bimodules. -/
lemma of_isGradedSummand (e : SingExpr m J K) (hN : GrBimod.IsGradedSummand M (BS k e)) :
    IsSingSoergel k m J K M :=
  GrBimod.AddShiftSummandClosure.of_isGradedSummand ⟨e, rfl⟩ hN

/-- Closure under grading shifts. -/
lemma shift (h : IsSingSoergel k m J K M) (s : ℤ) :
    IsSingSoergel k m J K (GrBimod.shift M s) :=
  GrBimod.AddShiftSummandClosure.shift h s

/-- Closure under finite direct sums. -/
lemma directSum {α : Type} [Fintype α] [DecidableEq α] {N : α → (Rinv k m J ⟶ Rinv k m K)}
    (h : ∀ a, IsSingSoergel k m J K (N a)) :
    IsSingSoergel k m J K (GrBimod.directSum N) :=
  GrBimod.AddShiftSummandClosure.directSum h

/-- The zero bimodule. -/
lemma zeroObj : IsSingSoergel k m J K (GrBimod.zeroObj (Rinv k m J) (Rinv k m K)) :=
  GrBimod.AddShiftSummandClosure.zeroObj

/-- Zero objects. -/
lemma of_isZero (hM : Limits.IsZero M) : IsSingSoergel k m J K M :=
  GrBimod.AddShiftSummandClosure.of_isZero hM

/-- **Result C.** Tensor products: `^J𝓑^K × ^K𝓑^L → ^J𝓑^L`. -/
lemma comp {N : Rinv k m K ⟶ Rinv k m L} (hM : IsSingSoergel k m J K M)
    (hN : IsSingSoergel k m K L N) : IsSingSoergel k m J L (M ≫ N) :=
  GrBimod.AddShiftSummandClosure.tensor
    (𝒞₁ := Set.range (BS k : SingExpr m J K → (Rinv k m J ⟶ Rinv k m K)))
    (𝒞₂ := Set.range (BS k : SingExpr m K L → (Rinv k m K ⟶ Rinv k m L)))
    (𝒞₃ := Set.range (BS k : SingExpr m J L → (Rinv k m J ⟶ Rinv k m L)))
    (fun _ hX _ hX' => by
      obtain ⟨e, rfl⟩ := hX
      obtain ⟨e', rfl⟩ := hX'
      exact ⟨BS k (e.append e'), ⟨_, rfl⟩, (BSAppendIso e e').symm,
        GrBimod.Iso.symm_hom_isHomogeneous₀ (BSAppendIso_hom_isHomogeneous e e')⟩)
    hM hN

/-- The unit `R^J` lies in `^J𝓑^J` (it is `BS(J)`). -/
lemma id (J : Set (Fin (m - 1))) : IsSingSoergel k m J J (𝟙 (Rinv k m J)) :=
  of_BS (SingExpr.nil J)

end IsSingSoergel

variable (k m) in
/-- The paper's category `𝓑 = ^∅𝓑^∅` of Soergel bimodules, as a property of
`(R, R)`-bimodules. -/
abbrev Pℬ : ObjectProperty (RR k m ⟶ RR k m) := IsSingSoergel k m ∅ ∅

/-- **Result D.** `𝓑` is a monoidal subcategory of the endomorphisms of `R` in `GrAlg k`. -/
instance instIsMonoidalPℬ : (Pℬ k m).IsMonoidal where
  prop_unit := IsSingSoergel.id ∅
  prop_tensor _ _ h₁ h₂ := IsSingSoergel.comp h₁ h₂

/-- The category `𝓑` of Soergel bimodules is monoidal (`M ⊗ N = M ⊗_R N`). -/
noncomputable example : MonoidalCategory (Pℬ k m).FullSubcategory := inferInstance

/-! ### Remark 3.1: classical Bott–Samelson bimodules -/

section Classical

/-- If `I = I'`, the bimodules `R^I` and `R^{I'}` over `(R^J, R^K)` (via the inclusions) are
isomorphic in degree `0` (the underlying map is the identity of polynomials).  This is needed
because e.g. `∅ ∩ {s}` is only propositionally equal to `∅`. -/
noncomputable def inclBimodIso {I I' J K : Set (Fin (m - 1))} (hIJ : I ⊆ J) (hIK : I ⊆ K)
    (hIJ' : I' ⊆ J) (hIK' : I' ⊆ K) (h : I = I') :
    GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (Rinv.incl hIK) ≅
      GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ') (Rinv.incl hIK') where
  hom := GrBimod.ofAlgHomsMap (Rinv.incl h.symm.subset) (by intro; rfl) (by intro; rfl)
  inv := GrBimod.ofAlgHomsMap (Rinv.incl h.subset) (by intro; rfl) (by intro; rfl)
  hom_inv_id := GrBimod.hom_ext_apply fun _ => rfl
  inv_hom_id := GrBimod.hom_ext_apply fun _ => rfl

lemma inclBimodIso_hom_isHomogeneous {I I' J K : Set (Fin (m - 1))} (hIJ : I ⊆ J) (hIK : I ⊆ K)
    (hIJ' : I' ⊆ J) (hIK' : I' ⊆ K) (h : I = I') :
    (inclBimodIso (k := k) hIJ hIK hIJ' hIK' h).hom.IsHomogeneous 0 :=
  GrBimod.ofAlgHomsMap_isHomogeneous _ (by intro; rfl) (by intro; rfl)

/-- `∅` and `{s}` differ by one element. -/
lemma differByOne_empty_singleton (s : Fin (m - 1)) : DifferByOne ∅ ({s} : Set (Fin (m - 1))) :=
  ⟨s, by simp⟩

/-- `{s}` and `∅` differ by one element. -/
lemma differByOne_singleton_empty (s : Fin (m - 1)) : DifferByOne ({s} : Set (Fin (m - 1))) ∅ :=
  (differByOne_empty_singleton s).symm

variable (k m) in
/-- The classical Bott–Samelson bimodule `R ⊗_{R^s} R` of one simple reflection `s`, as an
`(R, R)`-bimodule (`R = RR k m = R^∅`). -/
noncomputable def classicalBS (s : Fin (m - 1)) : RR k m ⟶ RR k m :=
  GrBimod.tensor
    (GrBimod.ofAlgHoms (GrAlg.Hom.id (RR k m)) (Rinv.incl (Set.empty_subset {s})))
    (GrBimod.ofAlgHoms (Rinv.incl (Set.empty_subset {s})) (GrAlg.Hom.id (RR k m)))

/-- **Remark 3.1** (one step): `BS(∅, {s}, ∅) ≅ R ⊗_{R^s} R`, in degree `0`.

By definition `BS(∅, {s}, ∅) = R^{∅ ∩ {s}} ⊗_{R^s} (R^{{s} ∩ ∅} ⊗_R R)`; the isomorphism is
the right unitor followed by the identifications `R^{∅ ∩ {s}} = R = R^{{s} ∩ ∅}`. -/
noncomputable def BSClassicalIso (s : Fin (m - 1)) (h₁ : DifferByOne ∅ ({s} : Set (Fin (m - 1))))
    (h₂ : DifferByOne ({s} : Set (Fin (m - 1))) ∅) :
    BS k (SingExpr.cons h₁ (SingExpr.cons h₂ (SingExpr.nil ∅))) ≅ classicalBS k m s :=
  whiskerLeftIso (stepBimod k m ∅ {s}) (ρ_ (stepBimod k m {s} ∅)) ≪≫
    GrBimod.tensorIso
      (inclBimodIso _ _ (subset_refl _) (Set.empty_subset {s}) (Set.empty_inter {s}))
      (inclBimodIso _ _ (Set.empty_subset {s}) (subset_refl _) (Set.inter_empty {s}))

lemma BSClassicalIso_hom_isHomogeneous (s : Fin (m - 1))
    (h₁ : DifferByOne ∅ ({s} : Set (Fin (m - 1)))) (h₂ : DifferByOne ({s} : Set (Fin (m - 1))) ∅) :
    (BSClassicalIso (k := k) s h₁ h₂).hom.IsHomogeneous 0 :=
  GrBimod.Iso.trans_hom_isHomogeneous₀
    (GrAlg.whiskerLeft_isHomogeneous _ (GrAlg.rightUnitor_hom_isHomogeneous _))
    (GrBimod.tensorIso_hom_isHomogeneous (inclBimodIso_hom_isHomogeneous _ _ _ _ _)
      (inclBimodIso_hom_isHomogeneous _ _ _ _ _))

variable (m) in
/-- The singular expression `(∅, {s_1}, ∅, {s_2}, …, {s_r}, ∅)` of a word `s_1 ⋯ s_r`. -/
def classicalExpr : List (Fin (m - 1)) → SingExpr m ∅ ∅
  | [] => .nil ∅
  | s :: l => .cons (differByOne_empty_singleton s)
      (.cons (differByOne_singleton_empty s) (classicalExpr l))

variable (k m) in
/-- The classical Bott–Samelson bimodule `R ⊗_{R^{s_1}} R ⊗_{R^{s_2}} ⋯ ⊗_{R^{s_r}} R`
(right-nested; `R` for the empty word): for `s :: l` it is `R ⊗_{R^s} BS(l)`, where `BS(l)` is
viewed as an `(R^s, R)`-bimodule by restriction. -/
noncomputable def classicalBSList : List (Fin (m - 1)) → (RR k m ⟶ RR k m)
  | [] => 𝟙 (RR k m)
  | s :: l => GrBimod.tensor
      (GrBimod.ofAlgHoms (GrAlg.Hom.id (RR k m)) (Rinv.incl (Set.empty_subset {s})))
      (GrBimod.restrict (Rinv.incl (Set.empty_subset {s})) (GrAlg.Hom.id (RR k m))
        (classicalBSList l))

/-- For a single reflection, `classicalBSList [s]` is literally `classicalBS s`. -/
lemma classicalBSList_singleton (s : Fin (m - 1)) :
    classicalBSList k m [s] = classicalBS k m s := rfl

/-- **Remark 3.1** (general case): `BS(∅, {s_1}, ∅, …, {s_r}, ∅) ≅ R ⊗_{R^{s_1}} ⋯ ⊗_{R^{s_r}} R`. -/
noncomputable def classicalExprIso :
    (l : List (Fin (m - 1))) → (BS k (classicalExpr m l) ≅ classicalBSList k m l)
  | [] => Iso.refl _
  | s :: l =>
      GrBimod.tensorIso
        (inclBimodIso _ _ (subset_refl _) (Set.empty_subset {s}) (Set.empty_inter {s}))
        (GrBimod.tensorIso
            (inclBimodIso _ _ (Set.empty_subset {s}) (subset_refl _) (Set.inter_empty {s}))
            (Iso.refl _) ≪≫
          GrBimod.tensorOfAlgHomsLeftIso (Rinv.incl (Set.empty_subset {s})) _ ≪≫
          (GrBimod.restrictFunctor (Rinv.incl (Set.empty_subset {s}))
            (GrAlg.Hom.id (RR k m))).mapIso (classicalExprIso l))

lemma classicalExprIso_hom_isHomogeneous :
    (l : List (Fin (m - 1))) → (classicalExprIso (k := k) l).hom.IsHomogeneous 0
  | [] => GrBimod.Hom.isHomogeneous_id _
  | _ :: l =>
      GrBimod.tensorIso_hom_isHomogeneous (inclBimodIso_hom_isHomogeneous _ _ _ _ _)
        (GrBimod.Iso.trans_hom_isHomogeneous₀
          (GrBimod.tensorIso_hom_isHomogeneous (inclBimodIso_hom_isHomogeneous _ _ _ _ _)
            (GrBimod.Hom.isHomogeneous_id _))
          (GrBimod.Iso.trans_hom_isHomogeneous₀
            (GrBimod.tensorOfAlgHomsLeftIso_hom_isHomogeneous _ _)
            (GrBimod.restrictMap_isHomogeneous _ _ (classicalExprIso_hom_isHomogeneous l))))

end Classical

/-! ### Symmetric polynomials act centrally (used in Proposition 6.6 and Lemma 7.4) -/

namespace GrBimod

variable {A B C : GrAlg k}

/-- `a ∈ A` acting on the left agrees with `b ∈ B` acting on the right on all of `M`. -/
def LactEqRact (M : GrBimod A B) (a : A) (b : B) : Prop :=
  ∀ x : M, M.lact a x = M.ract b x

namespace LactEqRact

variable {M N : GrBimod A B} {a : A} {b : B}

/-- The property passes to retracts (in particular to direct summands and isomorphic objects). -/
lemma of_retract (i : N ⟶ M) (p : M ⟶ N) (hip : i ≫ p = 𝟙 N) (h : LactEqRact M a b) :
    LactEqRact N a b := by
  intro x
  have hx : ∀ y : N, p.toLin (i.toLin y) = y := fun y => by
    have := congrArg (fun f : N ⟶ N => f.toLin y) hip
    simpa using this
  rw [← hx (N.lact a x), ← hx (N.ract b x)]
  have h1 := Hom.map_lact i a x
  have h2 := Hom.map_ract i b x
  have h3 := Hom.map_lact p a (i.toLin x)
  have h4 := Hom.map_ract p b (i.toLin x)
  change i.toLin _ = _ at h1
  change i.toLin _ = _ at h2
  change p.toLin _ = N.lact a (p.toLin _) at h3
  change p.toLin _ = N.ract b (p.toLin _) at h4
  rw [h1, h2, h (i.toLin x)]

lemma of_iso (e : N ≅ M) (h : LactEqRact M a b) : LactEqRact N a b :=
  of_retract e.hom e.inv e.hom_inv_id h

lemma of_isGradedSummand (hN : IsGradedSummand N M) (h : LactEqRact M a b) :
    LactEqRact N a b := by
  obtain ⟨i, p, -, -, hip⟩ := hN
  exact of_retract i p hip h

lemma shift (h : LactEqRact M a b) (t : ℤ) : LactEqRact (M.shift t) a b := fun x => h x

lemma directSum {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → GrBimod A B}
    (h : ∀ j, LactEqRact (M j) a b) : LactEqRact (GrBimod.directSum M) a b := fun x =>
  funext fun j => by
    exact h j (x j)

lemma tensor {M : GrBimod A B} {N : GrBimod B C} {a : A} {b : B} {c : C}
    (hM : LactEqRact M a b) (hN : LactEqRact N b c) : LactEqRact (GrBimod.tensor M N) a c := by
  intro x
  induction x using tensor_induction with
  | tmul x y =>
    change tmul (M.lact a x) y = tmul x (N.ract c y)
    rw [hM x, tmul_ract, hN y]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | zero => rw [map_zero, map_zero]

lemma regular' (a : A) : LactEqRact (GrBimod.regular' A) a a := fun _ => rfl

end LactEqRact

end GrBimod

open GrBimod

/-- On `R^{J ∩ J'}`, an element of `R^J` and an element of `R^{J'}` given by the same polynomial
act in the same way. -/
lemma stepBimod_lactEqRact {J J' : Set (Fin (m - 1))} (a : Rinv k m J) (b : Rinv k m J')
    (hab : (a : MvPolynomial (Fin m) k) = b) : LactEqRact (stepBimod k m J J') a b := fun x => by
  let y : Rinv k m (J ∩ J') := x
  show Rinv.incl Set.inter_subset_left a * y = Rinv.incl Set.inter_subset_right b * y
  apply Rinv.ext
  rw [Rinv.coe_mul, Rinv.coe_mul, Rinv.coe_incl, Rinv.coe_incl, hab]

/-- **Result F(i), Bott–Samelson case.** If `p` is invariant under every `J_r` of the singular
expression `e`, then `p` acts in the same way on the left and on the right of `BS(e)`
(one moves `p` across all the tensor factors). -/
theorem BS_lactEqRact : {J K : Set (Fin (m - 1))} → (e : SingExpr m J K) →
    (p : MvPolynomial (Fin m) k) → (∀ I ∈ e.sets, p ∈ invariants k m I) →
    (a : Rinv k m J) → (b : Rinv k m K) → (a : MvPolynomial (Fin m) k) = p →
    (b : MvPolynomial (Fin m) k) = p → LactEqRact (BS k e) a b
  | _, _, .nil J, _, _, a, b, ha, hb => by
    have : a = b := Rinv.ext (ha.trans hb.symm)
    subst this
    exact LactEqRact.regular' a
  | _, _, .cons (J' := J') h e, p, hp, a, b, ha, hb =>
    LactEqRact.tensor (b := Rinv.mk p (hp J' (List.mem_cons_of_mem _ e.start_mem_sets)))
      (stepBimod_lactEqRact a _ ha)
      (BS_lactEqRact e p (fun I hI => hp I (List.mem_cons_of_mem _ hI)) _ b rfl hb)

/-- **Result F(i).** Let `p` be a symmetric polynomial.  On every singular Soergel bimodule
`M ∈ ^J𝓑^K`, the left action of `p ∈ R^J` and the right action of `p ∈ R^K` coincide
(this holds on Bott–Samelson bimodules and passes to summands, shifts, direct sums and
isomorphic objects). -/
theorem IsSingSoergel.lact_eq_ract {J K : Set (Fin (m - 1))} {M : Rinv k m J ⟶ Rinv k m K}
    (hM : IsSingSoergel k m J K M) {p : MvPolynomial (Fin m) k}
    (hp : p ∈ invariants k m Set.univ) (a : Rinv k m J) (b : Rinv k m K)
    (ha : (a : MvPolynomial (Fin m) k) = p) (hb : (b : MvPolynomial (Fin m) k) = p) (x : M) :
    M.lact a x = M.ract b x := by
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, -⟩ := hM
  have hp' : ∀ I, p ∈ invariants k m I := fun I => invariants_antitone (Set.subset_univ I) hp
  refine LactEqRact.of_iso e (LactEqRact.directSum fun j => LactEqRact.shift ?_ _) x
  obtain ⟨ej, hej⟩ := hX j
  refine LactEqRact.of_isGradedSummand (hN j) ?_
  rw [← hej]
  exact BS_lactEqRact ej p (fun I _ => hp' I) a b ha hb

/-- **Result F(i)**, with `p` viewed in `R^J` and `R^K` via `Rinv.mk`. -/
theorem IsSingSoergel.lact_eq_ract_mk {J K : Set (Fin (m - 1))} {M : Rinv k m J ⟶ Rinv k m K}
    (hM : IsSingSoergel k m J K M) {p : MvPolynomial (Fin m) k}
    (hp : p ∈ invariants k m Set.univ) (x : M) :
    M.lact (Rinv.mk p (invariants_antitone (Set.subset_univ J) hp)) x =
      M.ract (Rinv.mk p (invariants_antitone (Set.subset_univ K) hp)) x :=
  hM.lact_eq_ract hp _ _ rfl rfl x

end CatSW


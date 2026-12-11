/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.Constructions
public import CategoricalSchurWeyl.Graded.Bicategory

/-!
# Tensor products, direct sums, shifts, summands and restriction of scalars

Compatibility of the tensor product of graded bimodules `GrBimod.tensor` (the composition of
1-morphisms of the bicategory `GrAlg k`) with finite direct sums, grading shifts, graded direct
summands and restriction of scalars.  All isomorphisms are isomorphisms in `GrBimod _ _` which
are homogeneous of degree `0` (lemmas `…_hom_isHomogeneous`, `…_inv_isHomogeneous`); their
values on pure tensors are given by simp lemmas.

## Main declarations

* `GrBimod.directSumMap`, `GrBimod.directSumIso` : componentwise maps between direct sums;
* `GrBimod.isoDirectSumOfTotal` : `X ≅ ⊕_j Z_j` from a biproduct diagram on `X`;
* `GrBimod.directSumReindexIso`, `directSumSigmaIso`, `directSumProdIso`, `directSumUniqueIso`,
  `isZero_directSum_of_isEmpty` : re-indexing, nested, one-term and empty direct sums;
* `GrBimod.IsGradedSummand N M` : `N` is a graded direct summand of `M`, with its closure
  properties (`refl`, `trans`, `iso_left`, `iso_right`, `shift`, `restrict`, `directSum`,
  `tensor`) and `isGradedSummand_directSum`;
* `GrBimod.isZero_tensor_left`, `isZero_tensor_right` : tensoring with a zero object;
* `GrBimod.tensorShiftLeftIso : tensor (M.shift t) N ≅ (tensor M N).shift t`,
  `tensorShiftRightIso`, `tensorShiftShiftIso`;
* `GrBimod.tensorDirectSumLeftIso : tensor (directSum M) N ≅ directSum (fun j => tensor (M j) N)`,
  `tensorDirectSumRightIso`;
* restriction of scalars: `restrict_shift`, `restrict_directSum`, `tensor_restrict_left`,
  `tensor_restrict_right` (all `rfl`), `tensorRestrictLeftIso`, `tensorRestrictRightIso`;
* bimodules from algebra maps: `tensorOfAlgHomsLeftIso : tensor (ofAlgHoms φ id) N ≅
  restrict φ id N`, `tensorOfAlgHomsRightIso`, `ofAlgHoms_eq_restrict_regular` (`rfl`),
  `regular_eq_regular'` (`rfl`);
* `GrBimod.AddShiftSummandClosure 𝒞 M` : `M` is a finite direct sum of shifts of graded direct
  summands of objects of `𝒞` (the objects of the paper's categories `^J𝓑^K`), with closure
  under degree-`0` isomorphisms, shifts, finite direct sums, zero objects, restriction of scalars
  and tensor products (`AddShiftSummandClosure.tensor`).
-/

@[expose] public section

open CategoryTheory Limits

namespace CatSW

universe u

variable {k : Type u} [CommRing k]

namespace GrBimod

variable {A B C D A' C' : GrAlg k}

/-! ### Generalities on degree-zero isomorphisms -/

section Iso

variable {M N P : GrBimod A B}

/-- The inverse of a degree-`0` isomorphism is of degree `0`. -/
lemma Iso.inv_isHomogeneous₀ (e : M ≅ N) (he : e.hom.IsHomogeneous 0) :
    e.inv.IsHomogeneous 0 := by
  simpa using Iso.inv_isHomogeneous e he

/-- Composition of degree-`0` morphisms. -/
lemma Hom.IsHomogeneous.comp₀ {f : M ⟶ N} {g : N ⟶ P} (hf : f.IsHomogeneous 0)
    (hg : g.IsHomogeneous 0) : (f ≫ g).IsHomogeneous 0 := by
  simpa using hf.comp hg

end Iso

/-! ### Maps between direct sums -/

section DirectSumMap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma directSum_sum_apply {M : ι → GrBimod A B} {α : Type*} (s : Finset α)
    (f : α → directSum M) (j : ι) : (∑ a ∈ s, f a : directSum M) j = ∑ a ∈ s, f a j :=
  Finset.sum_apply (M := fun j => M j) j s f

@[reassoc (attr := simp)]
lemma directSum_ι_π_self' (M : ι → GrBimod A B) (j : ι) :
    directSumι M j ≫ directSumπ M j = 𝟙 (M j) := directSum_ι_π_self M j

@[reassoc]
lemma directSum_ι_π_ne' (M : ι → GrBimod A B) {j l : ι} (h : j ≠ l) :
    directSumι M j ≫ directSumπ M l = 0 := directSum_ι_π_ne M h

/-- The componentwise morphism `⊕_j M_j ⟶ ⊕_j N_j` induced by morphisms `f_j : M_j ⟶ N_j`. -/
noncomputable def directSumMap {M N : ι → GrBimod A B} (f : ∀ j, M j ⟶ N j) :
    directSum M ⟶ directSum N :=
  ∑ j, directSumπ M j ≫ f j ≫ directSumι N j

@[simp] lemma directSumMap_toLin_apply {M N : ι → GrBimod A B} (f : ∀ j, M j ⟶ N j)
    (x : directSum M) (j : ι) : (directSumMap f).toLin x j = (f j).toLin (x j) := by
  simp only [directSumMap, sum_toLin', LinearMap.sum_apply]
  rw [directSum_sum_apply]
  simp only [comp_toLin_apply, directSumι_toLin_apply]
  rw [ Finset.sum_eq_single j (fun l _ hl => Pi.single_eq_of_ne' hl _)
    (by simp)]
  rw [Pi.single_eq_same]; rfl

lemma directSumMap_toLin {M N : ι → GrBimod A B} (f : ∀ j, M j ⟶ N j) (x : directSum M) :
    (directSumMap f).toLin x = fun j => (f j).toLin (x j) :=
  funext fun j => directSumMap_toLin_apply f x j

@[simp] lemma directSumMap_id (M : ι → GrBimod A B) : directSumMap (fun j => 𝟙 (M j)) = 𝟙 _ := by
  ext x; funext j; simp

lemma directSumMap_comp {M N P : ι → GrBimod A B} (f : ∀ j, M j ⟶ N j) (g : ∀ j, N j ⟶ P j) :
    directSumMap (fun j => f j ≫ g j) = directSumMap f ≫ directSumMap g := by
  ext x; funext j; simp

lemma directSumMap_isHomogeneous {M N : ι → GrBimod A B} {f : ∀ j, M j ⟶ N j} {d : ℤ}
    (hf : ∀ j, (f j).IsHomogeneous d) : (directSumMap f).IsHomogeneous d := by
  intro i x hx
  refine (mem_directSum_deg _).2 fun j => ?_
  rw [directSumMap_toLin_apply]
  exact hf j i _ ((mem_directSum_deg _).1 hx j)

/-- The componentwise isomorphism `⊕_j M_j ≅ ⊕_j N_j` induced by isomorphisms `M_j ≅ N_j`. -/
@[simps]
noncomputable def directSumIso {M N : ι → GrBimod A B} (e : ∀ j, M j ≅ N j) :
    directSum M ≅ directSum N where
  hom := directSumMap fun j => (e j).hom
  inv := directSumMap fun j => (e j).inv
  hom_inv_id := by rw [← directSumMap_comp]; simp
  inv_hom_id := by rw [← directSumMap_comp]; simp

lemma directSumIso_hom_isHomogeneous {M N : ι → GrBimod A B} (e : ∀ j, M j ≅ N j)
    (he : ∀ j, (e j).hom.IsHomogeneous 0) : (directSumIso e).hom.IsHomogeneous 0 :=
  directSumMap_isHomogeneous he

end DirectSumMap

/-! ### Isomorphisms with a direct sum from a "biproduct diagram" -/

section OfTotal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If `X` comes with morphisms `p_j : X ⟶ Z_j` and `i_j : Z_j ⟶ X` such that
`i_j ≫ p_l = δ_{jl}` and `∑_j p_j ≫ i_j = 𝟙`, then `X ≅ ⊕_j Z_j`. -/
noncomputable def isoDirectSumOfTotal {X : GrBimod A B} (Z : ι → GrBimod A B)
    (p : ∀ j, X ⟶ Z j) (i : ∀ j, Z j ⟶ X)
    (hip : ∀ j l, i j ≫ p l = if h : j = l then eqToHom (congrArg Z h) else 0)
    (htot : ∑ j, p j ≫ i j = 𝟙 X) : X ≅ directSum Z where
  hom := ∑ j, p j ≫ directSumι Z j
  inv := ∑ j, directSumπ Z j ≫ i j
  hom_inv_id := by
    rw [Preadditive.sum_comp]
    conv_rhs => rw [← htot]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [directSum_ι_π_ne'_assoc Z (Ne.symm hl)]
    · simp
  inv_hom_id := by
    rw [Preadditive.sum_comp]
    conv_rhs => rw [← directSum_total Z]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · simp [reassoc_of% (hip j j)]
    · intro l _ hl
      simp [reassoc_of% (hip j l), dite_eq_right_iff.2 (fun h => absurd h (Ne.symm hl))]
    · simp

lemma isoDirectSumOfTotal_hom_toLin {X : GrBimod A B} (Z : ι → GrBimod A B)
    (p : ∀ j, X ⟶ Z j) (i : ∀ j, Z j ⟶ X) (hip) (htot) (x : X) :
    (isoDirectSumOfTotal Z p i hip htot).hom.toLin x = fun j => (p j).toLin x := by
  funext j
  simp only [isoDirectSumOfTotal, sum_toLin', LinearMap.sum_apply]
  rw [directSum_sum_apply]
  simp only [comp_toLin_apply, directSumι_toLin_apply]
  rw [ Finset.sum_eq_single j (fun l _ hl => Pi.single_eq_of_ne' hl _)
    (by simp)]
  simp

lemma isoDirectSumOfTotal_inv_toLin {X : GrBimod A B} (Z : ι → GrBimod A B)
    (p : ∀ j, X ⟶ Z j) (i : ∀ j, Z j ⟶ X) (hip) (htot) (z : directSum Z) :
    (isoDirectSumOfTotal Z p i hip htot).inv.toLin z = ∑ j, (i j).toLin (z j) := by
  simp [isoDirectSumOfTotal, sum_toLin', LinearMap.sum_apply]
  rfl

lemma isoDirectSumOfTotal_hom_isHomogeneous {X : GrBimod A B} (Z : ι → GrBimod A B)
    (p : ∀ j, X ⟶ Z j) (i : ∀ j, Z j ⟶ X) (hip) (htot) (hp : ∀ j, (p j).IsHomogeneous 0) :
    (isoDirectSumOfTotal Z p i hip htot).hom.IsHomogeneous 0 :=
  Hom.isHomogeneous_sum _ fun j _ => (hp j).comp₀ (directSumι_isHomogeneous Z j)

lemma isoDirectSumOfTotal_inv_isHomogeneous {X : GrBimod A B} (Z : ι → GrBimod A B)
    (p : ∀ j, X ⟶ Z j) (i : ∀ j, Z j ⟶ X) (hip) (htot) (hi : ∀ j, (i j).IsHomogeneous 0) :
    (isoDirectSumOfTotal Z p i hip htot).inv.IsHomogeneous 0 :=
  Hom.isHomogeneous_sum _ fun j _ => (directSumπ_isHomogeneous Z j).comp₀ (hi j)

end OfTotal

/-! ### Re-indexing and nesting direct sums -/

section Reindex

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Re-indexing a direct sum along an equivalence `e : ι ≃ κ`: `⊕_{l : κ} M_l ≅ ⊕_{i : ι} M_{e i}`. -/
noncomputable def directSumReindexIso (e : ι ≃ κ) (M : κ → GrBimod A B) :
    directSum M ≅ directSum (fun i => M (e i)) :=
  isoDirectSumOfTotal _ (fun i => directSumπ M (e i)) (fun i => directSumι M (e i))
    (fun i i' => by
      split_ifs with h
      · subst h; simp
      · exact directSum_ι_π_ne M (e.injective.ne h))
    (by rw [Equiv.sum_comp e (fun l => directSumπ M l ≫ directSumι M l), directSum_total])

@[simp] lemma directSumReindexIso_hom_toLin_apply (e : ι ≃ κ) (M : κ → GrBimod A B)
    (x : ∀ l, M l) (i : ι) : (directSumReindexIso e M).hom.toLin x i = x (e i) := by
  exact congrFun (isoDirectSumOfTotal_hom_toLin (X := directSum M) _ _ _ _ _ x) i

lemma directSumReindexIso_hom_isHomogeneous (e : ι ≃ κ) (M : κ → GrBimod A B) :
    (directSumReindexIso e M).hom.IsHomogeneous 0 :=
  isoDirectSumOfTotal_hom_isHomogeneous _ _ _ _ _ fun _ => directSumπ_isHomogeneous _ _

lemma directSumReindexIso_inv_isHomogeneous (e : ι ≃ κ) (M : κ → GrBimod A B) :
    (directSumReindexIso e M).inv.IsHomogeneous 0 :=
  isoDirectSumOfTotal_inv_isHomogeneous _ _ _ _ _ fun _ => directSumι_isHomogeneous _ _

/-- Nested direct sums, indexed by a sigma type:
`⊕_i ⊕_{b : κ i} M_{i,b} ≅ ⊕_{(i, b) : Σ i, κ i} M_{i,b}`. -/
noncomputable def directSumSigmaIso {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (M : ∀ i, κ i → GrBimod A B) :
    directSum (fun i => directSum (M i)) ≅ directSum (fun q : Σ i, κ i => M q.1 q.2) :=
  isoDirectSumOfTotal _
    (fun q => directSumπ (fun i => directSum (M i)) q.1 ≫ directSumπ (M q.1) q.2)
    (fun q => directSumι (M q.1) q.2 ≫ directSumι (fun i => directSum (M i)) q.1)
    (fun q q' => by
      obtain ⟨a, b⟩ := q
      obtain ⟨a', b'⟩ := q'
      split_ifs with h
      · cases h; simp
      · by_cases ha : a = a'
        · subst ha
          have hb : b ≠ b' := fun hb => h (hb ▸ rfl)
          simp [directSum_ι_π_ne' _ hb]
        · simp [directSum_ι_π_ne'_assoc _ ha])
    (by
      rw [Fintype.sum_sigma]
      conv_rhs => rw [← directSum_total]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc _ = directSumπ (fun i => directSum (M i)) a ≫
            (∑ b, directSumπ (M a) b ≫ directSumι (M a) b) ≫
              directSumι (fun i => directSum (M i)) a := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [directSum_total, Category.id_comp])

@[simp] lemma directSumSigmaIso_hom_toLin_apply {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (M : ∀ i, κ i → GrBimod A B) (x : ∀ i, ∀ b, M i b)
    (q : Σ i, κ i) : (directSumSigmaIso M).hom.toLin x q = x q.1 q.2 := by
  exact congrFun (isoDirectSumOfTotal_hom_toLin (X := directSum (fun i => directSum (M i))) _ _ _ _ _ x) q

lemma directSumSigmaIso_hom_isHomogeneous {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (M : ∀ i, κ i → GrBimod A B) :
    (directSumSigmaIso M).hom.IsHomogeneous 0 :=
  isoDirectSumOfTotal_hom_isHomogeneous _ _ _ _ _ fun _ =>
    (directSumπ_isHomogeneous _ _).comp₀ (directSumπ_isHomogeneous _ _)

lemma directSumSigmaIso_inv_isHomogeneous {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (M : ∀ i, κ i → GrBimod A B) :
    (directSumSigmaIso M).inv.IsHomogeneous 0 :=
  isoDirectSumOfTotal_inv_isHomogeneous _ _ _ _ _ fun _ =>
    (directSumι_isHomogeneous _ _).comp₀ (directSumι_isHomogeneous _ _)

/-- Nested direct sums, indexed by a product type:
`⊕_i ⊕_j M_{i,j} ≅ ⊕_{(i, j) : ι × κ} M_{i,j}`. -/
noncomputable def directSumProdIso (M : ι → κ → GrBimod A B) :
    directSum (fun i => directSum (M i)) ≅ directSum (fun q : ι × κ => M q.1 q.2) :=
  isoDirectSumOfTotal _
    (fun q => directSumπ (fun i => directSum (M i)) q.1 ≫ directSumπ (M q.1) q.2)
    (fun q => directSumι (M q.1) q.2 ≫ directSumι (fun i => directSum (M i)) q.1)
    (fun q q' => by
      obtain ⟨a, b⟩ := q
      obtain ⟨a', b'⟩ := q'
      split_ifs with h
      · cases h; simp
      · by_cases ha : a = a'
        · subst ha
          have hb : b ≠ b' := fun hb => h (hb ▸ rfl)
          simp [directSum_ι_π_ne' _ hb]
        · simp [directSum_ι_π_ne'_assoc _ ha])
    (by
      rw [Fintype.sum_prod_type]
      conv_rhs => rw [← directSum_total]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc _ = directSumπ (fun i => directSum (M i)) a ≫
            (∑ b, directSumπ (M a) b ≫ directSumι (M a) b) ≫
              directSumι (fun i => directSum (M i)) a := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [directSum_total, Category.id_comp])

@[simp] lemma directSumProdIso_hom_toLin_apply (M : ι → κ → GrBimod A B) (x : ∀ i, ∀ j, M i j)
    (q : ι × κ) : (directSumProdIso M).hom.toLin x q = x q.1 q.2 := by
  exact congrFun (isoDirectSumOfTotal_hom_toLin (X := directSum (fun i => directSum (M i))) _ _ _ _ _ x) q

lemma directSumProdIso_hom_isHomogeneous (M : ι → κ → GrBimod A B) :
    (directSumProdIso M).hom.IsHomogeneous 0 :=
  isoDirectSumOfTotal_hom_isHomogeneous _ _ _ _ _ fun _ =>
    (directSumπ_isHomogeneous _ _).comp₀ (directSumπ_isHomogeneous _ _)

lemma directSumProdIso_inv_isHomogeneous (M : ι → κ → GrBimod A B) :
    (directSumProdIso M).inv.IsHomogeneous 0 :=
  isoDirectSumOfTotal_inv_isHomogeneous _ _ _ _ _ fun _ =>
    (directSumι_isHomogeneous _ _).comp₀ (directSumι_isHomogeneous _ _)

/-- The direct sum of a family indexed by a one-element type is its unique term. -/
noncomputable def directSumUniqueIso [Unique ι] (M : ι → GrBimod A B) :
    directSum M ≅ M default where
  hom := directSumπ M default
  inv := directSumι M default
  hom_inv_id := by rw [← directSum_total, Fintype.sum_unique]
  inv_hom_id := directSum_ι_π_self M default

@[simp] lemma directSumUniqueIso_hom_toLin_apply [Unique ι] (M : ι → GrBimod A B)
    (x : ∀ i, M i) : (directSumUniqueIso M).hom.toLin x = x default := rfl

lemma directSumUniqueIso_hom_isHomogeneous [Unique ι] (M : ι → GrBimod A B) :
    (directSumUniqueIso M).hom.IsHomogeneous 0 := directSumπ_isHomogeneous _ _

lemma directSumUniqueIso_inv_isHomogeneous [Unique ι] (M : ι → GrBimod A B) :
    (directSumUniqueIso M).inv.IsHomogeneous 0 := directSumι_isHomogeneous _ _

/-- The direct sum of the empty family is a zero object. -/
lemma isZero_directSum_of_isEmpty [IsEmpty ι] (M : ι → GrBimod A B) : IsZero (directSum M) :=
  (IsZero.iff_id_eq_zero _).2 (by rw [← directSum_total]; simp)

end Reindex

/-! ### Graded direct summands -/

/-- `N` is a graded direct summand of `M`: there are degree-`0` morphisms `i : N ⟶ M` and
`p : M ⟶ N` with `i ≫ p = 𝟙 N`. -/
def IsGradedSummand (N M : GrBimod A B) : Prop :=
  ∃ (i : N ⟶ M) (p : M ⟶ N), i.IsHomogeneous 0 ∧ p.IsHomogeneous 0 ∧ i ≫ p = 𝟙 N

namespace IsGradedSummand

variable {M N P : GrBimod A B}

lemma refl (M : GrBimod A B) : IsGradedSummand M M :=
  ⟨𝟙 M, 𝟙 M, Hom.isHomogeneous_id M, Hom.isHomogeneous_id M, Category.id_comp _⟩

lemma trans (h₁ : IsGradedSummand N M) (h₂ : IsGradedSummand M P) : IsGradedSummand N P := by
  obtain ⟨i, p, hi, hp, h⟩ := h₁
  obtain ⟨i', p', hi', hp', h'⟩ := h₂
  exact ⟨i ≫ i', p' ≫ p, hi.comp₀ hi', hp'.comp₀ hp, by rw [Category.assoc, reassoc_of% h', h]⟩

/-- A degree-`0` isomorphism exhibits a graded direct summand. -/
lemma of_iso (e : N ≅ M) (he : e.hom.IsHomogeneous 0) : IsGradedSummand N M :=
  ⟨e.hom, e.inv, he, Iso.inv_isHomogeneous₀ e he, e.hom_inv_id⟩

lemma iso_left {N' : GrBimod A B} (h : IsGradedSummand N M) (e : N ≅ N')
    (he : e.hom.IsHomogeneous 0) : IsGradedSummand N' M :=
  (of_iso e.symm (Iso.inv_isHomogeneous₀ e he)).trans h

lemma iso_right {M' : GrBimod A B} (h : IsGradedSummand N M) (e : M ≅ M')
    (he : e.hom.IsHomogeneous 0) : IsGradedSummand N M' :=
  h.trans (of_iso e he)

lemma shift (h : IsGradedSummand N M) (t : ℤ) : IsGradedSummand (N.shift t) (M.shift t) := by
  obtain ⟨i, p, hi, hp, h⟩ := h
  refine ⟨shiftMap i t, shiftMap p t, shiftMap_isHomogeneous hi t, shiftMap_isHomogeneous hp t, ?_⟩
  have h' := congrArg Hom.toLin h
  exact hom_ext h'

lemma restrict {A' B' : GrAlg k} (φ : GrAlg.Hom A' A) (ψ : GrAlg.Hom B' B)
    (h : IsGradedSummand N M) : IsGradedSummand (restrict φ ψ N) (restrict φ ψ M) := by
  obtain ⟨i, p, hi, hp, h⟩ := h
  refine ⟨restrictMap φ ψ i, restrictMap φ ψ p, restrictMap_isHomogeneous φ ψ hi,
    restrictMap_isHomogeneous φ ψ hp, ?_⟩
  have h' := congrArg Hom.toLin h
  exact hom_ext h'

lemma directSum {ι : Type} [Fintype ι] [DecidableEq ι] {N M : ι → GrBimod A B}
    (h : ∀ j, IsGradedSummand (N j) (M j)) :
    IsGradedSummand (GrBimod.directSum N) (GrBimod.directSum M) := by
  choose i p hi hp h using h
  refine ⟨directSumMap i, directSumMap p, directSumMap_isHomogeneous hi,
    directSumMap_isHomogeneous hp, ?_⟩
  rw [← directSumMap_comp]
  simp [h]

lemma tensor {N' M' : GrBimod B C} (h : IsGradedSummand N M) (h' : IsGradedSummand N' M') :
    IsGradedSummand (GrBimod.tensor N N') (GrBimod.tensor M M') := by
  obtain ⟨i, p, hi, hp, h⟩ := h
  obtain ⟨i', p', hi', hp', h'⟩ := h'
  refine ⟨tensorHom i i', tensorHom p p', by simpa using tensorHom_isHomogeneous hi hi',
    by simpa using tensorHom_isHomogeneous hp hp', ?_⟩
  rw [← tensorHom_comp, h, h', tensorHom_id]

end IsGradedSummand

/-- Each `M j` is a graded direct summand of `⊕_i M_i`. -/
lemma isGradedSummand_directSum {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → GrBimod A B)
    (j : ι) : IsGradedSummand (M j) (directSum M) :=
  ⟨directSumι M j, directSumπ M j, directSumι_isHomogeneous M j, directSumπ_isHomogeneous M j,
    directSum_ι_π_self M j⟩

/-! ### Tensor products with zero objects -/

lemma isZero_tensor_left {M : GrBimod A B} (hM : IsZero M) (N : GrBimod B C) :
    IsZero (tensor M N) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerRight_id (M := M) N, hM.eq_of_src (𝟙 M) 0,
    whiskerRight_zero]

lemma isZero_tensor_right (M : GrBimod A B) {N : GrBimod B C} (hN : IsZero N) :
    IsZero (tensor M N) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id M (N := N), hN.eq_of_src (𝟙 N) 0,
    whiskerLeft_zero]

lemma isZero_tensor_zeroObj_left (N : GrBimod B C) : IsZero (tensor (zeroObj A B) N) :=
  isZero_tensor_left (isZero_zeroObj A B) N

lemma isZero_tensor_zeroObj_right (M : GrBimod A B) : IsZero (tensor M (zeroObj B C)) :=
  isZero_tensor_right M (isZero_zeroObj B C)

/-! ### Tensor products and grading shifts -/

section Shift

variable (M : GrBimod A B) (N : GrBimod B C) (t : ℤ)

/-- `M{t} ⊗ N ≅ (M ⊗ N){t}` (identity on pure tensors, degree `0`). -/
noncomputable def tensorShiftLeftIso : tensor (M.shift t) N ≅ (tensor M N).shift t where
  hom := whiskerRight N (M.shiftIso t).hom ≫ ((tensor M N).shiftIso t).inv
  inv := ((tensor M N).shiftIso t).hom ≫ whiskerRight N (M.shiftIso t).inv
  hom_inv_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerRight_comp, Iso.hom_inv_id,
      whiskerRight_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (whiskerRight N _), ← whiskerRight_comp, Iso.inv_hom_id,
      whiskerRight_id, Category.id_comp, Iso.hom_inv_id]

/-- `M ⊗ N{t} ≅ (M ⊗ N){t}` (identity on pure tensors, degree `0`). -/
noncomputable def tensorShiftRightIso : tensor M (N.shift t) ≅ (tensor M N).shift t where
  hom := whiskerLeft M (N.shiftIso t).hom ≫ ((tensor M N).shiftIso t).inv
  inv := ((tensor M N).shiftIso t).hom ≫ whiskerLeft M (N.shiftIso t).inv
  hom_inv_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (whiskerLeft M _), ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

variable {M N t}

@[simp] lemma tensorShiftLeftIso_hom_toLin_tmul (m : M) (n : N) :
    (tensorShiftLeftIso M N t).hom.toLin (tmul (M := M.shift t) m n) = (tmul m n : tensor M N) :=
  rfl

@[simp] lemma tensorShiftLeftIso_inv_toLin_tmul (m : M) (n : N) :
    (tensorShiftLeftIso M N t).inv.toLin (tmul m n) = tmul (M := M.shift t) m n :=
  rfl

@[simp] lemma tensorShiftRightIso_hom_toLin_tmul (m : M) (n : N) :
    (tensorShiftRightIso M N t).hom.toLin (tmul (N := N.shift t) m n) = (tmul m n : tensor M N) :=
  rfl

@[simp] lemma tensorShiftRightIso_inv_toLin_tmul (m : M) (n : N) :
    (tensorShiftRightIso M N t).inv.toLin (tmul m n) = tmul (N := N.shift t) m n :=
  rfl

variable (M N t)

lemma tensorShiftLeftIso_hom_isHomogeneous : (tensorShiftLeftIso M N t).hom.IsHomogeneous 0 := by
  have := (whiskerRight_isHomogeneous N (M.shiftIso_hom_isHomogeneous t)).comp
    ((tensor M N).shiftIso_inv_isHomogeneous t)
  rwa [add_neg_cancel] at this

lemma tensorShiftLeftIso_inv_isHomogeneous : (tensorShiftLeftIso M N t).inv.IsHomogeneous 0 :=
  Iso.inv_isHomogeneous₀ _ (tensorShiftLeftIso_hom_isHomogeneous M N t)

lemma tensorShiftRightIso_hom_isHomogeneous :
    (tensorShiftRightIso M N t).hom.IsHomogeneous 0 := by
  have := (whiskerLeft_isHomogeneous M (N.shiftIso_hom_isHomogeneous t)).comp
    ((tensor M N).shiftIso_inv_isHomogeneous t)
  rwa [add_neg_cancel] at this

lemma tensorShiftRightIso_inv_isHomogeneous : (tensorShiftRightIso M N t).inv.IsHomogeneous 0 :=
  Iso.inv_isHomogeneous₀ _ (tensorShiftRightIso_hom_isHomogeneous M N t)

end Shift

/-! ### Tensor products and finite direct sums -/

section TensorDirectSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma whiskerRight_sum {M M' : GrBimod A B} (N : GrBimod B C) {α : Type*} (s : Finset α)
    (f : α → (M ⟶ M')) : whiskerRight N (∑ a ∈ s, f a) = ∑ a ∈ s, whiskerRight N (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, whiskerRight_add, ih]

lemma whiskerLeft_sum (M : GrBimod A B) {N N' : GrBimod B C} {α : Type*} (s : Finset α)
    (f : α → (N ⟶ N')) : whiskerLeft M (∑ a ∈ s, f a) = ∑ a ∈ s, whiskerLeft M (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, whiskerLeft_add, ih]

/-- `(⊕_j M_j) ⊗ N ≅ ⊕_j (M_j ⊗ N)`, `x ⊗ y ↦ (x_j ⊗ y)_j` (degree `0`). -/
noncomputable def tensorDirectSumLeftIso (M : ι → GrBimod A B) (N : GrBimod B C) :
    tensor (directSum M) N ≅ directSum (fun j => tensor (M j) N) :=
  isoDirectSumOfTotal _ (fun j => whiskerRight N (directSumπ M j))
    (fun j => whiskerRight N (directSumι M j))
    (fun j l => by
      rw [← whiskerRight_comp]
      split_ifs with h
      · subst h; simp
      · rw [directSum_ι_π_ne M h, whiskerRight_zero])
    (by simp_rw [← whiskerRight_comp]; rw [← whiskerRight_sum, directSum_total, whiskerRight_id])

/-- `M ⊗ (⊕_j N_j) ≅ ⊕_j (M ⊗ N_j)`, `x ⊗ y ↦ (x ⊗ y_j)_j` (degree `0`). -/
noncomputable def tensorDirectSumRightIso (M : GrBimod A B) (N : ι → GrBimod B C) :
    tensor M (directSum N) ≅ directSum (fun j => tensor M (N j)) :=
  isoDirectSumOfTotal _ (fun j => whiskerLeft M (directSumπ N j))
    (fun j => whiskerLeft M (directSumι N j))
    (fun j l => by
      rw [← whiskerLeft_comp]
      split_ifs with h
      · subst h; simp
      · rw [directSum_ι_π_ne N h, whiskerLeft_zero])
    (by simp_rw [← whiskerLeft_comp]; rw [← whiskerLeft_sum, directSum_total, whiskerLeft_id])

@[simp] lemma tensorDirectSumLeftIso_hom_toLin_tmul (M : ι → GrBimod A B) (N : GrBimod B C)
    (x : ∀ j, M j) (y : N) :
    (tensorDirectSumLeftIso M N).hom.toLin (tmul (M := directSum M) x y) =
      (fun j => tmul (x j) y : ∀ j, tensor (M j) N) :=
  isoDirectSumOfTotal_hom_toLin _ _ _ _ _ _

@[simp] lemma tensorDirectSumRightIso_hom_toLin_tmul (M : GrBimod A B) (N : ι → GrBimod B C)
    (x : M) (y : ∀ j, N j) :
    (tensorDirectSumRightIso M N).hom.toLin (tmul (N := directSum N) x y) =
      (fun j => tmul x (y j) : ∀ j, tensor M (N j)) :=
  isoDirectSumOfTotal_hom_toLin _ _ _ _ _ _

lemma tensorDirectSumLeftIso_inv_toLin (M : ι → GrBimod A B) (N : GrBimod B C)
    (z : ∀ j, tensor (M j) N) :
    (tensorDirectSumLeftIso M N).inv.toLin z =
      ∑ j, (whiskerRight N (directSumι M j)).toLin (z j) :=
  isoDirectSumOfTotal_inv_toLin _ _ _ _ _ _

lemma tensorDirectSumRightIso_inv_toLin (M : GrBimod A B) (N : ι → GrBimod B C)
    (z : ∀ j, tensor M (N j)) :
    (tensorDirectSumRightIso M N).inv.toLin z =
      ∑ j, (whiskerLeft M (directSumι N j)).toLin (z j) :=
  isoDirectSumOfTotal_inv_toLin _ _ _ _ _ _

/-- On the image of `M_j ⊗ N`, the inverse is `x ⊗ y ↦ ι_j(x) ⊗ y`. -/
@[simp] lemma tensorDirectSumLeftIso_inv_toLin_single (M : ι → GrBimod A B) (N : GrBimod B C)
    (j : ι) (x : M j) (y : N) :
    (tensorDirectSumLeftIso M N).inv.toLin
        (Pi.single j (tmul x y) : ∀ j, tensor (M j) N) =
      tmul (M := directSum M) (Pi.single j x) y := by
  rw [tensorDirectSumLeftIso_inv_toLin, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]; rfl
  · intro l _ hl; rw [Pi.single_eq_of_ne hl, map_zero]
  · simp

/-- On the image of `M ⊗ N_j`, the inverse is `x ⊗ y ↦ x ⊗ ι_j(y)`. -/
@[simp] lemma tensorDirectSumRightIso_inv_toLin_single (M : GrBimod A B) (N : ι → GrBimod B C)
    (j : ι) (x : M) (y : N j) :
    (tensorDirectSumRightIso M N).inv.toLin
        (Pi.single j (tmul x y) : ∀ j, tensor M (N j)) =
      tmul (N := directSum N) x (Pi.single j y) := by
  rw [tensorDirectSumRightIso_inv_toLin, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]; rfl
  · intro l _ hl; rw [Pi.single_eq_of_ne hl, map_zero]
  · simp

lemma tensorDirectSumLeftIso_hom_isHomogeneous (M : ι → GrBimod A B) (N : GrBimod B C) :
    (tensorDirectSumLeftIso M N).hom.IsHomogeneous 0 :=
  isoDirectSumOfTotal_hom_isHomogeneous _ _ _ _ _ fun _ =>
    whiskerRight_isHomogeneous N (directSumπ_isHomogeneous _ _)

lemma tensorDirectSumLeftIso_inv_isHomogeneous (M : ι → GrBimod A B) (N : GrBimod B C) :
    (tensorDirectSumLeftIso M N).inv.IsHomogeneous 0 :=
  isoDirectSumOfTotal_inv_isHomogeneous _ _ _ _ _ fun _ =>
    whiskerRight_isHomogeneous N (directSumι_isHomogeneous _ _)

lemma tensorDirectSumRightIso_hom_isHomogeneous (M : GrBimod A B) (N : ι → GrBimod B C) :
    (tensorDirectSumRightIso M N).hom.IsHomogeneous 0 :=
  isoDirectSumOfTotal_hom_isHomogeneous _ _ _ _ _ fun _ =>
    whiskerLeft_isHomogeneous M (directSumπ_isHomogeneous _ _)

lemma tensorDirectSumRightIso_inv_isHomogeneous (M : GrBimod A B) (N : ι → GrBimod B C) :
    (tensorDirectSumRightIso M N).inv.IsHomogeneous 0 :=
  isoDirectSumOfTotal_inv_isHomogeneous _ _ _ _ _ fun _ =>
    whiskerLeft_isHomogeneous M (directSumι_isHomogeneous _ _)

end TensorDirectSum

/-! ### Restriction of scalars -/

section Restrict

variable {B' : GrAlg k}

/-- Restriction of scalars commutes with grading shifts (definitionally). -/
lemma restrict_shift (φ : GrAlg.Hom A' A) (ψ : GrAlg.Hom B' B) (M : GrBimod A B) (t : ℤ) :
    restrict φ ψ (M.shift t) = (restrict φ ψ M).shift t := rfl

/-- Restriction of scalars commutes with finite direct sums (definitionally). -/
lemma restrict_directSum {ι : Type} [Fintype ι] [DecidableEq ι] (φ : GrAlg.Hom A' A)
    (ψ : GrAlg.Hom B' B) (M : ι → GrBimod A B) :
    restrict φ ψ (directSum M) = directSum (fun j => restrict φ ψ (M j)) := rfl

/-- Restriction along identities is the identity (definitionally). -/
lemma restrict_id_id (M : GrBimod A B) :
    restrict (GrAlg.Hom.id A) (GrAlg.Hom.id B) M = M := rfl

/-- Restriction of scalars on the left commutes with the tensor product (definitionally). -/
lemma tensor_restrict_left (φ : GrAlg.Hom A' A) (M : GrBimod A B) (N : GrBimod B C) :
    tensor (restrict φ (GrAlg.Hom.id B) M) N = restrict φ (GrAlg.Hom.id C) (tensor M N) := rfl

/-- Restriction of scalars on the right commutes with the tensor product (definitionally). -/
lemma tensor_restrict_right (ψ : GrAlg.Hom C' C) (M : GrBimod A B) (N : GrBimod B C) :
    tensor M (restrict (GrAlg.Hom.id B) ψ N) = restrict (GrAlg.Hom.id A) ψ (tensor M N) := rfl

/-- `restrict φ id M ⊗ N ≅ restrict φ id (M ⊗ N)`: the identity on pure tensors. -/
def tensorRestrictLeftIso (φ : GrAlg.Hom A' A) (M : GrBimod A B) (N : GrBimod B C) :
    tensor (restrict φ (GrAlg.Hom.id B) M) N ≅ restrict φ (GrAlg.Hom.id C) (tensor M N) :=
  Iso.refl _

/-- `M ⊗ restrict id ψ N ≅ restrict id ψ (M ⊗ N)`: the identity on pure tensors. -/
def tensorRestrictRightIso (ψ : GrAlg.Hom C' C) (M : GrBimod A B) (N : GrBimod B C) :
    tensor M (restrict (GrAlg.Hom.id B) ψ N) ≅ restrict (GrAlg.Hom.id A) ψ (tensor M N) :=
  Iso.refl _

@[simp] lemma tensorRestrictLeftIso_hom_toLin_tmul (φ : GrAlg.Hom A' A) {M : GrBimod A B}
    {N : GrBimod B C} (m : M) (n : N) :
    (tensorRestrictLeftIso φ M N).hom.toLin (tmul (M := restrict φ (GrAlg.Hom.id B) M) m n) =
      (tmul m n : tensor M N) := rfl

@[simp] lemma tensorRestrictLeftIso_inv_toLin_tmul (φ : GrAlg.Hom A' A) {M : GrBimod A B}
    {N : GrBimod B C} (m : M) (n : N) :
    (tensorRestrictLeftIso φ M N).inv.toLin (tmul m n) =
      tmul (M := restrict φ (GrAlg.Hom.id B) M) m n := rfl

@[simp] lemma tensorRestrictRightIso_hom_toLin_tmul (ψ : GrAlg.Hom C' C) {M : GrBimod A B}
    {N : GrBimod B C} (m : M) (n : N) :
    (tensorRestrictRightIso ψ M N).hom.toLin (tmul (N := restrict (GrAlg.Hom.id B) ψ N) m n) =
      (tmul m n : tensor M N) := rfl

@[simp] lemma tensorRestrictRightIso_inv_toLin_tmul (ψ : GrAlg.Hom C' C) {M : GrBimod A B}
    {N : GrBimod B C} (m : M) (n : N) :
    (tensorRestrictRightIso ψ M N).inv.toLin (tmul m n) =
      tmul (N := restrict (GrAlg.Hom.id B) ψ N) m n := rfl

lemma tensorRestrictLeftIso_hom_isHomogeneous (φ : GrAlg.Hom A' A) (M : GrBimod A B)
    (N : GrBimod B C) : (tensorRestrictLeftIso φ M N).hom.IsHomogeneous 0 :=
  Hom.isHomogeneous_id _

lemma tensorRestrictLeftIso_inv_isHomogeneous (φ : GrAlg.Hom A' A) (M : GrBimod A B)
    (N : GrBimod B C) : (tensorRestrictLeftIso φ M N).inv.IsHomogeneous 0 :=
  Hom.isHomogeneous_id _

lemma tensorRestrictRightIso_hom_isHomogeneous (ψ : GrAlg.Hom C' C) (M : GrBimod A B)
    (N : GrBimod B C) : (tensorRestrictRightIso ψ M N).hom.IsHomogeneous 0 :=
  Hom.isHomogeneous_id _

lemma tensorRestrictRightIso_inv_isHomogeneous (ψ : GrAlg.Hom C' C) (M : GrBimod A B)
    (N : GrBimod B C) : (tensorRestrictRightIso ψ M N).inv.IsHomogeneous 0 :=
  Hom.isHomogeneous_id _

end Restrict

/-! ### Bimodules from graded algebra maps and tensor products -/

section OfAlgHoms

variable {M N : GrBimod A B}

/-- An isomorphism of degree `0` from mutually inverse linear maps, the first of which is a
bimodule map of degree `0`. -/
noncomputable def isoMk₀ (f : M →ₗ[k] N) (g : N →ₗ[k] M) (h₁ : g ∘ₗ f = LinearMap.id)
    (h₂ : f ∘ₗ g = LinearMap.id) (hf : IsBimodMap M N f) (hfd : IsHomogeneousOfDegree M N f 0) :
    M ≅ N :=
  isoOfLinearEquiv (LinearEquiv.ofLinearMap f g h₂ h₁) hf 0 hfd

@[simp] lemma isoMk₀_hom_toLin (f : M →ₗ[k] N) (g : N →ₗ[k] M) (h₁ h₂ hf hfd) :
    (isoMk₀ f g h₁ h₂ hf hfd).hom.toLin = f := rfl

@[simp] lemma isoMk₀_inv_toLin (f : M →ₗ[k] N) (g : N →ₗ[k] M) (h₁ h₂ hf hfd) :
    (isoMk₀ f g h₁ h₂ hf hfd).inv.toLin = g := rfl

lemma isoMk₀_hom_isHomogeneous (f : M →ₗ[k] N) (g : N →ₗ[k] M) (h₁ h₂ hf hfd) :
    (isoMk₀ f g h₁ h₂ hf hfd).hom.IsHomogeneous 0 := hfd

lemma isoMk₀_inv_isHomogeneous (f : M →ₗ[k] N) (g : N →ₗ[k] M) (h₁ h₂ hf hfd) :
    (isoMk₀ f g h₁ h₂ hf hfd).inv.IsHomogeneous 0 :=
  Iso.inv_isHomogeneous₀ _ hfd

/-- A linear map out of a tensor product is a bimodule map as soon as it commutes with the
actions on pure tensors. -/
lemma isBimodMap_of_tmul {M : GrBimod A B} {N : GrBimod B C} {X : GrBimod A C}
    (f : tensor M N →ₗ[k] X)
    (hl : ∀ (a : A) (m : M) (n : N), f (tmul (M.lact a m) n) = X.lact a (f (tmul m n)))
    (hr : ∀ (c : C) (m : M) (n : N), f (tmul m (N.ract c n)) = X.ract c (f (tmul m n))) :
    IsBimodMap (tensor M N) X f :=
  ⟨fun a x => LinearMap.congr_fun (f := f ∘ₗ (tensor M N).lact a) (g := X.lact a ∘ₗ f)
      (tensor_ext fun m n => hl a m n) x,
    fun c x => LinearMap.congr_fun (f := f ∘ₗ (tensor M N).ract c) (g := X.ract c ∘ₗ f)
      (tensor_ext fun m n => hr c m n) x⟩

/-- `ofAlgHoms φ ψ` is the restriction of the regular bimodule (definitionally). -/
lemma ofAlgHoms_eq_restrict_regular (φ : GrAlg.Hom A C) (ψ : GrAlg.Hom B C) :
    ofAlgHoms φ ψ = restrict φ ψ (regular C) := rfl

/-- The two versions of the regular bimodule agree (definitionally). -/
lemma regular_eq_regular' (C : GrAlg k) : regular C = regular' C := rfl

/-- `ofAlgHoms φ ψ ≅ restrict φ ψ (regular C)` (the identity). -/
def ofAlgHomsIsoRestrict (φ : GrAlg.Hom A C) (ψ : GrAlg.Hom B C) :
    ofAlgHoms φ ψ ≅ restrict φ ψ (regular C) := Iso.refl _

@[simp] lemma ofAlgHomsIsoRestrict_hom_toLin (φ : GrAlg.Hom A C) (ψ : GrAlg.Hom B C) :
    (ofAlgHomsIsoRestrict φ ψ).hom.toLin = LinearMap.id := rfl

@[simp] lemma ofAlgHomsIsoRestrict_inv_toLin (φ : GrAlg.Hom A C) (ψ : GrAlg.Hom B C) :
    (ofAlgHomsIsoRestrict φ ψ).inv.toLin = LinearMap.id := rfl

lemma ofAlgHomsIsoRestrict_hom_isHomogeneous (φ : GrAlg.Hom A C) (ψ : GrAlg.Hom B C) :
    (ofAlgHomsIsoRestrict φ ψ).hom.IsHomogeneous 0 := Hom.isHomogeneous_id _

lemma ofAlgHomsIsoRestrict_inv_isHomogeneous (φ : GrAlg.Hom A C) (ψ : GrAlg.Hom B C) :
    (ofAlgHomsIsoRestrict φ ψ).inv.IsHomogeneous 0 := Hom.isHomogeneous_id _

/-- `C ⊗_C N ≅ restrict φ id N`, where `C` is viewed as an `(A, C)`-bimodule via `φ : A → C`:
`c ⊗ x ↦ c x`, with inverse `x ↦ 1 ⊗ x`.  Tensoring with `C` is restriction of scalars. -/
noncomputable def tensorOfAlgHomsLeftIso (φ : GrAlg.Hom A C) (N : GrBimod C D) :
    tensor (ofAlgHoms φ (GrAlg.Hom.id C)) N ≅ restrict φ (GrAlg.Hom.id D) N :=
  isoMk₀
    (lift (N.lact.toLinearMap : C →ₗ[k] Module.End k N) fun c' c x => by
      change N.lact (c' * (show C from c)) x = N.lact c (N.lact c' x)
      rw [mul_comm, map_mul]; rfl)
    (tmulₗ (ofAlgHoms φ (GrAlg.Hom.id C)) N (1 : C))
    (tensor_ext fun c x => by
      have h := tmul_ract (M := ofAlgHoms φ (GrAlg.Hom.id C)) (N := N) (show C from c) (1 : C) x
      rw [ofAlgHoms_ract_apply, GrAlg.Hom.id_apply, one_mul] at h
      exact h.symm)
    (LinearMap.ext fun x => by
      change N.lact 1 x = x
      rw [map_one]; rfl)
    (isBimodMap_of_tmul _
      (fun a c x => by
        change N.lact (φ a * (show C from c)) x = N.lact (φ a) (N.lact c x)
        rw [map_mul]; rfl)
      (fun d c x => by
        change N.lact c (N.ract d x) = N.ract d (N.lact c x)
        exact N.lact_ract c d x))
    (isHomogeneousOfDegree_of_tmul _ _ fun i j c x hc hx => by
      rw [add_zero]; exact N.lact_mem hc hx)

@[simp] lemma tensorOfAlgHomsLeftIso_hom_toLin_tmul (φ : GrAlg.Hom A C) {N : GrBimod C D}
    (c : C) (x : N) :
    (tensorOfAlgHomsLeftIso φ N).hom.toLin (tmul (M := ofAlgHoms φ (GrAlg.Hom.id C)) c x) =
      N.lact c x := rfl

@[simp] lemma tensorOfAlgHomsLeftIso_inv_toLin (φ : GrAlg.Hom A C) {N : GrBimod C D} (x : N) :
    (tensorOfAlgHomsLeftIso φ N).inv.toLin x =
      tmul (M := ofAlgHoms φ (GrAlg.Hom.id C)) (1 : C) x := rfl

lemma tensorOfAlgHomsLeftIso_hom_isHomogeneous (φ : GrAlg.Hom A C) (N : GrBimod C D) :
    (tensorOfAlgHomsLeftIso φ N).hom.IsHomogeneous 0 := isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma tensorOfAlgHomsLeftIso_inv_isHomogeneous (φ : GrAlg.Hom A C) (N : GrBimod C D) :
    (tensorOfAlgHomsLeftIso φ N).inv.IsHomogeneous 0 := isoMk₀_inv_isHomogeneous _ _ _ _ _ _

/-- `M ⊗_C C ≅ restrict id ψ M`, where `C` is viewed as a `(C, D)`-bimodule via `ψ : D → C`:
`x ⊗ c ↦ x c`, with inverse `x ↦ x ⊗ 1`. -/
noncomputable def tensorOfAlgHomsRightIso (ψ : GrAlg.Hom D C) (M : GrBimod A C) :
    tensor M (ofAlgHoms (GrAlg.Hom.id C) ψ) ≅ restrict (GrAlg.Hom.id A) ψ M :=
  isoMk₀
    (lift (M.ract.toLinearMap : C →ₗ[k] Module.End k M).flip fun c' x c => by
      change M.ract c (M.ract c' x) = M.ract (c' * (show C from c)) x
      rw [mul_comm, map_mul]; rfl)
    ((tmulₗ M (ofAlgHoms (GrAlg.Hom.id C) ψ)).flip (1 : C))
    (tensor_ext fun x c => by
      have h := tmul_ract (M := M) (N := ofAlgHoms (GrAlg.Hom.id C) ψ) (show C from c) x (1 : C)
      rw [ofAlgHoms_lact_apply, GrAlg.Hom.id_apply, mul_one] at h
      exact h)
    (LinearMap.ext fun x => by
      change M.ract 1 x = x
      rw [map_one]; rfl)
    (isBimodMap_of_tmul _
      (fun a x c => by
        change M.ract c (M.lact a x) = M.lact a (M.ract c x)
        exact (M.lact_ract a c x).symm)
      (fun d x c => by
        change M.ract (ψ d * (show C from c)) x = M.ract (ψ d) (M.ract c x)
        rw [map_mul]; rfl))
    (isHomogeneousOfDegree_of_tmul _ _ fun i j x c hx hc => by
      rw [add_zero]; exact M.ract_mem hc hx)

@[simp] lemma tensorOfAlgHomsRightIso_hom_toLin_tmul (ψ : GrAlg.Hom D C) {M : GrBimod A C}
    (x : M) (c : C) :
    (tensorOfAlgHomsRightIso ψ M).hom.toLin (tmul (N := ofAlgHoms (GrAlg.Hom.id C) ψ) x c) =
      M.ract c x := rfl

@[simp] lemma tensorOfAlgHomsRightIso_inv_toLin (ψ : GrAlg.Hom D C) {M : GrBimod A C} (x : M) :
    (tensorOfAlgHomsRightIso ψ M).inv.toLin x =
      tmul (N := ofAlgHoms (GrAlg.Hom.id C) ψ) x (1 : C) := rfl

lemma tensorOfAlgHomsRightIso_hom_isHomogeneous (ψ : GrAlg.Hom D C) (M : GrBimod A C) :
    (tensorOfAlgHomsRightIso ψ M).hom.IsHomogeneous 0 := isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma tensorOfAlgHomsRightIso_inv_isHomogeneous (ψ : GrAlg.Hom D C) (M : GrBimod A C) :
    (tensorOfAlgHomsRightIso ψ M).inv.IsHomogeneous 0 := isoMk₀_inv_isHomogeneous _ _ _ _ _ _

end OfAlgHoms

/-! ### Further degree-zero isomorphisms -/

section MoreIsos

lemma Iso.trans_hom_isHomogeneous₀ {M N P : GrBimod A B} {e : M ≅ N} {f : N ≅ P}
    (he : e.hom.IsHomogeneous 0) (hf : f.hom.IsHomogeneous 0) : (e ≪≫ f).hom.IsHomogeneous 0 :=
  he.comp₀ hf

lemma Iso.symm_hom_isHomogeneous₀ {M N : GrBimod A B} {e : M ≅ N}
    (he : e.hom.IsHomogeneous 0) : e.symm.hom.IsHomogeneous 0 :=
  Iso.inv_isHomogeneous₀ e he

/-- The tensor product of two isomorphisms. -/
@[simps]
def tensorIso {M M₂ : GrBimod A B} {N N₂ : GrBimod B C} (e : M ≅ M₂) (e' : N ≅ N₂) :
    tensor M N ≅ tensor M₂ N₂ where
  hom := tensorHom e.hom e'.hom
  inv := tensorHom e.inv e'.inv
  hom_inv_id := by rw [← tensorHom_comp, e.hom_inv_id, e'.hom_inv_id, tensorHom_id]
  inv_hom_id := by rw [← tensorHom_comp, e.inv_hom_id, e'.inv_hom_id, tensorHom_id]

lemma tensorIso_hom_isHomogeneous {M M₂ : GrBimod A B} {N N₂ : GrBimod B C} {e : M ≅ M₂}
    {e' : N ≅ N₂} (he : e.hom.IsHomogeneous 0) (he' : e'.hom.IsHomogeneous 0) :
    (tensorIso e e').hom.IsHomogeneous 0 := by
  simpa using tensorHom_isHomogeneous he he'

/-- The grading shift of an isomorphism. -/
noncomputable def shiftIsoMap {M N : GrBimod A B} (e : M ≅ N) (t : ℤ) : M.shift t ≅ N.shift t :=
  (shiftFunctor t).mapIso e

@[simp] lemma shiftIsoMap_hom_toLin {M N : GrBimod A B} (e : M ≅ N) (t : ℤ) :
    (shiftIsoMap e t).hom.toLin = e.hom.toLin := rfl

@[simp] lemma shiftIsoMap_inv_toLin {M N : GrBimod A B} (e : M ≅ N) (t : ℤ) :
    (shiftIsoMap e t).inv.toLin = e.inv.toLin := rfl

lemma shiftIsoMap_hom_isHomogeneous {M N : GrBimod A B} {e : M ≅ N}
    (he : e.hom.IsHomogeneous 0) (t : ℤ) : (shiftIsoMap e t).hom.IsHomogeneous 0 :=
  shiftMap_isHomogeneous he t

/-- `(⊕_j M_j){t} ≅ ⊕_j M_j{t}` (the identity, degree `0`). -/
noncomputable def shiftDirectSumIso {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → GrBimod A B) (t : ℤ) :
    (directSum M).shift t ≅ directSum (fun j => (M j).shift t) :=
  isoMk₀ (M := (directSum M).shift t) (N := directSum (fun j => (M j).shift t))
    LinearMap.id LinearMap.id rfl rfl ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (fun _ _ hx => by rw [add_zero]; exact hx)

@[simp] lemma shiftDirectSumIso_hom_toLin {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → GrBimod A B) (t : ℤ) : (shiftDirectSumIso M t).hom.toLin = LinearMap.id := rfl

@[simp] lemma shiftDirectSumIso_inv_toLin {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → GrBimod A B) (t : ℤ) : (shiftDirectSumIso M t).inv.toLin = LinearMap.id := rfl

lemma shiftDirectSumIso_hom_isHomogeneous {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → GrBimod A B) (t : ℤ) : (shiftDirectSumIso M t).hom.IsHomogeneous 0 :=
  isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma shiftDirectSumIso_inv_isHomogeneous {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → GrBimod A B) (t : ℤ) : (shiftDirectSumIso M t).inv.IsHomogeneous 0 :=
  isoMk₀_inv_isHomogeneous _ _ _ _ _ _

/-- `M{s} ⊗ N{t} ≅ (M ⊗ N){s + t}` (identity on pure tensors, degree `0`). -/
noncomputable def tensorShiftShiftIso (M : GrBimod A B) (N : GrBimod B C) (s t : ℤ) :
    tensor (M.shift s) (N.shift t) ≅ (tensor M N).shift (s + t) :=
  tensorShiftLeftIso M (N.shift t) s ≪≫ shiftIsoMap (tensorShiftRightIso M N t) s ≪≫
    (tensor M N).shiftAddIso s t

lemma tensorShiftShiftIso_hom_isHomogeneous (M : GrBimod A B) (N : GrBimod B C) (s t : ℤ) :
    (tensorShiftShiftIso M N s t).hom.IsHomogeneous 0 :=
  Iso.trans_hom_isHomogeneous₀ (tensorShiftLeftIso_hom_isHomogeneous _ _ _)
    (Iso.trans_hom_isHomogeneous₀
      (shiftIsoMap_hom_isHomogeneous (tensorShiftRightIso_hom_isHomogeneous _ _ _) _)
      (shiftAddIso_hom_isHomogeneous _ _ _))

@[simp] lemma tensorShiftShiftIso_hom_toLin_tmul {M : GrBimod A B} {N : GrBimod B C} {s t : ℤ}
    (m : M) (n : N) :
    (tensorShiftShiftIso M N s t).hom.toLin (tmul (M := M.shift s) (N := N.shift t) m n) =
      (tmul m n : tensor M N) := rfl

end MoreIsos

/-! ### Finite direct sums of shifts of graded direct summands -/

/-- `M` is, up to a degree-`0` isomorphism, a finite direct sum of grading shifts of graded
direct summands of objects of `𝒞`.  For `𝒞` the Bott–Samelson bimodules, these are the objects
of the paper's categories `^J𝓑^K`. -/
def AddShiftSummandClosure (𝒞 : Set (GrBimod A B)) (M : GrBimod A B) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (X : ι → GrBimod A B) (N : ι → GrBimod A B)
    (t : ι → ℤ) (e : M ≅ directSum (fun j => (N j).shift (t j))),
    (∀ j, X j ∈ 𝒞) ∧ (∀ j, IsGradedSummand (N j) (X j)) ∧ e.hom.IsHomogeneous 0

namespace AddShiftSummandClosure

variable {𝒞 𝒞' : Set (GrBimod A B)} {M M' : GrBimod A B}

/-- Closure under degree-`0` isomorphisms. -/
lemma of_iso (h : AddShiftSummandClosure 𝒞 M) (e : M' ≅ M) (he : e.hom.IsHomogeneous 0) :
    AddShiftSummandClosure 𝒞 M' := by
  obtain ⟨ι, _, _, X, N, t, e', hX, hN, he'⟩ := h
  exact ⟨ι, _, _, X, N, t, e ≪≫ e', hX, hN, Iso.trans_hom_isHomogeneous₀ he he'⟩

lemma mono (h𝒞 : 𝒞 ⊆ 𝒞') (h : AddShiftSummandClosure 𝒞 M) : AddShiftSummandClosure 𝒞' M := by
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, he⟩ := h
  exact ⟨ι, _, _, X, N, t, e, fun j => h𝒞 (hX j), hN, he⟩

/-- Graded direct summands of objects of `𝒞` lie in the closure. -/
lemma of_isGradedSummand {X N : GrBimod A B} (hX : X ∈ 𝒞) (hN : IsGradedSummand N X) :
    AddShiftSummandClosure 𝒞 N :=
  ⟨Unit, inferInstance, inferInstance, fun _ => X, fun _ => N, fun _ => 0,
    N.shiftZeroIso.symm ≪≫ (directSumUniqueIso (fun _ : Unit => N.shift 0)).symm,
    fun _ => hX, fun _ => hN,
    Iso.trans_hom_isHomogeneous₀ (Iso.symm_hom_isHomogeneous₀ N.shiftZeroIso_hom_isHomogeneous)
      (directSumUniqueIso_inv_isHomogeneous _)⟩

/-- `𝒞` is contained in its closure. -/
lemma of_mem {X : GrBimod A B} (hX : X ∈ 𝒞) : AddShiftSummandClosure 𝒞 X :=
  of_isGradedSummand hX (IsGradedSummand.refl X)

/-- Closure under grading shifts. -/
lemma shift (h : AddShiftSummandClosure 𝒞 M) (s : ℤ) : AddShiftSummandClosure 𝒞 (M.shift s) := by
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, he⟩ := h
  exact ⟨ι, _, _, X, N, fun j => s + t j,
    shiftIsoMap e s ≪≫ shiftDirectSumIso _ s ≪≫
      directSumIso (fun j => (N j).shiftAddIso s (t j)),
    hX, hN,
    Iso.trans_hom_isHomogeneous₀ (shiftIsoMap_hom_isHomogeneous he s)
      (Iso.trans_hom_isHomogeneous₀ (shiftDirectSumIso_hom_isHomogeneous _ s)
        (directSumIso_hom_isHomogeneous _ fun j => (N j).shiftAddIso_hom_isHomogeneous s (t j)))⟩

/-- Zero objects lie in the closure (as the empty direct sum). -/
lemma of_isZero (hM : IsZero M) : AddShiftSummandClosure 𝒞 M := by
  refine ⟨PEmpty, inferInstance, inferInstance, PEmpty.elim, PEmpty.elim, PEmpty.elim,
    hM.iso (isZero_directSum_of_isEmpty _), PEmpty.rec, PEmpty.rec, ?_⟩
  rw [hM.eq_of_src (hM.iso _).hom 0]
  exact Hom.isHomogeneous_zero 0

lemma zeroObj : AddShiftSummandClosure 𝒞 (GrBimod.zeroObj A B) :=
  of_isZero (isZero_zeroObj A B)

/-- Closure under finite direct sums. -/
lemma directSum {α : Type} [Fintype α] [DecidableEq α] {M : α → GrBimod A B}
    (h : ∀ a, AddShiftSummandClosure 𝒞 (M a)) :
    AddShiftSummandClosure 𝒞 (GrBimod.directSum M) := by
  choose ι hF hD X N t e hX hN he using h
  exact ⟨Σ a, ι a, inferInstance, inferInstance, fun q => X q.1 q.2, fun q => N q.1 q.2,
    fun q => t q.1 q.2,
    directSumIso e ≪≫ directSumSigmaIso (fun a j => (N a j).shift (t a j)),
    fun q => hX q.1 q.2, fun q => hN q.1 q.2,
    Iso.trans_hom_isHomogeneous₀ (directSumIso_hom_isHomogeneous _ he)
      (directSumSigmaIso_hom_isHomogeneous _)⟩

/-- Compatibility with restriction of scalars. -/
lemma restrict {A' B' : GrAlg k} {𝒞' : Set (GrBimod A' B')} (φ : GrAlg.Hom A' A)
    (ψ : GrAlg.Hom B' B) (h𝒞 : ∀ X ∈ 𝒞, GrBimod.restrict φ ψ X ∈ 𝒞')
    (h : AddShiftSummandClosure 𝒞 M) : AddShiftSummandClosure 𝒞' (GrBimod.restrict φ ψ M) := by
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, he⟩ := h
  let e' : GrBimod.restrict φ ψ M ≅
      GrBimod.directSum (fun j => (GrBimod.restrict φ ψ (N j)).shift (t j)) :=
    (restrictFunctor φ ψ).mapIso e
  exact ⟨ι, inferInstance, inferInstance, fun j => GrBimod.restrict φ ψ (X j),
    fun j => GrBimod.restrict φ ψ (N j), t, e', fun j => h𝒞 _ (hX j),
    fun j => (hN j).restrict φ ψ, restrictMap_isHomogeneous φ ψ he⟩

/-- Compatibility with tensor products: if tensor products of objects of `𝒞` and `𝒞'` are
isomorphic (in degree `0`) to objects of `𝒞''`, then the tensor product of objects of the
closures of `𝒞` and `𝒞'` lies in the closure of `𝒞''`. -/
lemma tensor {𝒞₁ : Set (GrBimod A B)} {𝒞₂ : Set (GrBimod B C)} {𝒞₃ : Set (GrBimod A C)}
    (H : ∀ X ∈ 𝒞₁, ∀ X' ∈ 𝒞₂, ∃ Y ∈ 𝒞₃, ∃ e : GrBimod.tensor X X' ≅ Y, e.hom.IsHomogeneous 0)
    {M : GrBimod A B} {M' : GrBimod B C} (h : AddShiftSummandClosure 𝒞₁ M)
    (h' : AddShiftSummandClosure 𝒞₂ M') :
    AddShiftSummandClosure 𝒞₃ (GrBimod.tensor M M') := by
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, he⟩ := h
  obtain ⟨κ, _, _, X', N', t', e', hX', hN', he'⟩ := h'
  have H' := fun q : ι × κ => H (X q.1) (hX q.1) (X' q.2) (hX' q.2)
  choose Y hY eY heY using H'
  refine ⟨ι × κ, inferInstance, inferInstance, Y, fun q => GrBimod.tensor (N q.1) (N' q.2),
    fun q => t q.1 + t' q.2,
    tensorIso e e' ≪≫ tensorDirectSumLeftIso _ _ ≪≫
      directSumIso (fun j => tensorDirectSumRightIso _ _) ≪≫
      directSumIso (fun j => directSumIso (fun l => tensorShiftShiftIso (N j) (N' l) (t j) (t' l)))
      ≪≫ directSumProdIso (fun j l => (GrBimod.tensor (N j) (N' l)).shift (t j + t' l)),
    hY, fun q => ((hN q.1).tensor (hN' q.2)).iso_right (eY q) (heY q), ?_⟩
  refine Iso.trans_hom_isHomogeneous₀ (tensorIso_hom_isHomogeneous he he')
    (Iso.trans_hom_isHomogeneous₀ (tensorDirectSumLeftIso_hom_isHomogeneous _ _)
    (Iso.trans_hom_isHomogeneous₀
      (directSumIso_hom_isHomogeneous _ fun j => tensorDirectSumRightIso_hom_isHomogeneous _ _)
    (Iso.trans_hom_isHomogeneous₀
      (directSumIso_hom_isHomogeneous _ fun j => directSumIso_hom_isHomogeneous _ fun l =>
        tensorShiftShiftIso_hom_isHomogeneous _ _ _ _)
      (directSumProdIso_hom_isHomogeneous _))))

end AddShiftSummandClosure

end GrBimod

end CatSW

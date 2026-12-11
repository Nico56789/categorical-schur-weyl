/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.BottSamelson
public import CategoricalSchurWeyl.Soergel.WeakComp
public import CategoricalSchurWeyl.Graded.Pinch

/-!
# The objects of the category `𝒱_{m,n}` (paper, Sections 5.1–5.2, Notation 6.5)

The paper's category `𝒱_{m,n} = ⨁_μ 𝒱_μ`, `𝒱_μ = ^{L(μ)}𝓑^∅`, is realized as a single category
of `(AA, RR)`-bimodules (`AA = ∏_μ R^{L(μ)}`, `RR = R`): an `(AA, RR)`-bimodule `M` is the family
of its weight pieces `piece M μ` (an `(R^{L(μ)}, R)`-bimodule each), and `M` is an object of
`𝒱_{m,n}` iff every piece is a singular Soergel bimodule (`CatSW.Vmn.PV`).

## Main definitions (namespace `CatSW.Vmn`)

* `StepRel i μ ν` (`ν = μ + α_i`) and `Step i` (the finite type of steps of colour `i`);
* `Bim μ ν = stepBimod (L ν) (L μ)`: for a step `(μ, ν)`, the paper's `E_i(μ) = Bim μ ν` and
  `F_i(ν) = Bim ν μ`;
* `Ebimod i = ⨁_μ E_i(μ){μ_{i+1} - 1}` and `Fbimod i = ⨁_ν F_i(ν){ν_i - 1}`, `(AA, AA)`-bimodules
  (the images `𝕍_{m,n}(E_i)`, `𝕍_{m,n}(F_i)` of §5.2 of the paper);
* `PV`: the objects of `𝒱_{m,n}`;
* weights: `Wt n`, `ofComp`, `α`, `pairing`, `ht`, and `wtZ lam` (objects concentrated in
  weight `lam`);
* `Rmu μ`: the object `R_μ` of Notation 6.5 (the ring `R` as an `(R^{L(μ)}, R)`-bimodule,
  placed in weight `μ`).

## Main results

* weight pieces of `Ebimod i ≫ M` and `Fbimod i ≫ M` (`EpieceIso`, `isZero_piece_E`, `FpieceIso`,
  `isZero_piece_F`), with naturality and the action on pure tensors;
* `stepBimod J J'` is a singular Soergel bimodule for `J' ⊆ J` and for `J ⊆ J'`
  (`isSingSoergel_stepBimod_of_subset`, `isSingSoergel_stepBimod_of_supset`), and for any `J, K`
  (`isSingSoergel_stepBimod`); in particular `Bim μ ν` is one (`isSingSoergel_Bim`);
* closure of `PV` and of `wtZ` under `Ebimod i ≫ -`, `Fbimod i ≫ -`, `- ≫ B` (`B ∈ 𝓑`);
* `PV (Rmu μ)`, `wtZ (ofComp μ) (Rmu μ)`;
* decomposition of objects by weight (`PV.pieceIso`-based results `PV.inflate_piece`,
  `wtZ.isoInflate`).
-/

@[expose] public section

open CategoryTheory Limits

namespace CatSW

namespace Vmn

universe u

open WeakComp

variable {n m : ℕ}

/-! ### Steps `ν = μ + α_i` -/

/-- `ν = μ + α_i`: `ν_i = μ_i + 1`, `μ_{i+1} = ν_{i+1} + 1` and the other parts agree. -/
def StepRel (i : Fin n) (μ ν : WeakComp n m) : Prop :=
  ν.1 i.castSucc = μ.1 i.castSucc + 1 ∧ μ.1 i.succ = ν.1 i.succ + 1 ∧
    ∀ l, l ≠ i.castSucc → l ≠ i.succ → ν.1 l = μ.1 l

instance (i : Fin n) (μ ν : WeakComp n m) : Decidable (StepRel i μ ν) := by
  unfold StepRel; infer_instance

/-- The steps of colour `i`: pairs `(μ, ν)` with `ν = μ + α_i`. -/
abbrev Step (n m : ℕ) (i : Fin n) : Type :=
  {p : WeakComp n m × WeakComp n m // StepRel i p.1 p.2}

noncomputable example (i : Fin n) : Fintype (Step n m i) := inferInstance
example (i : Fin n) : DecidableEq (Step n m i) := inferInstance

namespace StepRel

variable {i : Fin n} {μ ν : WeakComp n m}

lemma pos (hs : StepRel i μ ν) : 0 < μ.1 i.succ := by
  rw [hs.2.1]; exact Nat.succ_pos _

lemma pos' (hs : StepRel i μ ν) : 0 < ν.1 i.castSucc := by
  rw [hs.1]; exact Nat.succ_pos _

lemma eq_addAlpha (hs : StepRel i μ ν) : ν = addAlpha μ i hs.pos := by
  apply Subtype.ext; funext l
  rw [addAlpha_apply]
  split_ifs with h1 h2
  · have : l = i.castSucc := Fin.ext (by simpa using h1)
    subst this; exact hs.1
  · have : l = i.succ := Fin.ext (by simpa using h2)
    subst this; have := hs.2.1; omega
  · exact hs.2.2 l (fun h => h1 (by subst h; simp)) (fun h => h2 (by subst h; simp))

lemma eq_subAlpha (hs : StepRel i μ ν) : μ = subAlpha ν i hs.pos' := by
  apply Subtype.ext; funext l
  rw [subAlpha_apply]
  split_ifs with h1 h2
  · have : l = i.succ := Fin.ext (by simpa using h1)
    subst this; exact hs.2.1
  · have : l = i.castSucc := Fin.ext (by simpa using h2)
    subst this; have := hs.1; omega
  · exact (hs.2.2 l (fun h => h2 (by subst h; simp)) (fun h => h1 (by subst h; simp))).symm

lemma of_addAlpha (h : 0 < μ.1 i.succ) : StepRel i μ (addAlpha μ i h) := by
  refine ⟨?_, ?_, fun l h1 h2 => ?_⟩
  · rw [addAlpha_apply]; simp
  · rw [addAlpha_apply]; simp; omega
  · have h1' : (l : ℕ) ≠ i := fun h => h1 (Fin.ext (by simpa using h))
    have h2' : (l : ℕ) ≠ i + 1 := fun h => h2 (Fin.ext (by simpa using h))
    rw [addAlpha_apply]; simp [h1', h2']

/-- Given `μ`, the target `ν` of a step is unique. -/
lemma right_unique {ν' : WeakComp n m} (hs : StepRel i μ ν) (hs' : StepRel i μ ν') : ν = ν' := by
  rw [hs.eq_addAlpha, hs'.eq_addAlpha]

/-- Given `ν`, the source `μ` of a step is unique. -/
lemma left_unique {μ' : WeakComp n m} (hs : StepRel i μ ν) (hs' : StepRel i μ' ν) : μ = μ' := by
  rw [hs.eq_subAlpha, hs'.eq_subAlpha]

end StepRel

theorem stepRel_iff_addAlpha {i : Fin n} {μ ν : WeakComp n m} :
    StepRel i μ ν ↔ ∃ h, ν = addAlpha μ i h :=
  ⟨fun hs => ⟨hs.pos, hs.eq_addAlpha⟩, by rintro ⟨h, rfl⟩; exact StepRel.of_addAlpha h⟩

theorem stepRel_iff_subAlpha {i : Fin n} {μ ν : WeakComp n m} :
    StepRel i μ ν ↔ ∃ h, μ = subAlpha ν i h := by
  refine ⟨fun hs => ⟨hs.pos', hs.eq_subAlpha⟩, ?_⟩
  rintro ⟨h, rfl⟩
  have h' : 0 < (subAlpha ν i h).1 i.succ := by simp
  have := StepRel.of_addAlpha h'
  rwa [addAlpha_subAlpha] at this

/-- `ν` is the target of a step of colour `i` iff `ν_i > 0`. -/
theorem exists_stepRel_left_iff {i : Fin n} {ν : WeakComp n m} :
    (∃ μ, StepRel i μ ν) ↔ 0 < ν.1 i.castSucc :=
  ⟨fun ⟨_, hs⟩ => hs.pos', fun h => ⟨_, stepRel_iff_subAlpha.2 ⟨h, rfl⟩⟩⟩

/-- `μ` is the source of a step of colour `i` iff `μ_{i+1} > 0`. -/
theorem exists_stepRel_right_iff {i : Fin n} {μ : WeakComp n m} :
    (∃ ν, StepRel i μ ν) ↔ 0 < μ.1 i.succ :=
  ⟨fun ⟨_, hs⟩ => hs.pos, fun h => ⟨_, StepRel.of_addAlpha h⟩⟩

/-! ### Weights -/

/-- Weights: `ℤ^{n+1}` (the paper's weight lattice `P`, translated so that the weights of
`𝒱_{m,n}` are exactly the weak compositions). -/
abbrev Wt (n : ℕ) : Type := Fin (n + 1) → ℤ

/-- The weight of a weak composition. -/
def ofComp (μ : WeakComp n m) : Wt n := fun l => (μ.1 l : ℤ)

lemma ofComp_apply (μ : WeakComp n m) (l : Fin (n + 1)) : ofComp μ l = (μ.1 l : ℤ) := rfl

lemma ofComp_injective : Function.Injective (ofComp (n := n) (m := m)) := by
  intro μ ν h
  apply Subtype.ext; funext l
  have := congrFun h l
  simp only [ofComp_apply, Nat.cast_inj] at this
  exact this

@[simp] lemma ofComp_inj {μ ν : WeakComp n m} : ofComp μ = ofComp ν ↔ μ = ν :=
  ofComp_injective.eq_iff

/-- The simple root `α_i = e_i - e_{i+1}`. -/
def α (i : Fin n) : Wt n := Pi.single i.castSucc 1 - Pi.single i.succ 1

lemma α_apply (i : Fin n) (l : Fin (n + 1)) :
    α i l = (if l = i.castSucc then 1 else 0) - (if l = i.succ then 1 else 0) := by
  simp [α, Pi.single_apply]

/-- The pairing `⟨lam, α_i^∨⟩ = lam_i - lam_{i+1}`. -/
def pairing (lam : Wt n) (i : Fin n) : ℤ := lam i.castSucc - lam i.succ

/-- The height function `lam ↦ ∑_l (n - l) lam_l`, with `ht (α i) = 1`. -/
def ht : Wt n →+ ℤ where
  toFun lam := ∑ l, ((n : ℤ) - l) * lam l
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

lemma ht_apply (lam : Wt n) : ht lam = ∑ l, ((n : ℤ) - l) * lam l := rfl

lemma ht_single (a : Fin (n + 1)) (c : ℤ) : ht (Pi.single a c : Wt n) = ((n : ℤ) - a) * c := by
  rw [ht_apply]
  simp [Pi.single_apply, mul_ite]

@[simp] lemma ht_α (i : Fin n) : ht (α i) = 1 := by
  rw [α, map_sub, ht_single, ht_single]
  simp [Fin.val_succ]

lemma castSucc_ne_succ (i : Fin n) : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne

lemma pairing_α_self (i : Fin n) : pairing (α i) i = 2 := by
  simp [pairing, α, castSucc_ne_succ, (castSucc_ne_succ i).symm]

/-- `ν = μ + α_i` on weights. -/
theorem stepRel_iff_ofComp {i : Fin n} {μ ν : WeakComp n m} :
    StepRel i μ ν ↔ ofComp ν = ofComp μ + α i := by
  have hne : i.castSucc ≠ i.succ := castSucc_ne_succ i
  constructor
  · intro hs
    funext l
    simp only [Pi.add_apply, ofComp_apply, α_apply]
    by_cases h1 : l = i.castSucc
    · subst h1; simp [hne, hs.1]
    · by_cases h2 : l = i.succ
      · subst h2; simp [h1, hs.2.1]
      · simp [h1, h2, hs.2.2 l h1 h2]
  · intro h
    have e : ∀ l, (ν.1 l : ℤ) = μ.1 l + α i l := fun l => congrFun h l
    refine ⟨?_, ?_, fun l h1 h2 => ?_⟩
    · have := e i.castSucc; simp [α_apply, hne] at this; omega
    · have := e i.succ; simp [α_apply, hne.symm] at this; omega
    · have := e l; simp [α_apply, h1, h2] at this; omega

/-- The weights of `𝒱_{m,n}` (the weak compositions) form a finite set. -/
theorem support_finite : {lam : Wt n | ∃ μ : WeakComp n m, ofComp μ = lam}.Finite :=
  Set.finite_range _

lemma ht_ofComp_nonneg (μ : WeakComp n m) : 0 ≤ ht (ofComp μ) := by
  rw [ht_apply]
  refine Finset.sum_nonneg fun l _ => mul_nonneg ?_ (by simp [ofComp])
  have := l.isLt; omega

lemma ht_ofComp_le (μ : WeakComp n m) : ht (ofComp μ) ≤ n * m := by
  rw [ht_apply]
  have hm : (m : ℤ) = ∑ l, (μ.1 l : ℤ) := by exact_mod_cast μ.2.symm
  rw [hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (by simp [ofComp])
  simp

/-- The heights of the weights of `𝒱_{m,n}` are bounded. -/
theorem support_ht_bounded :
    ∀ lam ∈ {lam : Wt n | ∃ μ : WeakComp n m, ofComp μ = lam}, 0 ≤ ht lam ∧ ht lam ≤ n * m := by
  rintro _ ⟨μ, rfl⟩
  exact ⟨ht_ofComp_nonneg μ, ht_ofComp_le μ⟩


/-! ### Generalities on direct sums of pinched bimodules -/

section General

variable {k : Type u} [CommRing k] {A' B' : GrAlg k}

open GrBimod

/-- A direct sum all of whose summands but `s₀` vanish is isomorphic to the summand `s₀`
(`hom = π_{s₀}`, `inv = ι_{s₀}`). -/
noncomputable def directSumIsoSingle {S : Type} [Fintype S] [DecidableEq S]
    (Z : S → GrBimod A' B') (s₀ : S) (h : ∀ s, s ≠ s₀ → IsZero (Z s)) :
    directSum Z ≅ Z s₀ where
  hom := directSumπ Z s₀
  inv := directSumι Z s₀
  hom_inv_id := by
    rw [← directSum_total Z, Finset.sum_eq_single s₀]
    · intro s _ hs
      rw [(h s hs).eq_zero_of_tgt (directSumπ Z s), zero_comp]
    · intro h'; exact absurd (Finset.mem_univ s₀) h'
  inv_hom_id := directSum_ι_π_self Z s₀

@[simp] lemma directSumIsoSingle_hom {S : Type} [Fintype S] [DecidableEq S]
    (Z : S → GrBimod A' B') (s₀ : S) (h : ∀ s, s ≠ s₀ → IsZero (Z s)) :
    (directSumIsoSingle Z s₀ h).hom = directSumπ Z s₀ := rfl

@[simp] lemma directSumIsoSingle_inv {S : Type} [Fintype S] [DecidableEq S]
    (Z : S → GrBimod A' B') (s₀ : S) (h : ∀ s, s ≠ s₀ → IsZero (Z s)) :
    (directSumIsoSingle Z s₀ h).inv = directSumι Z s₀ := rfl

lemma directSumIsoSingle_hom_isHomogeneous {S : Type} [Fintype S] [DecidableEq S]
    (Z : S → GrBimod A' B') (s₀ : S) (h : ∀ s, s ≠ s₀ → IsZero (Z s)) :
    (directSumIsoSingle Z s₀ h).hom.IsHomogeneous 0 := directSumπ_isHomogeneous _ _

lemma directSumIsoSingle_inv_isHomogeneous {S : Type} [Fintype S] [DecidableEq S]
    (Z : S → GrBimod A' B') (s₀ : S) (h : ∀ s, s ≠ s₀ → IsZero (Z s)) :
    (directSumIsoSingle Z s₀ h).inv.IsHomogeneous 0 := directSumι_isHomogeneous _ _

/-- Naturality of the projection `π_{s₀}` with respect to `directSumMap`. -/
lemma directSumMap_π {S : Type} [Fintype S] [DecidableEq S] {Z Z' : S → GrBimod A' B'}
    (f : ∀ s, Z s ⟶ Z' s) (s₀ : S) :
    directSumMap f ≫ directSumπ Z' s₀ = directSumπ Z s₀ ≫ f s₀ :=
  hom_ext_apply fun x => by
    simp only [comp_toLin, LinearMap.comp_apply]
    erw [directSumπ_toLin_apply, directSumπ_toLin_apply, directSumMap_toLin_apply]

/-- A direct sum of zero objects is zero. -/
lemma isZero_directSum_of_isZero {S : Type} [Fintype S] [DecidableEq S]
    (Z : S → GrBimod A' B') (h : ∀ s, IsZero (Z s)) : IsZero (directSum Z) := by
  rw [IsZero.iff_id_eq_zero, ← directSum_total Z]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [(h s).eq_zero_of_tgt (directSumπ Z s), zero_comp]

/-- Naturality of `tensorDirectSumLeftIso` in the right factor. -/
lemma tensorDirectSumLeftIso_naturality {C' : GrAlg k} {S : Type} [Fintype S] [DecidableEq S]
    (P : S → GrBimod A' B') {N N' : GrBimod B' C'} (f : N ⟶ N') :
    whiskerLeft (directSum P) f ≫ (tensorDirectSumLeftIso P N').hom =
      (tensorDirectSumLeftIso P N).hom ≫ directSumMap (fun s => whiskerLeft (P s) f) :=
  tensor_hom_ext fun x y => by
    simp only [comp_toLin, LinearMap.comp_apply, whiskerLeft_toLin_tmul]
    erw [tensorDirectSumLeftIso_hom_toLin_tmul, tensorDirectSumLeftIso_hom_toLin_tmul]
    funext s
    erw [directSumMap_toLin_apply]
    rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → GrAlg k} {B : GrAlg k}

/-- Naturality of `piecePinchTensorIso` in the right factor. -/
lemma piecePinchTensorIso_naturality {i j : ι} (X : GrBimod (A i) (A j))
    {M M' : GrBimod (GrAlg.pi A) B} (f : M ⟶ M') :
    pieceMap (whiskerLeft (pinch A i j X) f) i ≫ (piecePinchTensorIso X M').hom =
      (piecePinchTensorIso X M).hom ≫ whiskerLeft X (pieceMap f j) := by
  show pieceMap _ i ≫ (pieceMap (pinchTensorIso' X M').hom i ≫ (pieceInflateIso _).hom) =
    (pieceMap (pinchTensorIso' X M).hom i ≫ (pieceInflateIso _).hom) ≫ _
  rw [← Category.assoc, ← pieceMap_comp, pinchTensorIso'_naturality_right, pieceMap_comp,
    Category.assoc, Category.assoc, ← pieceInflateIso_naturality]

variable {S : Type} [Fintype S] [DecidableEq S] (a b : S → ι)
  (X : ∀ s, GrBimod (A (a s)) (A (b s)))

/-- The `(∏ A, ∏ A)`-bimodule `⨁_s e_{a s} X_s e_{b s}`. -/
noncomputable abbrev sumPinch : GrBimod (GrAlg.pi A) (GrAlg.pi A) :=
  directSum (fun s => pinch A (a s) (b s) (X s))

/-- The weight pieces of `(⨁_s e_{a s} X_s e_{b s}) ⊗ M`, as a direct sum. -/
noncomputable def pieceSumPinchDecomp (M : GrBimod (GrAlg.pi A) B) (i : ι) :
    piece (tensor (sumPinch a b X) M) i ≅
      directSum (fun s => piece (tensor (pinch A (a s) (b s) (X s)) M) i) where
  hom := pieceMap (tensorDirectSumLeftIso _ M).hom i ≫ (pieceDirectSumIso _ i).hom
  inv := (pieceDirectSumIso _ i).inv ≫ pieceMap (tensorDirectSumLeftIso _ M).inv i
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← pieceMap_comp, Iso.hom_inv_id, pieceMap_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (pieceMap _ i), ← pieceMap_comp, Iso.inv_hom_id,
      pieceMap_id, Category.id_comp, Iso.inv_hom_id]

lemma pieceSumPinchDecomp_inv (M : GrBimod (GrAlg.pi A) B) (i : ι) :
    (pieceSumPinchDecomp a b X M i).inv =
      (pieceDirectSumIso _ i).inv ≫ pieceMap (tensorDirectSumLeftIso _ M).inv i := rfl

lemma pieceSumPinchDecomp_hom_isHomogeneous (M : GrBimod (GrAlg.pi A) B) (i : ι) :
    (pieceSumPinchDecomp a b X M i).hom.IsHomogeneous 0 :=
  Hom.IsHomogeneous.comp₀ (pieceMap_isHomogeneous (tensorDirectSumLeftIso_hom_isHomogeneous _ _))
    (pieceDirectSumIso_hom_isHomogeneous _ _)

lemma pieceSumPinchDecomp_naturality {M M' : GrBimod (GrAlg.pi A) B} (f : M ⟶ M') (i : ι) :
    pieceMap (whiskerLeft (sumPinch a b X) f) i ≫ (pieceSumPinchDecomp a b X M' i).hom =
      (pieceSumPinchDecomp a b X M i).hom ≫
        directSumMap (fun s => pieceMap (whiskerLeft (pinch A (a s) (b s) (X s)) f) i) := by
  show pieceMap _ i ≫ (pieceMap (tensorDirectSumLeftIso _ M').hom i ≫
      (pieceDirectSumIso _ i).hom) =
    (pieceMap (tensorDirectSumLeftIso _ M).hom i ≫ (pieceDirectSumIso _ i).hom) ≫ _
  rw [← Category.assoc, ← pieceMap_comp, tensorDirectSumLeftIso_naturality, pieceMap_comp,
    Category.assoc, Category.assoc, pieceDirectSumIso_naturality]

/-- The piece of weight `i` of `(⨁_s e_{a s} X_s e_{b s}) ⊗ M` vanishes if `i ∉ a(S)`. -/
lemma isZero_piece_sumPinch (M : GrBimod (GrAlg.pi A) B) (i : ι) (h : ∀ s, a s ≠ i) :
    IsZero (piece (tensor (sumPinch a b X) M) i) :=
  IsZero.of_iso (isZero_directSum_of_isZero _ fun s =>
    isZero_piece_tensor_pinch (Ne.symm (h s)) _ _) (pieceSumPinchDecomp a b X M i)

/-- If `s₀` is the only index with `a s = a s₀`, the piece of weight `a s₀` of
`(⨁_s e_{a s} X_s e_{b s}) ⊗ M` is `X_{s₀} ⊗ e_{b s₀} M` (degree `0`). -/
noncomputable def pieceSumPinchIso (M : GrBimod (GrAlg.pi A) B) (s₀ : S)
    (huniq : ∀ s, a s = a s₀ → s = s₀) :
    piece (tensor (sumPinch a b X) M) (a s₀) ≅ tensor (X s₀) (piece M (b s₀)) :=
  pieceSumPinchDecomp a b X M (a s₀) ≪≫
    directSumIsoSingle _ s₀ (fun s hs =>
      isZero_piece_tensor_pinch (fun h => hs (huniq s h.symm)) _ _) ≪≫
    piecePinchTensorIso (X s₀) M

lemma pieceSumPinchIso_hom_isHomogeneous (M : GrBimod (GrAlg.pi A) B) (s₀ : S)
    (huniq : ∀ s, a s = a s₀ → s = s₀) :
    (pieceSumPinchIso a b X M s₀ huniq).hom.IsHomogeneous 0 :=
  Iso.trans_hom_isHomogeneous₀ (pieceSumPinchDecomp_hom_isHomogeneous a b X M _)
    (Iso.trans_hom_isHomogeneous₀ (directSumIsoSingle_hom_isHomogeneous _ _ _)
      (piecePinchTensorIso_hom_isHomogeneous _ _))

lemma pieceSumPinchIso_inv_isHomogeneous (M : GrBimod (GrAlg.pi A) B) (s₀ : S)
    (huniq : ∀ s, a s = a s₀ → s = s₀) :
    (pieceSumPinchIso a b X M s₀ huniq).inv.IsHomogeneous 0 :=
  Iso.inv_isHomogeneous₀ _ (pieceSumPinchIso_hom_isHomogeneous a b X M s₀ huniq)

/-- Naturality of `pieceSumPinchIso` in `M`. -/
lemma pieceSumPinchIso_naturality {M M' : GrBimod (GrAlg.pi A) B} (f : M ⟶ M') (s₀ : S)
    (huniq : ∀ s, a s = a s₀ → s = s₀) :
    pieceMap (whiskerLeft (sumPinch a b X) f) (a s₀) ≫ (pieceSumPinchIso a b X M' s₀ huniq).hom =
      (pieceSumPinchIso a b X M s₀ huniq).hom ≫ whiskerLeft (X s₀) (pieceMap f (b s₀)) := by
  show _ ≫ ((pieceSumPinchDecomp a b X M' (a s₀)).hom ≫ (directSumπ _ s₀ ≫
      (piecePinchTensorIso (X s₀) M').hom)) =
    ((pieceSumPinchDecomp a b X M (a s₀)).hom ≫ (directSumπ _ s₀ ≫
      (piecePinchTensorIso (X s₀) M).hom)) ≫ _
  rw [← Category.assoc, pieceSumPinchDecomp_naturality, Category.assoc, Category.assoc,
    ← Category.assoc (directSumMap _), directSumMap_π, Category.assoc,
    piecePinchTensorIso_naturality]
  simp only [Category.assoc]

/-- The inverse of `pieceSumPinchIso` on pure tensors: `x ⊗ p ↦ ι_{s₀}(x) ⊗ p`. -/
lemma pieceVal_pieceSumPinchIso_inv_tmul (M : GrBimod (GrAlg.pi A) B) (s₀ : S)
    (huniq : ∀ s, a s = a s₀ → s = s₀) (x : X s₀) (p : piece M (b s₀)) :
    pieceVal ((pieceSumPinchIso a b X M s₀ huniq).inv.toLin (tmul x p)) =
      tmul (M := sumPinch a b X) (N := M) (Pi.single s₀ x) (pieceVal p) := by
  have h1 : pieceVal ((piecePinchTensorIso (X s₀) M).inv.toLin (tmul x p)) =
      tmul (M := pinch A (a s₀) (b s₀) (X s₀)) (N := M) x (pieceVal p) := by
    show pieceVal ((pieceMap (pinchTensorIso' (X s₀) M).inv (a s₀)).toLin
      ((pieceInflateIso _).inv.toLin (tmul x p))) = _
    rw [pieceVal_pieceMap, pieceInflateIso_inv_apply, pinchTensorIso'_inv_tmul]
  simp only [pieceSumPinchIso, Iso.trans_inv, directSumIsoSingle_inv, comp_toLin,
    LinearMap.comp_apply, pieceSumPinchDecomp_inv]
  rw [pieceVal_pieceMap]
  have h2 : ∀ z : piece (tensor (pinch A (a s₀) (b s₀) (X s₀)) M) (a s₀),
      (pieceVal ((pieceDirectSumIso (fun s => tensor (pinch A (a s) (b s) (X s)) M)
        (a s₀)).inv.toLin ((directSumι _ s₀).toLin z)) :
        ∀ s, tensor (pinch A (a s) (b s) (X s)) M) = Pi.single s₀ (pieceVal z) := by
    intro z
    funext s
    rw [pieceVal_pieceDirectSumIso_inv, directSumι_toLin_apply]
    by_cases hs : s = s₀
    · subst hs; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne hs, map_zero]
  rw [h2, h1]
  exact tensorDirectSumLeftIso_inv_toLin_single (fun s => pinch A (a s) (b s) (X s)) M s₀ x
    (pieceVal p)

end General

/-! ### The bimodules `E_i`, `F_i` and the objects of `𝒱_{m,n}` -/

section Defs

/-- The local bimodule `R^{L(μ) ∩ L(ν)}` as an `(R^{L(ν)}, R^{L(μ)})`-bimodule.  For a step
`(μ, ν)` of colour `i` this is the paper's `E_i(μ)`, and `Bim k ν μ` is the paper's `F_i(ν)`. -/
noncomputable def Bim (k : Type u) [CommRing k] {n m : ℕ} (μ ν : WeakComp n m) :
    Rinv k m (L ν) ⟶ Rinv k m (L μ) :=
  stepBimod k m (L ν) (L μ)

/-- The `(AA, AA)`-bimodule `⨁_μ E_i(μ){μ_{i+1} - 1}`, the image `𝕍_{m,n}(E_i)` of the
1-morphism `E_i` (paper, §5.2). -/
noncomputable def Ebimod (k : Type u) [CommRing k] (m : ℕ) {n : ℕ} (i : Fin n) :
    AA k n m ⟶ AA k n m :=
  sumPinch (A := fun μ : WeakComp n m => Rinv k m (L μ)) (fun p : Step n m i => p.1.2)
    (fun p => p.1.1) (fun p => GrBimod.shift (Bim k p.1.1 p.1.2) ((p.1.1.1 i.succ : ℤ) - 1))

/-- The `(AA, AA)`-bimodule `⨁_ν F_i(ν){ν_i - 1}`, the image `𝕍_{m,n}(F_i)` of the
1-morphism `F_i` (paper, §5.2). -/
noncomputable def Fbimod (k : Type u) [CommRing k] (m : ℕ) {n : ℕ} (i : Fin n) :
    AA k n m ⟶ AA k n m :=
  sumPinch (A := fun μ : WeakComp n m => Rinv k m (L μ)) (fun p : Step n m i => p.1.1)
    (fun p => p.1.2) (fun p => GrBimod.shift (Bim k p.1.2 p.1.1) ((p.1.2.1 i.castSucc : ℤ) - 1))

/-- The objects of `𝒱_{m,n} = ⨁_μ 𝒱_μ`, `𝒱_μ = ^{L(μ)}𝓑^∅`: `(AA, R)`-bimodules all of whose
weight pieces are singular Soergel bimodules. -/
def PV (k : Type u) [CommRing k] (n m : ℕ) : ObjectProperty (AA k n m ⟶ RR k m) :=
  fun M => ∀ μ : WeakComp n m, IsSingSoergel k m (L μ) ∅ (GrBimod.piece M μ)

/-- Objects concentrated in weight `lam` (all pieces of weight `ν` with `ν ≠ lam` vanish). -/
def wtZ (k : Type u) [CommRing k] (m : ℕ) {n : ℕ} (lam : Wt n) :
    ObjectProperty (AA k n m ⟶ RR k m) :=
  fun M => ∀ ν : WeakComp n m, ofComp ν ≠ lam → IsZero (GrBimod.piece M ν)

/-- The object `R_μ` of Notation 6.5 of the paper: the ring `R` as an
`(R^{L(μ)}, R)`-bimodule (`R^{L(μ) ∩ ∅}`, no grading shift), placed in weight `μ`. -/
noncomputable def Rmu (k : Type u) [CommRing k] {n m : ℕ} (μ : WeakComp n m) :
    AA k n m ⟶ RR k m :=
  GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) μ (stepBimod k m (L μ) ∅)

end Defs

/-! ### Result A: weight pieces of `E_i ≫ M` and `F_i ≫ M` -/

section PiecesEF

variable {k : Type u} [CommRing k] {i : Fin n} {μ ν : WeakComp n m}

open GrBimod

/-- `E_i ≫ M` in weight `ν = μ + α_i`: `E_i(μ){μ_{i+1} - 1} ⊗ M_μ` (degree `0`). -/
noncomputable def EpieceIso (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    piece (Ebimod k m i ≫ M) ν ≅ tensor (shift (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1)) (piece M μ) :=
  pieceSumPinchIso (A := fun μ : WeakComp n m => Rinv k m (L μ)) (fun p : Step n m i => p.1.2)
    (fun p => p.1.1) (fun p => GrBimod.shift (Bim k p.1.1 p.1.2) ((p.1.1.1 i.succ : ℤ) - 1)) M
    ⟨(μ, ν), hs⟩ (fun s h => Subtype.ext (Prod.ext (StepRel.left_unique s.2 (h ▸ hs)) h))

lemma EpieceIso_hom_isHomogeneous (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    (EpieceIso hs M).hom.IsHomogeneous 0 :=
  pieceSumPinchIso_hom_isHomogeneous _ _ _ _ _ _

lemma EpieceIso_inv_isHomogeneous (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    (EpieceIso hs M).inv.IsHomogeneous 0 :=
  pieceSumPinchIso_inv_isHomogeneous _ _ _ _ _ _

/-- Naturality of `EpieceIso` in `M`. -/
lemma EpieceIso_naturality (hs : StepRel i μ ν) {M M' : AA k n m ⟶ RR k m} (f : M ⟶ M') :
    pieceMap (whiskerLeft (Ebimod k m i) f) ν ≫ (EpieceIso hs M').hom =
      (EpieceIso hs M).hom ≫
        whiskerLeft (shift (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1)) (pieceMap f μ) :=
  pieceSumPinchIso_naturality (A := fun μ : WeakComp n m => Rinv k m (L μ))
    (fun p : Step n m i => p.1.2) (fun p => p.1.1)
    (fun p => GrBimod.shift (Bim k p.1.1 p.1.2) ((p.1.1.1 i.succ : ℤ) - 1)) f ⟨(μ, ν), hs⟩ _

/-- The inverse of `EpieceIso` on pure tensors: `x ⊗ p ↦ ι_{(μ,ν)}(x) ⊗ p`. -/
lemma pieceVal_EpieceIso_inv_tmul (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m)
    (x : Bim k μ ν) (p : piece M μ) :
    pieceVal ((EpieceIso hs M).inv.toLin (tmul (M := shift (Bim k μ ν) ((μ.1 i.succ : ℤ) - 1))
      (N := piece M μ) x p)) =
      tmul (M := Ebimod k m i) (N := M) (Pi.single (⟨(μ, ν), hs⟩ : Step n m i) x) (pieceVal p) :=
  pieceVal_pieceSumPinchIso_inv_tmul (A := fun μ : WeakComp n m => Rinv k m (L μ))
    (fun p : Step n m i => p.1.2) (fun p => p.1.1)
    (fun p => GrBimod.shift (Bim k p.1.1 p.1.2) ((p.1.1.1 i.succ : ℤ) - 1)) M ⟨(μ, ν), hs⟩ _ x p

/-- `E_i ≫ M` vanishes in a weight `ν` with `ν_i = 0` (not the target of a step). -/
lemma isZero_piece_E (M : AA k n m ⟶ RR k m) (hν : ν.1 i.castSucc = 0) :
    IsZero (piece (Ebimod k m i ≫ M) ν) :=
  isZero_piece_sumPinch (A := fun μ : WeakComp n m => Rinv k m (L μ))
    (fun p : Step n m i => p.1.2) _ _ M ν (fun s h => by
      have := s.2.pos'; rw [h, hν] at this; exact Nat.lt_irrefl 0 this)

/-- `F_i ≫ M` in weight `μ = ν - α_i`: `F_i(ν){ν_i - 1} ⊗ M_ν` (degree `0`). -/
noncomputable def FpieceIso (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    piece (Fbimod k m i ≫ M) μ ≅
      tensor (shift (Bim k ν μ) ((ν.1 i.castSucc : ℤ) - 1)) (piece M ν) :=
  pieceSumPinchIso (A := fun μ : WeakComp n m => Rinv k m (L μ)) (fun p : Step n m i => p.1.1)
    (fun p => p.1.2) (fun p => GrBimod.shift (Bim k p.1.2 p.1.1) ((p.1.2.1 i.castSucc : ℤ) - 1))
    M ⟨(μ, ν), hs⟩ (fun s h => Subtype.ext (Prod.ext h (StepRel.right_unique s.2 (h ▸ hs))))

lemma FpieceIso_hom_isHomogeneous (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    (FpieceIso hs M).hom.IsHomogeneous 0 :=
  pieceSumPinchIso_hom_isHomogeneous _ _ _ _ _ _

lemma FpieceIso_inv_isHomogeneous (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m) :
    (FpieceIso hs M).inv.IsHomogeneous 0 :=
  pieceSumPinchIso_inv_isHomogeneous _ _ _ _ _ _

/-- Naturality of `FpieceIso` in `M`. -/
lemma FpieceIso_naturality (hs : StepRel i μ ν) {M M' : AA k n m ⟶ RR k m} (f : M ⟶ M') :
    pieceMap (whiskerLeft (Fbimod k m i) f) μ ≫ (FpieceIso hs M').hom =
      (FpieceIso hs M).hom ≫
        whiskerLeft (shift (Bim k ν μ) ((ν.1 i.castSucc : ℤ) - 1)) (pieceMap f ν) :=
  pieceSumPinchIso_naturality (A := fun μ : WeakComp n m => Rinv k m (L μ))
    (fun p : Step n m i => p.1.1) (fun p => p.1.2)
    (fun p => GrBimod.shift (Bim k p.1.2 p.1.1) ((p.1.2.1 i.castSucc : ℤ) - 1)) f ⟨(μ, ν), hs⟩ _

/-- The inverse of `FpieceIso` on pure tensors: `x ⊗ p ↦ ι_{(μ,ν)}(x) ⊗ p`. -/
lemma pieceVal_FpieceIso_inv_tmul (hs : StepRel i μ ν) (M : AA k n m ⟶ RR k m)
    (x : Bim k ν μ) (p : piece M ν) :
    pieceVal ((FpieceIso hs M).inv.toLin
      (tmul (M := shift (Bim k ν μ) ((ν.1 i.castSucc : ℤ) - 1)) (N := piece M ν) x p)) =
      tmul (M := Fbimod k m i) (N := M) (Pi.single (⟨(μ, ν), hs⟩ : Step n m i) x) (pieceVal p) :=
  pieceVal_pieceSumPinchIso_inv_tmul (A := fun μ : WeakComp n m => Rinv k m (L μ))
    (fun p : Step n m i => p.1.1) (fun p => p.1.2)
    (fun p => GrBimod.shift (Bim k p.1.2 p.1.1) ((p.1.2.1 i.castSucc : ℤ) - 1)) M ⟨(μ, ν), hs⟩ _ x p

/-- `F_i ≫ M` vanishes in a weight `μ` with `μ_{i+1} = 0` (not the source of a step). -/
lemma isZero_piece_F (M : AA k n m ⟶ RR k m) (hμ : μ.1 i.succ = 0) :
    IsZero (piece (Fbimod k m i ≫ M) μ) :=
  isZero_piece_sumPinch (A := fun μ : WeakComp n m => Rinv k m (L μ))
    (fun p : Step n m i => p.1.1) _ _ M μ (fun s h => by
      have := s.2.pos; rw [h, hμ] at this; exact Nat.lt_irrefl 0 this)

end PiecesEF

/-! ### Result B: the bimodules `stepBimod J K` are singular Soergel bimodules -/

section StepBimod

variable {k : Type u} [CommRing k]

/-- `R^{J ∩ I} ⊗_{R^I} R^{I ∩ K} ≅ R^{J ∩ K}` (product of polynomials) when `I ⊆ J` and
`I ∩ K = J ∩ K` (degree `0`). -/
noncomputable def stepBimodCompIsoLeft {J I K : Set (Fin (m - 1))} (hIJ : I ⊆ J)
    (h : I ∩ K = J ∩ K) : stepBimod k m J I ≫ stepBimod k m I K ≅ stepBimod k m J K :=
  GrBimod.tensorIso (inclBimodIso Set.inter_subset_left Set.inter_subset_right hIJ (subset_refl I)
      (Set.inter_eq_right.2 hIJ)) (Iso.refl (stepBimod k m I K)) ≪≫
    GrBimod.tensorOfAlgHomsLeftIso (Rinv.incl hIJ) (stepBimod k m I K) ≪≫
    inclBimodIso (Set.inter_subset_left.trans hIJ) Set.inter_subset_right
      Set.inter_subset_left Set.inter_subset_right h

lemma stepBimodCompIsoLeft_hom_isHomogeneous {J I K : Set (Fin (m - 1))} (hIJ : I ⊆ J)
    (h : I ∩ K = J ∩ K) : (stepBimodCompIsoLeft (k := k) hIJ h).hom.IsHomogeneous 0 :=
  GrBimod.Iso.trans_hom_isHomogeneous₀
    (GrBimod.tensorIso_hom_isHomogeneous (inclBimodIso_hom_isHomogeneous _ _ _ _ _)
      (GrBimod.Hom.isHomogeneous_id _))
    (GrBimod.Iso.trans_hom_isHomogeneous₀ (GrBimod.tensorOfAlgHomsLeftIso_hom_isHomogeneous _ _)
      (inclBimodIso_hom_isHomogeneous _ _ _ _ _))

/-- `R^{J ∩ I} ⊗_{R^I} R^{I ∩ K} ≅ R^{J ∩ K}` (product of polynomials) when `I ⊆ K` and
`J ∩ I = J ∩ K` (degree `0`). -/
noncomputable def stepBimodCompIsoRight {J I K : Set (Fin (m - 1))} (hIK : I ⊆ K)
    (h : J ∩ I = J ∩ K) : stepBimod k m J I ≫ stepBimod k m I K ≅ stepBimod k m J K :=
  GrBimod.tensorIso (Iso.refl (stepBimod k m J I))
      (inclBimodIso Set.inter_subset_left Set.inter_subset_right (subset_refl I) hIK
        (Set.inter_eq_left.2 hIK)) ≪≫
    GrBimod.tensorOfAlgHomsRightIso (Rinv.incl hIK) (stepBimod k m J I) ≪≫
    inclBimodIso Set.inter_subset_left (Set.inter_subset_right.trans hIK)
      Set.inter_subset_left Set.inter_subset_right h

lemma stepBimodCompIsoRight_hom_isHomogeneous {J I K : Set (Fin (m - 1))} (hIK : I ⊆ K)
    (h : J ∩ I = J ∩ K) : (stepBimodCompIsoRight (k := k) hIK h).hom.IsHomogeneous 0 :=
  GrBimod.Iso.trans_hom_isHomogeneous₀
    (GrBimod.tensorIso_hom_isHomogeneous (GrBimod.Hom.isHomogeneous_id _)
      (inclBimodIso_hom_isHomogeneous _ _ _ _ _))
    (GrBimod.Iso.trans_hom_isHomogeneous₀ (GrBimod.tensorOfAlgHomsRightIso_hom_isHomogeneous _ _)
      (inclBimodIso_hom_isHomogeneous _ _ _ _ _))

/-- `R^{J ∩ J} ≅ R^J` as `(R^J, R^J)`-bimodules (the identity 1-morphism), degree `0`. -/
noncomputable def stepBimodSelfIso (J : Set (Fin (m - 1))) :
    stepBimod k m J J ≅ 𝟙 (Rinv k m J) :=
  inclBimodIso Set.inter_subset_left Set.inter_subset_right (subset_refl J) (subset_refl J)
    (Set.inter_self J)

lemma stepBimodSelfIso_hom_isHomogeneous (J : Set (Fin (m - 1))) :
    (stepBimodSelfIso (k := k) J).hom.IsHomogeneous 0 :=
  inclBimodIso_hom_isHomogeneous _ _ _ _ _

lemma differByOne_sdiff_singleton {J : Set (Fin (m - 1))} {s : Fin (m - 1)} (hs : s ∈ J) :
    DifferByOne J (J \ {s}) := by
  have := DifferByOne.insert_left (J := J \ {s}) (s := s) (by simp)
  rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs] at this

lemma differByOne_sdiff_singleton' {J : Set (Fin (m - 1))} {s : Fin (m - 1)} (hs : s ∈ J) :
    DifferByOne (J \ {s}) J :=
  (differByOne_sdiff_singleton hs).symm

/-- A single step `stepBimod J J'` with `DifferByOne J J'` is a singular Soergel bimodule. -/
lemma isSingSoergel_stepBimod_of_differByOne {J J' : Set (Fin (m - 1))} (h : DifferByOne J J') :
    IsSingSoergel k m J J' (stepBimod k m J J') :=
  IsSingSoergel.of_iso (IsSingSoergel.of_BS (SingExpr.single h)) (BSSingleIso h).symm
    (GrBimod.Iso.symm_hom_isHomogeneous₀ (BSSingleIso_hom_isHomogeneous h))

/-- **Downward steps.** For `J' ⊆ J`, `R^{J'}` as an `(R^J, R^{J'})`-bimodule is a singular
Soergel bimodule: it is the Bott–Samelson bimodule of any expression from `J` down to `J'`
removing one reflection at a time. -/
theorem isSingSoergel_stepBimod_of_subset {J J' : Set (Fin (m - 1))} (h : J' ⊆ J) :
    IsSingSoergel k m J J' (stepBimod k m J J') := by
  induction hn : (J \ J').ncard generalizing J with
  | zero =>
    have hJ : J = J' :=
      Set.Subset.antisymm (Set.sdiff_eq_empty.1 ((Set.ncard_eq_zero).1 hn)) h
    subst hJ
    exact IsSingSoergel.of_iso (IsSingSoergel.id J) (stepBimodSelfIso J)
      (stepBimodSelfIso_hom_isHomogeneous J)
  | succ d ih =>
    obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero (s := J \ J')
      (by rw [hn]; exact Nat.succ_ne_zero d)
    have hsJ : s ∈ J := hs.1
    have h1 : J' ⊆ J \ {s} := fun x hx => ⟨h hx, fun hxs => hs.2 (hxs ▸ hx)⟩
    have hd : ((J \ {s}) \ J').ncard = d := by
      rw [sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hs, hn]; rfl
    have hstep := isSingSoergel_stepBimod_of_differByOne (k := k) (differByOne_sdiff_singleton hsJ)
    exact IsSingSoergel.of_iso (hstep.comp (ih h1 hd))
      (stepBimodCompIsoLeft (I := J \ {s}) Set.sdiff_subset
        (by rw [Set.inter_eq_right.2 h1, Set.inter_eq_right.2 h])).symm
      (GrBimod.Iso.symm_hom_isHomogeneous₀ (stepBimodCompIsoLeft_hom_isHomogeneous _ _))

/-- **Upward steps.** For `J ⊆ J'`, `R^J` as an `(R^J, R^{J'})`-bimodule is a singular Soergel
bimodule. -/
theorem isSingSoergel_stepBimod_of_supset {J J' : Set (Fin (m - 1))} (h : J ⊆ J') :
    IsSingSoergel k m J J' (stepBimod k m J J') := by
  induction hn : (J' \ J).ncard generalizing J' with
  | zero =>
    have hJ : J' = J :=
      Set.Subset.antisymm (Set.sdiff_eq_empty.1 ((Set.ncard_eq_zero).1 hn)) h
    subst hJ
    exact IsSingSoergel.of_iso (IsSingSoergel.id J') (stepBimodSelfIso J')
      (stepBimodSelfIso_hom_isHomogeneous J')
  | succ d ih =>
    obtain ⟨s, hs⟩ := Set.nonempty_of_ncard_ne_zero (s := J' \ J)
      (by rw [hn]; exact Nat.succ_ne_zero d)
    have hsJ : s ∈ J' := hs.1
    have h1 : J ⊆ J' \ {s} := fun x hx => ⟨h hx, fun hxs => hs.2 (hxs ▸ hx)⟩
    have hd : ((J' \ {s}) \ J).ncard = d := by
      rw [sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hs, hn]; rfl
    have hstep := isSingSoergel_stepBimod_of_differByOne (k := k)
      (differByOne_sdiff_singleton' hsJ)
    exact IsSingSoergel.of_iso ((ih h1 hd).comp hstep)
      (stepBimodCompIsoRight (I := J' \ {s}) Set.sdiff_subset
        (by rw [Set.inter_eq_left.2 h1, Set.inter_eq_left.2 h])).symm
      (GrBimod.Iso.symm_hom_isHomogeneous₀ (stepBimodCompIsoRight_hom_isHomogeneous _ _))

/-- For all `J, K`, `R^{J ∩ K}` as an `(R^J, R^K)`-bimodule is a singular Soergel bimodule:
`R^{J ∩ K} ≅ R^{J ∩ K} ⊗_{R^{J∩K}} R^{J ∩ K}`, a downward followed by an upward step. -/
theorem isSingSoergel_stepBimod (J K : Set (Fin (m - 1))) :
    IsSingSoergel k m J K (stepBimod k m J K) :=
  IsSingSoergel.of_iso
    ((isSingSoergel_stepBimod_of_subset (k := k) (Set.inter_subset_left : J ∩ K ⊆ J)).comp
      (isSingSoergel_stepBimod_of_supset (Set.inter_subset_right : J ∩ K ⊆ K)))
    (stepBimodCompIsoLeft (I := J ∩ K) Set.inter_subset_left
      (by rw [Set.inter_assoc, Set.inter_self])).symm
    (GrBimod.Iso.symm_hom_isHomogeneous₀ (stepBimodCompIsoLeft_hom_isHomogeneous _ _))

/-- **Result B.** `Bim k μ ν = R^{L(μ) ∩ L(ν)}` is an object of `^{L(ν)}𝓑^{L(μ)}`; for a step
`(μ, ν)` of colour `i` this says `E_i(μ) ∈ ^{L(μ+α_i)}𝓑^{L(μ)}` and
`F_i(μ + α_i) ∈ ^{L(μ)}𝓑^{L(μ+α_i)}`. -/
theorem isSingSoergel_Bim (μ ν : WeakComp n m) :
    IsSingSoergel k m (L ν) (L μ) (Bim k μ ν) :=
  isSingSoergel_stepBimod _ _

/-- `E_i(μ) ∈ ^{L(μ+α_i)}𝓑^{L(μ)}`. -/
theorem isSingSoergel_E {i : Fin n} {μ ν : WeakComp n m} (_hs : StepRel i μ ν) :
    IsSingSoergel k m (L ν) (L μ) (Bim k μ ν) :=
  isSingSoergel_Bim μ ν

/-- `F_i(ν) ∈ ^{L(ν-α_i)}𝓑^{L(ν)}`. -/
theorem isSingSoergel_F {i : Fin n} {μ ν : WeakComp n m} (_hs : StepRel i μ ν) :
    IsSingSoergel k m (L μ) (L ν) (Bim k ν μ) :=
  isSingSoergel_Bim ν μ

end StepBimod

/-! ### Weights of objects: `wtZ` -/

section WtZ

variable {k : Type u} [CommRing k]

open GrBimod

namespace wtZ

variable {lam lam' : Wt n} {M M' : AA k n m ⟶ RR k m}

/-- An object concentrated in a weight which is not a weak composition is zero. -/
theorem isZero (h : wtZ k m lam M) (hlam : ∀ μ : WeakComp n m, ofComp μ ≠ lam) : IsZero M :=
  (isZero_iff_piece (M := M)).2 fun ν => h ν (hlam ν)

/-- There are no nonzero morphisms between objects concentrated in different weights. -/
theorem hom_eq_zero (h : wtZ k m lam M) (h' : wtZ k m lam' M') (hne : lam ≠ lam') (f : M ⟶ M') :
    f = 0 :=
  (eq_zero_iff_pieceMap f).2 fun ν => by
    by_cases hν : ofComp ν = lam
    · exact (h' ν (fun e => hne (hν.symm.trans e))).eq_zero_of_tgt _
    · exact (h ν hν).eq_zero_of_src _

/-- `wtZ lam` is closed under isomorphisms (of any degree). -/
theorem of_iso (h : wtZ k m lam M) (e : M ≅ M') : wtZ k m lam M' := fun ν hν =>
  IsZero.of_iso (h ν hν) ((pieceFunctor (fun μ : WeakComp n m => Rinv k m (L μ)) (RR k m) ν).mapIso
    e.symm)

instance : (wtZ k m lam).IsClosedUnderIsomorphisms := ⟨fun e h => of_iso h e⟩

/-- **Result C.** `wtZ lam M → wtZ lam (M ≫ B)`. -/
theorem comp_right (h : wtZ k m lam M) (B : RR k m ⟶ RR k m) : wtZ k m lam (M ≫ B) :=
  fun ν hν => IsZero.of_iso (isZero_tensor_left (h ν hν) B) (pieceTensorIso M B ν)

/-- **Result C.** `E_i` raises the weight by `α_i`. -/
theorem E (h : wtZ k m lam M) (i : Fin n) : wtZ k m (lam + α i) (Ebimod k m i ≫ M) :=
  fun ν hν => by
    by_cases hν0 : ν.1 i.castSucc = 0
    · exact isZero_piece_E M hν0
    · obtain ⟨μ, hs⟩ := exists_stepRel_left_iff.2 (Nat.pos_of_ne_zero hν0)
      have hμ : ofComp μ ≠ lam := fun e => hν (by rw [stepRel_iff_ofComp.1 hs, e])
      exact IsZero.of_iso (isZero_tensor_right _ (h μ hμ)) (EpieceIso hs M)

/-- **Result C.** `F_i` lowers the weight by `α_i`. -/
theorem F (h : wtZ k m lam M) (i : Fin n) : wtZ k m (lam - α i) (Fbimod k m i ≫ M) :=
  fun μ hμ => by
    by_cases hμ0 : μ.1 i.succ = 0
    · exact isZero_piece_F M hμ0
    · obtain ⟨ν, hs⟩ := exists_stepRel_right_iff.2 (Nat.pos_of_ne_zero hμ0)
      have hν : ofComp ν ≠ lam := fun e => hμ (by
        rw [eq_sub_iff_add_eq, ← e, stepRel_iff_ofComp.1 hs])
      exact IsZero.of_iso (isZero_tensor_right _ (h ν hν)) (FpieceIso hs M)

end wtZ

/-- An inflated bimodule `inflate μ N` is concentrated in weight `μ`. -/
theorem wtZ_inflate {μ : WeakComp n m} (N : Rinv k m (L μ) ⟶ RR k m) :
    wtZ k m (ofComp μ) (GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) μ N) :=
  fun _ hν => isZero_piece_inflate (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := μ) N
    (fun h => hν (h ▸ rfl))

end WtZ

/-! ### Closure properties of `PV` (Result C) -/

section PVClosure

variable {k : Type u} [CommRing k]

open GrBimod

namespace PV

variable {M M' : AA k n m ⟶ RR k m}

/-- `PV` is closed under degree-`0` isomorphisms. -/
theorem of_iso (h : PV k n m M) (e : M' ≅ M) (he : e.hom.IsHomogeneous 0) : PV k n m M' :=
  fun μ => IsSingSoergel.of_iso (h μ)
    ((pieceFunctor (fun μ : WeakComp n m => Rinv k m (L μ)) (RR k m) μ).mapIso e)
    (pieceMap_isHomogeneous he)

/-- Zero objects are in `𝒱_{m,n}`. -/
theorem of_isZero (h : IsZero M) : PV k n m M :=
  fun μ => IsSingSoergel.of_isZero ((isZero_iff_piece (M := M)).1 h μ)

/-- **Result C.** `𝒱_{m,n}` is stable under right tensoring with Soergel bimodules:
`piece (M ≫ B) μ ≅ piece M μ ≫ B`. -/
theorem comp_right (h : PV k n m M) {B : RR k m ⟶ RR k m} (hB : Pℬ k m B) : PV k n m (M ≫ B) :=
  fun μ => IsSingSoergel.of_iso ((h μ).comp hB) (pieceTensorIso M B μ)
    (pieceTensorIso_hom_isHomogeneous _ _ _)

/-- **Result C.** `𝒱_{m,n}` is stable under `E_i`. -/
theorem E (h : PV k n m M) (i : Fin n) : PV k n m (Ebimod k m i ≫ M) := fun ν => by
  by_cases hν0 : ν.1 i.castSucc = 0
  · exact IsSingSoergel.of_isZero (isZero_piece_E M hν0)
  · obtain ⟨μ, hs⟩ := exists_stepRel_left_iff.2 (Nat.pos_of_ne_zero hν0)
    exact IsSingSoergel.of_iso (((isSingSoergel_Bim μ ν).shift _).comp (h μ)) (EpieceIso hs M)
      (EpieceIso_hom_isHomogeneous hs M)

/-- **Result C.** `𝒱_{m,n}` is stable under `F_i`. -/
theorem F (h : PV k n m M) (i : Fin n) : PV k n m (Fbimod k m i ≫ M) := fun μ => by
  by_cases hμ0 : μ.1 i.succ = 0
  · exact IsSingSoergel.of_isZero (isZero_piece_F M hμ0)
  · obtain ⟨ν, hs⟩ := exists_stepRel_right_iff.2 (Nat.pos_of_ne_zero hμ0)
    exact IsSingSoergel.of_iso (((isSingSoergel_Bim ν μ).shift _).comp (h ν)) (FpieceIso hs M)
      (FpieceIso_hom_isHomogeneous hs M)

/-- An inflated singular Soergel bimodule `inflate μ N`, `N ∈ ^{L(μ)}𝓑^∅`, is in `𝒱_{m,n}`. -/
theorem inflate {μ : WeakComp n m} {N : Rinv k m (L μ) ⟶ RR k m}
    (hN : IsSingSoergel k m (L μ) ∅ N) :
    PV k n m (GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) μ N) := fun ν => by
  by_cases h : ν = μ
  · subst h
    exact IsSingSoergel.of_iso hN
      (pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := ν) N)
      (pieceInflateIso_hom_isHomogeneous (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := ν) N)
  · exact IsSingSoergel.of_isZero
      (isZero_piece_inflate (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := μ) N h)

/-- **Result E.** Each summand `inflate μ (piece M μ)` of the weight decomposition
`pieceIso M : M ≅ ⨁_μ inflate μ (piece M μ)` (degree `0`) of an object of `𝒱_{m,n}` is an
object of `𝒱_{m,n}` concentrated in weight `μ`. -/
theorem inflate_piece (h : PV k n m M) (μ : WeakComp n m) :
    PV k n m (GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) μ (piece M μ)) ∧
      wtZ k m (ofComp μ)
        (GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) μ (piece M μ)) :=
  ⟨inflate (h μ), wtZ_inflate _⟩

end PV

/-- **Result E.** An object concentrated in weight `μ` is (degree-`0`) isomorphic to the inflation
of its piece of weight `μ`. -/
noncomputable def wtZ.isoInflate {μ : WeakComp n m} {M : AA k n m ⟶ RR k m}
    (h : wtZ k m (ofComp μ) M) :
    M ≅ GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) μ (piece M μ) :=
  pieceIso M ≪≫ directSumIsoSingle _ μ (fun ν hν =>
    (inflateFunctor (fun ν : WeakComp n m => Rinv k m (L ν)) (RR k m) ν).map_isZero
      (h ν (ofComp_injective.ne hν)))

lemma wtZ.isoInflate_hom_isHomogeneous {μ : WeakComp n m} {M : AA k n m ⟶ RR k m}
    (h : wtZ k m (ofComp μ) M) : (wtZ.isoInflate h).hom.IsHomogeneous 0 :=
  GrBimod.Iso.trans_hom_isHomogeneous₀ (pieceIso_hom_isHomogeneous M)
    (directSumIsoSingle_hom_isHomogeneous _ _ _)

/-! ### Result D: the objects `R_μ` -/

/-- `R_μ ∈ 𝒱_{m,n}`: `R^{L(μ) ∩ ∅}` is a singular Soergel bimodule in `^{L(μ)}𝓑^∅`. -/
theorem PV_Rmu (μ : WeakComp n m) : PV k n m (Rmu k μ) :=
  PV.inflate (isSingSoergel_stepBimod_of_subset (Set.empty_subset _))

/-- `R_μ` is concentrated in weight `μ`. -/
theorem wtZ_Rmu (μ : WeakComp n m) : wtZ k m (ofComp μ) (Rmu k μ) :=
  wtZ_inflate _

end PVClosure

end Vmn

end CatSW

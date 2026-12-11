/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.MergeSplit

/-!
# Generation of `𝒱_{m,n}` by `R_{μ₀}` (paper, Lemma 6.8)

Assume `m ≤ n + 1` and let `μ₀ = (1, …, 1, 0, …, 0)` (`mu0`), so that `L(μ₀) = ∅`, and
`R₀ = R_{μ₀}` (`R0`).

* **`BS_isGradedSummand_word`** (Lemma 6.8, in the form needed later): for every weight `μ` and
  every singular expression `e = (L(μ) = J_0, …, J_d = ∅)`, a grading shift of
  `inflate μ (BS e)` is a graded direct summand of `W(R₀)` for some word `W` in the `E_i`, `F_i`.
* `BS_retract_word`: the same as a retract in the category of `(AA, R)`-bimodules (all degrees).
* **`PV_sum_retract_word`**: every object `M` of `𝒱_{m,n}` is a finite "sum of retracts" of
  objects `W_j(R₀)`: there are `inc j : M ⟶ W_j(R₀)`, `pr j : W_j(R₀) ⟶ M` with
  `∑ j, inc j ≫ pr j = 𝟙 M`.

The combinatorics (paper, proof of the Claim in Lemma 6.8): two weak compositions with the same
`L` are connected by moves `(…, 0, b, …) ↔ (…, b, 0, …)` on adjacent parts (`moves_of_L_eq`);
every subset of `S` is an `L(ν)` (`exists_L_eq`, uses `m ≤ n + 1`); adjacent blocks can be put in
adjacent positions (`exists_merge`).
-/

@[expose] public section

open CategoryTheory

namespace CatSW

namespace Vmn

universe u

open WeakComp GrBimod

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### The weight `μ₀` -/

/-- The weight `μ₀ = (1, …, 1, 0, …, 0)` (`m` ones), for `m ≤ n + 1`. -/
def mu0 (hm : m ≤ n + 1) : WeakComp n m :=
  ⟨fun l => if (l : ℕ) < m then 1 else 0, by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_eq_of_equiv_fin]
    exact
      { toFun := fun l => ⟨l.1, (Finset.mem_filter.1 l.2).2⟩
        invFun := fun j => ⟨⟨j, by omega⟩, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩

lemma mu0_apply (hm : m ≤ n + 1) (l : Fin (n + 1)) :
    (mu0 hm).1 l = if (l : ℕ) < m then 1 else 0 := rfl

lemma partialSumNat_mu0 (hm : m ≤ n + 1) {l : ℕ} (hl : l ≤ m) :
    partialSumNat (mu0 hm) l = l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [partialSumNat_succ, ih (by omega), dite_eq_left (by omega)]
    simp only [mu0_apply]
    rw [ite_eq_left (by omega)]

/-- `L(μ₀) = ∅`. -/
lemma L_mu0 (hm : m ≤ n + 1) : L (mu0 hm) = ∅ := by
  ext j
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_L_iff_nat]
  intro h
  have := h ((j : ℕ) + 1) (by have := j.isLt; omega)
  rw [partialSumNat_mu0 hm (by have := j.isLt; omega)] at this
  exact this rfl

/-- `R₀ = R_{μ₀}`: the regular bimodule `R` placed in weight `μ₀`. -/
noncomputable def R0 (k : Type u) [CommRing k] (hm : m ≤ n + 1) : AA k n m ⟶ RR k m :=
  Rmu k (mu0 hm)


/-! ### Combinatorics of weak compositions -/

section Comb

/-- `L(ν)` in terms of partial sums: `j ∈ L ν` iff `j + 1` is no partial sum of `ν`. -/
lemma mem_L_iff' {ν : WeakComp n m} {j : Fin (m - 1)} :
    j ∈ L ν ↔ ∀ l ≤ n + 1, (j : ℕ) + 1 ≠ partialSumNat ν l := mem_L_iff_nat

/-- A move `(…, 0, b, …) → (…, b, 0, …)` on the parts `i, i+1` (realized by `E_i^b`, undone by
`F_i^b`). -/
def Move (ν μ : WeakComp n m) : Prop :=
  ∃ i : Fin n, ν.1 i.castSucc = 0 ∧ μ = iterAlpha ν i (ν.1 i.succ)

/-- A move does not change `L`. -/
lemma L_iterAlpha_of_zero (ν : WeakComp n m) (i : Fin n) (hν : ν.1 i.castSucc = 0) :
    L (iterAlpha ν i (ν.1 i.succ)) = L ν := by
  have e1 := partialSumNat_succ_of_lt ν i.castSucc
  rw [hν, add_zero] at e1
  have e2 := partialSumNat_succ_succ ν i
  ext j
  rw [mem_L_iff', mem_L_iff']
  constructor
  · intro h l hl
    by_cases hli : l = (i : ℕ) + 1
    · subst hli
      have := h i (by omega)
      rw [partialSumNat_iterAlpha ν i le_rfl, ite_eq_right (by omega), add_zero] at this
      simp only [Fin.val_castSucc] at e1
      omega
    · have := h l hl
      rw [partialSumNat_iterAlpha ν i le_rfl, ite_eq_right hli, add_zero] at this
      exact this
  · intro h l hl
    rw [partialSumNat_iterAlpha ν i le_rfl]
    split_ifs with hli
    · subst hli
      have := h ((i : ℕ) + 2) (by omega)
      omega
    · rw [add_zero]; exact h l hl

lemma Move.L_eq {ν μ : WeakComp n m} (h : Move ν μ) : L μ = L ν := by
  obtain ⟨i, hi, rfl⟩ := h
  exact L_iterAlpha_of_zero ν i hi

lemma L_eq_of_eqvGen {ν μ : WeakComp n m} (h : Relation.EqvGen Move ν μ) : L ν = L μ := by
  induction h with
  | rel _ _ h => exact h.L_eq.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Weights all of whose zero parts come at the end. -/
def Sorted (ν : WeakComp n m) : Prop :=
  ∀ l l' : Fin (n + 1), l ≤ l' → ν.1 l = 0 → ν.1 l' = 0

/-- The measure `∑_{ν_l ≠ 0} l`, decreased by moves. -/
def zeroMeasure (ν : WeakComp n m) : ℕ := ∑ l : Fin (n + 1), if ν.1 l = 0 then 0 else (l : ℕ)

lemma zeroMeasure_move (ν : WeakComp n m) (i : Fin n) (hν : ν.1 i.castSucc = 0)
    (hb : 0 < ν.1 i.succ) : zeroMeasure (iterAlpha ν i (ν.1 i.succ)) + 1 = zeroMeasure ν := by
  have key : ∀ l : Fin (n + 1),
      (if (iterAlpha ν i (ν.1 i.succ)).1 l = 0 then 0 else (l : ℕ)) +
        (if l = i.succ then (i : ℕ) + 1 else 0) =
      (if ν.1 l = 0 then 0 else (l : ℕ)) + (if l = i.castSucc then (i : ℕ) else 0) := by
    intro l
    rw [iterAlpha_apply ν i le_rfl]
    by_cases h1 : l = i.castSucc
    · subst h1; simp [hν, castSucc_ne_succ i]; omega
    · by_cases h2 : l = i.succ
      · subst h2; simp [(castSucc_ne_succ i).symm, hb.ne']
      · simp [h1, h2]
  have := Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => key l)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    at this
  simp only [Finset.mem_univ, ite_true] at this
  unfold zeroMeasure
  omega

lemma exists_adjacent_of_not_sorted {ν : WeakComp n m} (h : ¬ Sorted ν) :
    ∃ i : Fin n, ν.1 i.castSucc = 0 ∧ 0 < ν.1 i.succ := by
  by_contra hc
  push Not at hc
  apply h
  intro l l' hll' hl
  obtain ⟨d, hd⟩ : ∃ d, (l' : ℕ) = l + d := ⟨l' - l, by omega⟩
  induction d generalizing l' with
  | zero => rwa [show l' = l from Fin.ext (by omega)]
  | succ d ih =>
    have hl'1 : (l : ℕ) + d < n := by have := l'.isLt; omega
    have := ih ⟨l + d, by omega⟩ (by simp [Fin.le_def]) (by simp)
    have h2 := hc ⟨l + d, hl'1⟩ this
    have e : (⟨l + d, hl'1⟩ : Fin n).succ = l' := Fin.ext (by simp; omega)
    rw [e] at h2
    omega

/-- Bubbling zeros to the end: every weight is connected by moves to a sorted one. -/
lemma exists_sorted (ν : WeakComp n m) : ∃ ν', Sorted ν' ∧ Relation.ReflTransGen Move ν ν' := by
  induction h : zeroMeasure ν using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    by_cases hs : Sorted ν
    · exact ⟨ν, hs, Relation.ReflTransGen.refl⟩
    · obtain ⟨i, hi, hb⟩ := exists_adjacent_of_not_sorted hs
      have hlt := zeroMeasure_move ν i hi hb
      obtain ⟨ν', hν', hr⟩ := ih _ (by omega) (iterAlpha ν i (ν.1 i.succ)) rfl
      exact ⟨ν', hν', Relation.ReflTransGen.head ⟨i, hi, rfl⟩ hr⟩

lemma L_eq_of_reflTransGen {ν μ : WeakComp n m} (h : Relation.ReflTransGen Move ν μ) :
    L μ = L ν := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact h.L_eq.trans ih

/-- In a sorted weight, a zero part at `l` forces `k_l = m`. -/
lemma Sorted.partialSumNat_eq {ν : WeakComp n m} (hν : Sorted ν) {l : Fin (n + 1)}
    (hl : ν.1 l = 0) : partialSumNat ν l = m := by
  have : ∀ d, (l : ℕ) + d ≤ n + 1 → partialSumNat ν (l + d) = partialSumNat ν l := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      rw [← add_assoc, partialSumNat_succ, ih (by omega), dite_eq_left (by omega)]
      rw [hν l ⟨l + d, by omega⟩ (by simp [Fin.le_def]) hl, add_zero]
  rw [← this (n + 1 - l) (by omega), partialSumNat_of_le ν (by omega)]

/-- Partial sums are strictly increasing before reaching `m`, for sorted weights. -/
lemma Sorted.pos_of_lt {ν : WeakComp n m} (hν : Sorted ν) {l : Fin (n + 1)}
    (hl : partialSumNat ν l < m) : 0 < ν.1 l := by
  by_contra h
  have := hν.partialSumNat_eq (Nat.eq_zero_of_not_pos h)
  omega

lemma partialSumNat_lt_of_lt {ν : WeakComp n m} {l p : ℕ}
    (h : partialSumNat ν l < partialSumNat ν p) : l < p := by
  by_contra h'
  have := partialSumNat_mono ν (not_lt.1 h')
  omega

/-- One half of the uniqueness of sorted weights with given `L`. -/
lemma Sorted.partialSumNat_succ_le {ν μ : WeakComp n m} (_hν : Sorted ν) (hμ : Sorted μ)
    (hL : L ν = L μ) {l : ℕ} (hl : l ≤ n) (h : partialSumNat ν l = partialSumNat μ l) :
    partialSumNat ν (l + 1) ≤ partialSumNat μ (l + 1) := by
  set z := partialSumNat μ (l + 1)
  by_cases hz : z = m
  · rw [hz]; exact WeakComp.partialSumNat_le ν _
  have hzm : z < m := lt_of_le_of_ne (WeakComp.partialSumNat_le μ _) hz
  have hxz : partialSumNat μ l < z := by
    have e : partialSumNat μ (l + 1) = partialSumNat μ l + μ.1 ⟨l, by omega⟩ :=
      partialSumNat_succ_of_lt μ ⟨l, by omega⟩
    have hlm : partialSumNat μ l < m := by
      have := partialSumNat_mono μ (Nat.le_succ l); omega
    have := hμ.pos_of_lt (l := ⟨l, by omega⟩) hlm
    omega
  -- `z` is a partial sum of `μ` in `(0, m)`, hence of `ν`
  have hj : z - 1 < m - 1 := by omega
  have hnot : (⟨z - 1, hj⟩ : Fin (m - 1)) ∉ L μ := by
    rw [mem_L_iff']; push Not
    exact ⟨l + 1, by omega, by simp only; omega⟩
  rw [← hL, mem_L_iff'] at hnot
  push Not at hnot
  obtain ⟨p, hp, hpz⟩ := hnot
  simp only at hpz
  have hpz' : partialSumNat ν p = z := by omega
  have hlp : l < p := partialSumNat_lt_of_lt (ν := ν) (by omega)
  rw [← hpz']
  exact partialSumNat_mono ν hlp

/-- **Uniqueness**: two sorted weights with the same `L` are equal. -/
lemma Sorted.eq_of_L_eq {ν μ : WeakComp n m} (hν : Sorted ν) (hμ : Sorted μ) (hL : L ν = L μ) :
    ν = μ := by
  have hps : ∀ l, l ≤ n + 1 → partialSumNat ν l = partialSumNat μ l := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      exact le_antisymm (hν.partialSumNat_succ_le hμ hL (by omega) (ih (by omega)))
        (hμ.partialSumNat_succ_le hν hL.symm (by omega) (ih (by omega)).symm)
  apply Subtype.ext; funext l
  have e1 := partialSumNat_succ_of_lt ν l
  have e2 := partialSumNat_succ_of_lt μ l
  have := hps l (by omega)
  have := hps (l + 1) (by omega)
  omega

lemma eqvGen_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.EqvGen r a b := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)

/-- **Connectivity** (paper, proof of the Claim in Lemma 6.8): two weights with the same `L` are
connected by moves `(0, b) ↔ (b, 0)`. -/
lemma eqvGen_move_of_L_eq {ν μ : WeakComp n m} (hL : L ν = L μ) : Relation.EqvGen Move ν μ := by
  obtain ⟨ν', hν', h1⟩ := exists_sorted ν
  obtain ⟨μ', hμ', h2⟩ := exists_sorted μ
  have : ν' = μ' := hν'.eq_of_L_eq hμ' (by
    rw [L_eq_of_reflTransGen h1, L_eq_of_reflTransGen h2, hL])
  subst this
  exact Relation.EqvGen.trans _ _ _ (eqvGen_of_reflTransGen h1)
    (Relation.EqvGen.symm _ _ (eqvGen_of_reflTransGen h2))

/-- Merging two blocks: if the parts `i, i + 1` of `ν` are positive and `s + 1 = k_{i+1}(ν)` is
the cut between them, then `L(ν + ν_{i+1} α_i) = L(ν) ∪ {s}`. -/
lemma L_iterAlpha_merge (ν : WeakComp n m) (i : Fin n) (h1 : 0 < ν.1 i.castSucc)
    (h2 : 0 < ν.1 i.succ) (s : Fin (m - 1)) (hs : (s : ℕ) + 1 = partialSumNat ν ((i : ℕ) + 1)) :
    L (iterAlpha ν i (ν.1 i.succ)) = insert s (L ν) := by
  have e1 := partialSumNat_succ_of_lt ν i.castSucc
  have e2 := partialSumNat_succ_succ ν i
  simp only [Fin.val_castSucc] at e1
  ext j
  rw [Set.mem_insert_iff, mem_L_iff', mem_L_iff']
  constructor
  · intro h
    by_cases hjs : j = s
    · exact Or.inl hjs
    · refine Or.inr fun l hl => ?_
      by_cases hli : l = (i : ℕ) + 1
      · subst hli; rw [← hs]; intro e; exact hjs (Fin.ext (by omega))
      · have := h l hl
        rw [partialSumNat_iterAlpha ν i le_rfl, ite_eq_right hli, add_zero] at this
        exact this
  · rintro (rfl | h) l hl
    · rw [partialSumNat_iterAlpha ν i le_rfl]
      split_ifs with hli
      · subst hli; omega
      · rw [add_zero]
        rcases lt_or_gt_of_ne hli with hlt | hgt
        · have := partialSumNat_mono ν (show l ≤ (i : ℕ) by omega)
          omega
        · have := partialSumNat_mono ν (show (i : ℕ) + 2 ≤ l by omega)
          omega
    · rw [partialSumNat_iterAlpha ν i le_rfl]
      split_ifs with hli
      · subst hli; have := h ((i : ℕ) + 2) (by omega); omega
      · rw [add_zero]; exact h l hl

/-- In a sorted weight, every cut `s ∉ L ν` lies between two adjacent positive parts. -/
lemma Sorted.exists_merge {ν : WeakComp n m} (hν : Sorted ν) {s : Fin (m - 1)} (hs : s ∉ L ν) :
    ∃ i : Fin n, 0 < ν.1 i.castSucc ∧ 0 < ν.1 i.succ ∧
      (s : ℕ) + 1 = partialSumNat ν ((i : ℕ) + 1) := by
  rw [mem_L_iff'] at hs
  push Not at hs
  obtain ⟨l, hl, hsl⟩ := hs
  have hsm : (s : ℕ) + 1 < m := by have := s.isLt; omega
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by
    rcases l with _ | l
    · simp at hsl
    · simp⟩
  have hl'n : l' < n := by
    by_contra h
    rw [partialSumNat_of_le ν (by omega)] at hsl
    omega
  refine ⟨⟨l', hl'n⟩, ?_, ?_, hsl⟩
  · apply hν.pos_of_lt
    have := partialSumNat_mono ν (Nat.le_add_right l' 1)
    show partialSumNat ν l' < m
    omega
  · apply hν.pos_of_lt
    show partialSumNat ν (l' + 1) < m
    omega

/-- `μ₀` is sorted. -/
lemma sorted_mu0 (hm : m ≤ n + 1) : Sorted (mu0 hm) := by
  intro l l' hll' hl
  rw [mu0_apply] at hl ⊢
  rw [Fin.le_def] at hll'
  split_ifs at hl ⊢ <;> omega

/-- **Every subset of `S` is `L(ν)` for a sorted weight `ν`** (uses `m ≤ n + 1`). -/
lemma exists_sorted_L_eq (hm : m ≤ n + 1) (J : Set (Fin (m - 1))) :
    ∃ ν : WeakComp n m, Sorted ν ∧ L ν = J := by
  classical
  suffices h : ∀ F : Finset (Fin (m - 1)), ∃ ν : WeakComp n m, Sorted ν ∧ L ν = ↑F by
    obtain ⟨ν, h1, h2⟩ := h J.toFinset
    exact ⟨ν, h1, by rw [h2, Set.coe_toFinset]⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨mu0 hm, sorted_mu0 hm, by rw [L_mu0]; simp⟩
  | insert s F hsF ih =>
    obtain ⟨ν, hν, hL⟩ := ih
    have hs : s ∉ L ν := by rw [hL]; exact_mod_cast hsF
    obtain ⟨i, h1, h2, hcut⟩ := hν.exists_merge hs
    have hL' := L_iterAlpha_merge ν i h1 h2 s hcut
    obtain ⟨ν', hν', hr⟩ := exists_sorted (iterAlpha ν i (ν.1 i.succ))
    refine ⟨ν', hν', ?_⟩
    rw [L_eq_of_reflTransGen hr, hL', hL, Finset.coe_insert]

end Comb


/-! ### Objects generated by `R₀` -/

section Gen

variable (k) in
/-- `inflate μ X` is, up to a shift, a graded direct summand of `W(R₀)` for some word `W`. -/
def IsWordSummand (hm : m ≤ n + 1) (μ : WeakComp n m) (X : Rinv k m (L μ) ⟶ RR k m) : Prop :=
  ∃ (W : List (Bool × Fin n)) (t : ℤ), IsGradedSummand
    ((GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ X).shift t)
    (wordObj k m W (R0 k hm))

lemma IsWordSummand.of_iso {hm : m ≤ n + 1} {μ : WeakComp n m} {X X' : Rinv k m (L μ) ⟶ RR k m}
    (h : IsWordSummand k hm μ X) (e : X ≅ X') (he : e.hom.IsHomogeneous 0) :
    IsWordSummand k hm μ X' := by
  obtain ⟨W, t, hs⟩ := h
  exact ⟨W, t, hs.iso_left
    (GrBimod.shiftIsoMap (inflateMapIso (A := fun ρ : WeakComp n m => Rinv k m (L ρ)) (i := μ) e) t)
    (GrBimod.shiftIsoMap_hom_isHomogeneous (inflateMap_isHomogeneous he) t)⟩

/-- Transitivity: if `inflate ν N` is generated and `inflate μ X` is (up to shift) a summand of
`W'(inflate ν N)`, then `inflate μ X` is generated. -/
lemma IsWordSummand.of_word {hm : m ≤ n + 1} {ν μ : WeakComp n m} {N : Rinv k m (L ν) ⟶ RR k m}
    {X : Rinv k m (L μ) ⟶ RR k m} (h : IsWordSummand k hm ν N) (W' : List (Bool × Fin n)) (t' : ℤ)
    (h' : IsGradedSummand ((GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ X).shift t')
      (wordObj k m W' (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) ν N))) :
    IsWordSummand k hm μ X := by
  obtain ⟨W, t, hs⟩ := h
  refine ⟨W' ++ W, t + t', ?_⟩
  have h1 := h'.shift t
  have h2 := h1.iso_right (GrBimod.tensorShiftRightIso (wordBimod k m W')
    (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) ν N) t).symm
    (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.tensorShiftRightIso_hom_isHomogeneous _ _ _))
  have h3 := h2.trans ((IsGradedSummand.refl (wordBimod k m W')).tensor hs)
  have h4 := h3.iso_right (wordObjAppendIso W' W (R0 k hm)).symm
    (GrBimod.Iso.symm_hom_isHomogeneous₀ (wordObjAppendIso_hom_isHomogeneous _ _ _))
  exact h4.iso_left (GrBimod.shiftAddIso _ t t') (GrBimod.shiftAddIso_hom_isHomogeneous _ _ _)

variable (k) in
/-- `X : R^J ⟶ R`, viewed in weight `μ` (with `L μ = J`), is generated. -/
def GenAt (hm : m ≤ n + 1) {J : Set (Fin (m - 1))} (Z : Rinv k m J ⟶ RR k m)
    (μ : WeakComp n m) : Prop :=
  IsWordSummand k hm μ (stepBimod k m (L μ) J ≫ Z)

variable (k) in
/-- `X : R^J ⟶ R` is generated in every weight `μ` with `L μ = J`. -/
def GenJ (hm : m ≤ n + 1) (J : Set (Fin (m - 1))) (Z : Rinv k m J ⟶ RR k m) : Prop :=
  ∀ μ : WeakComp n m, L μ = J → GenAt k hm Z μ

lemma stepBimodCompIso_hom_isHomogeneous' {J I K : Set (Fin (m - 1))} (hIJ : I ⊆ J)
    (h : I ∩ K = J ∩ K) (Z : Rinv k m K ⟶ RR k m) :
    ((GrBimod.associatorIso (stepBimod k m J I) (stepBimod k m I K) Z).symm ≪≫
      GrBimod.tensorIso (stepBimodCompIsoLeft hIJ h) (Iso.refl Z)).hom.IsHomogeneous 0 :=
  GrBimod.Iso.trans_hom_isHomogeneous₀
    (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.associatorIso_hom_isHomogeneous _ _ _))
    (GrBimod.tensorIso_hom_isHomogeneous (stepBimodCompIsoLeft_hom_isHomogeneous _ _)
      (Hom.isHomogeneous_id _))

lemma GenJ.of_iso {hm : m ≤ n + 1} {J : Set (Fin (m - 1))} {Z Z' : Rinv k m J ⟶ RR k m}
    (h : GenJ k hm J Z) (e : Z ≅ Z') (he : e.hom.IsHomogeneous 0) : GenJ k hm J Z' :=
  fun μ hμ => (h μ hμ).of_iso (GrBimod.tensorIso (Iso.refl _) e)
    (GrBimod.tensorIso_hom_isHomogeneous (Hom.isHomogeneous_id _) he)

variable [IsDomain k]

/-- One move `(0, b) ↔ (b, 0)` does not change generation (paper, Claim in Lemma 6.8, via
Lemma 6.7 with `a = 0`). -/
lemma genAt_move_iff (hm : m ≤ n + 1) {J : Set (Fin (m - 1))} (Z : Rinv k m J ⟶ RR k m)
    (ν : WeakComp n m) (i : Fin n) (hν : ν.1 i.castSucc = 0) :
    GenAt k hm Z ν ↔ GenAt k hm Z (iterAlpha ν i (ν.1 i.succ)) := by
  have hL := L_iterAlpha_of_zero ν i hν
  constructor
  · intro h
    obtain ⟨t', h'⟩ := isGradedSummand_E_pow (k := k) ν i (stepBimod k m (L ν) J ≫ Z)
    exact (h.of_word _ _ h').of_iso _
      (stepBimodCompIso_hom_isHomogeneous' (le_of_eq hL.symm) (by rw [hL]) Z)
  · intro h
    obtain ⟨t', h'⟩ := isGradedSummand_F_pow (k := k) (iterAlpha ν i (ν.1 i.succ)) i
      (iterAlpha_succ_self ν i) (ν.1 i.succ) (by rw [iterAlpha_castSucc_self]; omega)
      (stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) J ≫ Z)
    rw [iterSub_iterAlpha] at h'
    exact (h.of_word _ _ h').of_iso _
      (stepBimodCompIso_hom_isHomogeneous' (le_of_eq hL) (by rw [hL]) Z)

/-- **Claim in the proof of Lemma 6.8**: generation only depends on `L μ`. -/
lemma genAt_iff_of_L_eq (hm : m ≤ n + 1) {J : Set (Fin (m - 1))} (Z : Rinv k m J ⟶ RR k m)
    {ν μ : WeakComp n m} (hL : L ν = L μ) : GenAt k hm Z ν ↔ GenAt k hm Z μ := by
  have key : ∀ ν μ : WeakComp n m, Relation.EqvGen Move ν μ →
      (GenAt k hm Z ν ↔ GenAt k hm Z μ) := by
    intro ν μ h
    induction h with
    | rel x y hxy =>
      obtain ⟨i, hi, rfl⟩ := hxy
      exact genAt_move_iff hm Z x i hi
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key ν μ (eqvGen_move_of_L_eq hL)

lemma genJ_of_exists (hm : m ≤ n + 1) {J : Set (Fin (m - 1))} {Z : Rinv k m J ⟶ RR k m}
    (h : ∃ ν : WeakComp n m, L ν = J ∧ GenAt k hm Z ν) : GenJ k hm J Z := by
  obtain ⟨ν, hν, h⟩ := h
  intro μ hμ
  exact (genAt_iff_of_L_eq hm Z (hν.trans hμ.symm)).1 h

/-- The base case: `R` itself is generated (in weight `μ₀`, by the empty word). -/
lemma genJ_empty (hm : m ≤ n + 1) : GenJ k hm ∅ (𝟙 (RR k m)) := by
  refine genJ_of_exists hm ⟨mu0 hm, L_mu0 hm, [], 0, ?_⟩
  refine IsGradedSummand.of_iso (GrBimod.shiftZeroIso _ ≪≫
    inflateMapIso (A := fun ρ : WeakComp n m => Rinv k m (L ρ)) (i := mu0 hm)
      (GrBimod.rightUnitorIso (stepBimod k m (L (mu0 hm)) ∅)) ≪≫
    (GrBimod.leftUnitorIso (R0 k hm)).symm) ?_
  exact GrBimod.Iso.trans_hom_isHomogeneous₀ (GrBimod.shiftZeroIso_hom_isHomogeneous _)
    (GrBimod.Iso.trans_hom_isHomogeneous₀
      (inflateMap_isHomogeneous (GrBimod.rightUnitorIso_hom_isHomogeneous _))
      (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.leftUnitorIso_hom_isHomogeneous _)))

/-- The induction step of Lemma 6.8: merging (via `E_i^b`) or splitting (via `F_i^b`). -/
lemma genJ_step (hm : m ≤ n + 1) {J J' : Set (Fin (m - 1))} (hd : DifferByOne J J')
    (Z : Rinv k m J' ⟶ RR k m) (hZ : GenJ k hm J' Z) : GenJ k hm J (stepBimod k m J J' ≫ Z) := by
  obtain ⟨s, (⟨hsJ, rfl⟩ | ⟨hsJ', rfl⟩)⟩ := hd.cases
  · -- split: `J' = J ∪ {s}`, use `F_i^b`
    obtain ⟨ν, hνs, hν⟩ := exists_sorted_L_eq hm J
    obtain ⟨i, h1, h2, hcut⟩ := hνs.exists_merge (s := s) (by rw [hν]; exact hsJ)
    have hLμ := L_iterAlpha_merge ν i h1 h2 s hcut
    rw [hν] at hLμ
    have hμ := hZ _ hLμ
    obtain ⟨t', h'⟩ := isGradedSummand_F_pow (k := k) (iterAlpha ν i (ν.1 i.succ)) i
      (iterAlpha_succ_self ν i) (ν.1 i.succ) (by rw [iterAlpha_castSucc_self]; omega)
      (stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) (insert s J) ≫ Z)
    rw [iterSub_iterAlpha] at h'
    have h3 := hμ.of_word _ _ h'
    refine genJ_of_exists hm ⟨ν, hν, ?_⟩
    let e1 := (GrBimod.associatorIso (stepBimod k m (L ν) (L (iterAlpha ν i (ν.1 i.succ))))
      (stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) (insert s J)) Z).symm ≪≫
      GrBimod.tensorIso (stepBimodCompIsoRight (le_of_eq hLμ) (by rw [hLμ])) (Iso.refl Z)
    have he1 : e1.hom.IsHomogeneous 0 := GrBimod.Iso.trans_hom_isHomogeneous₀
      (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.associatorIso_hom_isHomogeneous _ _ _))
      (GrBimod.tensorIso_hom_isHomogeneous (stepBimodCompIsoRight_hom_isHomogeneous _ _)
        (Hom.isHomogeneous_id _))
    let e2 := (GrBimod.associatorIso (stepBimod k m (L ν) J) (stepBimod k m J (insert s J))
      Z).symm ≪≫ GrBimod.tensorIso (stepBimodCompIsoLeft (le_of_eq hν.symm) (by rw [hν])) (Iso.refl Z)
    have he2 : e2.hom.IsHomogeneous 0 := stepBimodCompIso_hom_isHomogeneous' _ _ Z
    exact (h3.of_iso e1 he1).of_iso e2.symm (GrBimod.Iso.symm_hom_isHomogeneous₀ he2)
  · -- merge: `J = J' ∪ {s}`, use `E_i^b`
    obtain ⟨ν, hνs, hν⟩ := exists_sorted_L_eq hm J'
    obtain ⟨i, h1, h2, hcut⟩ := hνs.exists_merge (s := s) (by rw [hν]; exact hsJ')
    have hLμ := L_iterAlpha_merge ν i h1 h2 s hcut
    rw [hν] at hLμ
    obtain ⟨t', h'⟩ := isGradedSummand_E_pow (k := k) ν i (stepBimod k m (L ν) J' ≫ Z)
    have h3 := (hZ ν hν).of_word _ _ h'
    refine genJ_of_exists hm ⟨_, hLμ, ?_⟩
    have hsub : J' ⊆ insert s J' := Set.subset_insert _ _
    let e1 := (GrBimod.associatorIso
      (stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) (L ν)) (stepBimod k m (L ν) J') Z).symm ≪≫
      GrBimod.tensorIso (stepBimodCompIsoLeft (by rw [hLμ, hν]; exact hsub)
        (by rw [hLμ, hν, Set.inter_self, Set.inter_eq_right.2 hsub])) (Iso.refl Z)
    have he1 : e1.hom.IsHomogeneous 0 := stepBimodCompIso_hom_isHomogeneous' _ _ Z
    let e2 := (GrBimod.associatorIso (stepBimod k m (L (iterAlpha ν i (ν.1 i.succ)))
      (insert s J')) (stepBimod k m (insert s J') J') Z).symm ≪≫
      GrBimod.tensorIso (stepBimodCompIsoLeft (le_of_eq hLμ.symm) (by rw [hLμ])) (Iso.refl Z)
    have he2 : e2.hom.IsHomogeneous 0 := stepBimodCompIso_hom_isHomogeneous' _ _ Z
    exact (h3.of_iso e1 he1).of_iso e2.symm (GrBimod.Iso.symm_hom_isHomogeneous₀ he2)

/-- Lemma 6.8 by induction on the singular expression, with an arbitrary generated tail `Y`. -/
lemma genJ_BS (hm : m ≤ n + 1) {J K : Set (Fin (m - 1))} (e : SingExpr m J K)
    (Y : Rinv k m K ⟶ RR k m) (hY : GenJ k hm K Y) : GenJ k hm J (BS k e ≫ Y) := by
  induction e with
  | nil J =>
    exact hY.of_iso (GrBimod.leftUnitorIso Y).symm
      (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.leftUnitorIso_hom_isHomogeneous _))
  | cons h e ih =>
    exact (genJ_step hm h _ (ih Y hY)).of_iso (GrBimod.associatorIso _ _ Y).symm
      (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.associatorIso_hom_isHomogeneous _ _ _))

end Gen


/-! ### Finite sums of retracts of words -/

section SumRetract

variable (k) in
/-- `M` is a finite sum of retracts of objects `W_j(R₀)`. -/
def SumRetract (hm : m ≤ n + 1) (M : AA k n m ⟶ RR k m) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (W : ι → List (Bool × Fin n))
    (inc : ∀ j, M ⟶ wordObj k m (W j) (R0 k hm)) (pr : ∀ j, wordObj k m (W j) (R0 k hm) ⟶ M),
    ∑ j, inc j ≫ pr j = 𝟙 M

lemma SumRetract.of_retract_word {hm : m ≤ n + 1} {M : AA k n m ⟶ RR k m}
    {W : List (Bool × Fin n)} (inc : M ⟶ wordObj k m W (R0 k hm))
    (pr : wordObj k m W (R0 k hm) ⟶ M) (h : inc ≫ pr = 𝟙 M) : SumRetract k hm M :=
  ⟨Unit, inferInstance, fun _ => W, fun _ => inc, fun _ => pr, by simpa using h⟩

lemma SumRetract.of_retract {hm : m ≤ n + 1} {M N : AA k n m ⟶ RR k m} (h : SumRetract k hm M)
    (i : N ⟶ M) (p : M ⟶ N) (hip : i ≫ p = 𝟙 N) : SumRetract k hm N := by
  obtain ⟨ι, _, W, inc, pr, hs⟩ := h
  refine ⟨ι, inferInstance, W, fun j => i ≫ inc j, fun j => pr j ≫ p, ?_⟩
  have : ∑ j, (i ≫ inc j) ≫ pr j ≫ p = i ≫ (∑ j, inc j ≫ pr j) ≫ p := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp [Category.assoc]
  rw [this, hs, Category.id_comp, hip]

lemma SumRetract.of_iso {hm : m ≤ n + 1} {M N : AA k n m ⟶ RR k m} (h : SumRetract k hm M)
    (e : N ≅ M) : SumRetract k hm N :=
  h.of_retract e.hom e.inv e.hom_inv_id

lemma SumRetract.directSum {hm : m ≤ n + 1} {S : Type} [Fintype S] [DecidableEq S]
    (Z : S → (AA k n m ⟶ RR k m)) (h : ∀ s, SumRetract k hm (Z s)) :
    SumRetract k hm (GrBimod.directSum Z) := by
  choose ι hι W inc pr hs using h
  let _ : ∀ s, Fintype (ι s) := hι
  refine ⟨Σ s, ι s, inferInstance, fun q => W q.1 q.2,
    fun q => GrBimod.directSumπ Z q.1 ≫ inc q.1 q.2,
    fun q => pr q.1 q.2 ≫ GrBimod.directSumι Z q.1, ?_⟩
  rw [Fintype.sum_sigma, ← GrBimod.directSum_total Z]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : ∑ j : ι s, (GrBimod.directSumπ Z s ≫ inc s j) ≫ pr s j ≫ GrBimod.directSumι Z s =
      GrBimod.directSumπ Z s ≫ (∑ j, inc s j ≫ pr s j) ≫ GrBimod.directSumι Z s := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp [Category.assoc]
  rw [this, hs s, Category.id_comp]

end SumRetract

/-! ### Lemma 6.8 -/

section Lemma68

variable [IsDomain k]

/-- **Lemma 6.8** (`gen_lem`).  Let `m ≤ n + 1`.  For every weight `μ` and every singular
expression `e = (L(μ) = J_0, J_1, …, J_d = ∅)`, there are a word `W` in the `E_i` and `F_i` and a
shift `t` such that `(inflate μ (BS e)){t}` is a graded direct summand of `W(R_{μ₀})`. -/
theorem BS_isGradedSummand_word (hm : m ≤ n + 1) (μ : WeakComp n m) (e : SingExpr m (L μ) ∅) :
    ∃ (W : List (Bool × Fin n)) (t : ℤ), IsGradedSummand
      ((GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ (BS k e)).shift t)
      (wordObj k m W (R0 k hm)) := by
  have h := genJ_BS (k := k) hm e (𝟙 _) (genJ_empty hm) μ rfl
  exact h.of_iso (GrBimod.tensorIso (stepBimodSelfIso (L μ)) (GrBimod.rightUnitorIso (BS k e)) ≪≫
      GrBimod.leftUnitorIso (BS k e))
    (GrBimod.Iso.trans_hom_isHomogeneous₀ (GrBimod.tensorIso_hom_isHomogeneous
      (stepBimodSelfIso_hom_isHomogeneous _) (GrBimod.rightUnitorIso_hom_isHomogeneous _))
      (GrBimod.leftUnitorIso_hom_isHomogeneous _))

/-- **Lemma 6.8**, all-degree form: `inflate μ (BS e)` is a retract of `W(R_{μ₀})` for some word
`W` (in the category of `(AA, R)`-bimodules with morphisms of all degrees). -/
theorem BS_retract_word (hm : m ≤ n + 1) (μ : WeakComp n m) (e : SingExpr m (L μ) ∅) :
    ∃ (W : List (Bool × Fin n))
      (inc : GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ (BS k e) ⟶
        wordObj k m W (R0 k hm))
      (pr : wordObj k m W (R0 k hm) ⟶
        GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ (BS k e)),
      inc ≫ pr = 𝟙 _ := by
  obtain ⟨W, t, h⟩ := BS_isGradedSummand_word (k := k) hm μ e
  exact ⟨W, exists_retract_of_isGradedSummand_shift h⟩

/-- **Corollary of Lemma 6.8** (what the abstract essential-surjectivity argument needs).  Let
`m ≤ n + 1`.  Every object `M` of `𝒱_{m,n}` is a finite sum of retracts of objects `W_j(R_{μ₀})`:
there are a finite type `ι`, words `W j`, and morphisms `inc j : M ⟶ W_j(R_{μ₀})`,
`pr j : W_j(R_{μ₀}) ⟶ M` with `∑ j, inc j ≫ pr j = 𝟙 M`. -/
theorem PV_sum_retract_word (hm : m ≤ n + 1) {M : AA k n m ⟶ RR k m} (hM : PV k n m M) :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → List (Bool × Fin n))
      (inc : ∀ j, M ⟶ wordObj k m (W j) (R0 k hm)) (pr : ∀ j, wordObj k m (W j) (R0 k hm) ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M := by
  -- weight decomposition
  refine SumRetract.of_iso (SumRetract.directSum
    (fun μ => GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ (GrBimod.piece M μ))
    fun μ => ?_) (GrBimod.pieceIso M)
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, -⟩ := hM μ
  refine SumRetract.of_iso ?_ (inflateMapIso (A := fun ρ : WeakComp n m => Rinv k m (L ρ))
    (i := μ) e)
  refine SumRetract.directSum
    (fun j => GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ ((N j).shift (t j)))
    fun j => ?_
  refine SumRetract.of_iso ?_ (inflateMapIso (A := fun ρ : WeakComp n m => Rinv k m (L ρ))
    (i := μ) (GrBimod.shiftIso (N j) (t j)))
  obtain ⟨i, p, -, -, hip⟩ := (hN j).restrict
    (GrAlg.pi.proj (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ) (GrAlg.Hom.id (RR k m))
  refine SumRetract.of_retract ?_ i p hip
  obtain ⟨e', he'⟩ := hX j
  rw [← he']
  obtain ⟨W, inc, pr, h⟩ := BS_retract_word (k := k) hm μ e'
  exact SumRetract.of_retract_word inc pr h

end Lemma68

end Vmn

end CatSW

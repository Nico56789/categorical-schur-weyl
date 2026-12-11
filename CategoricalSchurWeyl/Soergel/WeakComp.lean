/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Freeness

/-!
# Weak compositions and the sets `L(μ)`, `J_i^±(μ)` (paper, Section 5.1)

* `CatSW.WeakComp n m`: weak compositions of `m` with `n + 1` parts (the paper's `WC_{n+1}(m)`);
  the parts are indexed by `Fin (n + 1)`, i.e. our part `l` is the paper's `μ_{l+1}`.
* `CatSW.WeakComp.partialSum μ l` (`l : Fin (n + 2)`): the paper's `k_l(μ) = μ_1 + ⋯ + μ_l`.
* `CatSW.WeakComp.L μ`: the paper's `L(μ) = S \ {s_{k_1(μ)}, …, s_{k_n(μ)}}`.  With our indexing
  of simple reflections (`j : Fin (m - 1)` is the paper's `s_{j+1}`) this is
  `{j | ∀ l, j + 1 ≠ k_l(μ)}`.
* `CatSW.WeakComp.sameBlock_L_iff_interval`: the `L(μ)`-blocks are the intervals
  `[k_l(μ), k_{l+1}(μ))`.
* Moves (`i : Fin n` is the paper's `i + 1 ∈ I = {1, …, n}`): `μ.addAlpha i h` is `μ + α_i`
  (defined when `μ_{i+1} > 0`), `μ.subAlpha i h` is `μ - α_i` (when `μ_i > 0`), and
  `Jplus μ i h = L μ ∩ L (μ + α_i)`, `Jminus μ i h = L μ ∩ L (μ - α_i)`.
* `CatSW.WeakComp.Jminus_addAlpha`: `J_i^-(μ + α_i) = J_i^+(μ)`.
* `CatSW.WeakComp.Jplus_eq_diff_first`, `CatSW.WeakComp.Jplus_eq_diff_last`,
  `CatSW.WeakComp.isBlock_succ`, `CatSW.WeakComp.isBlock_addAlpha`: `J_i^+(μ)` singles out the
  first variable `x_{k_i+1}` of the `(i+1)`-st block of `μ` (our `X (k_i μ)`), which is also the
  last variable of the `i`-th block of `μ + α_i`.
* **Proposition 5.1** (`prop:distinguished-bases`) in ring-theoretic form:
  `CatSW.WeakComp.E_exists_sum_right`, `E_sum_eq_zero_right`, `E_exists_sum_left`,
  `E_sum_eq_zero_left`, `F_exists_sum_right`, `F_sum_eq_zero_right`, `F_exists_sum_left`,
  `F_sum_eq_zero_left`; and the isomorphisms `R^{L(μ)}[t]/(P_Y(t)) ≅ E_i(μ), F_i(μ)`
  (`CatSW.WeakComp.E_adjoinRootEquiv`, `CatSW.WeakComp.F_adjoinRootEquiv`).

Paper index dictionary: paper `x_j` = our `X (j-1)`; paper `k_i(μ)` = our `cut μ (i-1)`
`= partialSumNat μ i`; paper `ξ_i = x_{k_i+1}` = our `X (xi μ i)`; paper
`ξ'_i = x_{k_i}` = our `X (xi' μ i)`.
-/

@[expose] public section

namespace CatSW

open MvPolynomial

/-- Weak compositions of `m` with `n + 1` parts: the paper's `WC_{n+1}(m)`. -/
abbrev WeakComp (n m : ℕ) : Type := {μ : Fin (n + 1) → ℕ // ∑ i, μ i = m}

namespace WeakComp

variable {n m : ℕ}

/-! ### Partial sums -/

/-- `μ_1 + ⋯ + μ_l` (paper indexing), for any `l : ℕ` (constant `= m` for `l ≥ n + 1`). -/
def partialSumNat (μ : WeakComp n m) (l : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => (j : ℕ) < l), μ.1 j

/-- The paper's `k_l(μ) = μ_1 + ⋯ + μ_l`, `0 ≤ l ≤ n + 1`. -/
def partialSum (μ : WeakComp n m) (l : Fin (n + 2)) : ℕ := partialSumNat μ l

lemma partialSum_eq (μ : WeakComp n m) (l : Fin (n + 2)) :
    partialSum μ l = partialSumNat μ l := rfl

@[simp] lemma partialSumNat_zero (μ : WeakComp n m) : partialSumNat μ 0 = 0 := by
  simp [partialSumNat]

lemma partialSumNat_succ (μ : WeakComp n m) (l : ℕ) :
    partialSumNat μ (l + 1) =
      partialSumNat μ l + if h : l < n + 1 then μ.1 ⟨l, h⟩ else 0 := by
  unfold partialSumNat
  split_ifs with h
  · rw [show Finset.univ.filter (fun j : Fin (n + 1) => (j : ℕ) < l + 1) =
        insert ⟨l, h⟩ (Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < l) from ?_,
      Finset.sum_insert (by simp), add_comm]
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  · rw [add_zero]; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

lemma partialSumNat_of_le (μ : WeakComp n m) {l : ℕ} (hl : n + 1 ≤ l) :
    partialSumNat μ l = m := by
  refine Eq.trans ?_ μ.2
  unfold partialSumNat
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega

lemma partialSumNat_mono (μ : WeakComp n m) {l l' : ℕ} (h : l ≤ l') :
    partialSumNat μ l ≤ partialSumNat μ l' := by
  apply Finset.sum_le_sum_of_subset
  intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

lemma partialSumNat_le (μ : WeakComp n m) (l : ℕ) : partialSumNat μ l ≤ m := by
  calc partialSumNat μ l ≤ partialSumNat μ (max l (n + 1)) := partialSumNat_mono μ (le_max_left _ _)
    _ = m := partialSumNat_of_le μ (le_max_right _ _)

/-- `k_{l+1}(μ) = k_l(μ) + μ_{l+1}`. -/
lemma partialSumNat_succ_of_lt (μ : WeakComp n m) (l : Fin (n + 1)) :
    partialSumNat μ ((l : ℕ) + 1) = partialSumNat μ l + μ.1 l := by
  rw [partialSumNat_succ, dite_eq_left l.isLt]

@[simp] lemma partialSum_zero (μ : WeakComp n m) : partialSum μ 0 = 0 := by
  simp [partialSum]

@[simp] lemma partialSum_last (μ : WeakComp n m) : partialSum μ (Fin.last (n + 1)) = m :=
  partialSumNat_of_le μ (by simp)

lemma partialSum_succ (μ : WeakComp n m) (l : Fin (n + 1)) :
    partialSum μ l.succ = partialSum μ l.castSucc + μ.1 l :=
  partialSumNat_succ_of_lt μ l

lemma partialSum_mono (μ : WeakComp n m) : Monotone (partialSum μ) :=
  fun _ _ h => partialSumNat_mono μ h

/-! ### The sets `L(μ)` and their blocks -/

/-- The paper's `L(μ) = S \ {s_{k_1(μ)}, …, s_{k_n(μ)}}` (the indices `k_0 = 0` and
`k_{n+1} = m` remove nothing). -/
def L (μ : WeakComp n m) : Set (Fin (m - 1)) :=
  {j | ∀ l : Fin (n + 2), (j : ℕ) + 1 ≠ partialSum μ l}

lemma mem_L {μ : WeakComp n m} {j : Fin (m - 1)} :
    j ∈ L μ ↔ ∀ l : Fin (n + 2), (j : ℕ) + 1 ≠ partialSum μ l := Iff.rfl

/-- Two positions are in the same `L(μ)`-block iff they are separated by no `k_l(μ)`. -/
theorem sameBlock_L_iff (μ : WeakComp n m) (a c : Fin m) :
    SameBlock (L μ) a c ↔ ∀ l : Fin (n + 2), (partialSum μ l ≤ a ↔ partialSum μ l ≤ c) := by
  constructor
  · intro hac l
    by_contra hne
    have hlt : partialSum μ l - 1 < m - 1 := by have := a.isLt; have := c.isLt; omega
    exact hac ⟨_, hlt⟩ (by simp only; omega) (by simp only; omega) l (by simp only; omega)
  · intro h j h1 h2 l heq
    have := h l
    omega

/-- **The `L(μ)`-blocks are the intervals `[k_l(μ), k_{l+1}(μ))`** (our block `l : Fin (n+1)`
is the paper's `(l+1)`-st block). -/
theorem sameBlock_L_iff_interval (μ : WeakComp n m) (a c : Fin m) :
    SameBlock (L μ) a c ↔ ∃ l : Fin (n + 1),
      partialSum μ l.castSucc ≤ a ∧ (a : ℕ) < partialSum μ l.succ ∧
      partialSum μ l.castSucc ≤ c ∧ (c : ℕ) < partialSum μ l.succ := by
  rw [sameBlock_L_iff]
  constructor
  · intro h
    have hex : ∃ l, (a : ℕ) < partialSumNat μ l :=
      ⟨n + 1, by rw [partialSumNat_of_le μ le_rfl]; exact a.isLt⟩
    classical
    let l₀ := Nat.find hex
    have hl₀ : (a : ℕ) < partialSumNat μ l₀ := Nat.find_spec hex
    have hl₀0 : l₀ ≠ 0 := by
      intro h0; rw [h0, partialSumNat_zero] at hl₀; omega
    have hl₀le : l₀ ≤ n + 1 := Nat.find_min' hex
      (by rw [partialSumNat_of_le μ le_rfl]; exact a.isLt)
    have hprev : ¬ (a : ℕ) < partialSumNat μ (l₀ - 1) := Nat.find_min hex (by omega)
    let l : Fin (n + 1) := ⟨l₀ - 1, by omega⟩
    have e1 : partialSum μ l.castSucc = partialSumNat μ (l₀ - 1) := rfl
    have e2 : partialSum μ l.succ = partialSumNat μ l₀ := by
      simp only [partialSum, Fin.val_succ, l]; congr 1; omega
    have h1 := h l.castSucc
    have h2 := h l.succ
    refine ⟨l, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨l, h1, h2, h3, h4⟩ l'
    rcases le_or_gt (l' : ℕ) l with hl | hl
    · have := partialSumNat_mono μ hl
      simp only [partialSum, Fin.val_castSucc] at *
      omega
    · have := partialSumNat_mono μ (show (l : ℕ) + 1 ≤ l' by omega)
      simp only [partialSum, Fin.val_succ] at *
      omega

/-! ### Moves `μ ± α_i` -/

/-- Move one unit from part `b` to part `a`. -/
def moveUnit (f : Fin (n + 1) → ℕ) (a b : Fin (n + 1)) : Fin (n + 1) → ℕ :=
  fun l => if l = a then f l + 1 else if l = b then f l - 1 else f l

lemma sum_moveUnit (f : Fin (n + 1) → ℕ) {a b : Fin (n + 1)} (hab : a ≠ b) (hb : 0 < f b) :
    ∑ l, moveUnit f a b l = ∑ l, f l := by
  have hb' : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb',
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb']
  have hrest : ∑ l ∈ (Finset.univ.erase a).erase b, moveUnit f a b l =
      ∑ l ∈ (Finset.univ.erase a).erase b, f l := by
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [Finset.mem_erase] at hl
    simp [moveUnit, hl.1, hl.2.1]
  have ha : moveUnit f a b a = f a + 1 := by simp [moveUnit]
  have hb2 : moveUnit f a b b = f b - 1 := by simp [moveUnit, hab.symm]
  rw [hrest, ha, hb2]
  omega

/-- `μ + α_i`: increase part `i` and decrease part `i + 1` (paper's `μ_i` and `μ_{i+1}`, with
the paper's `i` being our `i + 1`). Defined when `μ_{i+1} > 0`. -/
def addAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) : WeakComp n m :=
  ⟨moveUnit μ.1 i.castSucc i.succ, by
    rw [sum_moveUnit _ (Fin.castSucc_lt_succ (i := i)).ne h, μ.2]⟩

/-- `μ - α_i`: decrease part `i` and increase part `i + 1`. Defined when `μ_i > 0`. -/
def subAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) : WeakComp n m :=
  ⟨moveUnit μ.1 i.succ i.castSucc, by
    rw [sum_moveUnit _ (Fin.castSucc_lt_succ (i := i)).ne' h, μ.2]⟩

lemma addAlpha_apply (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) (l : Fin (n + 1)) :
    (addAlpha μ i h).1 l =
      if (l : ℕ) = i then μ.1 l + 1 else if (l : ℕ) = i + 1 then μ.1 l - 1 else μ.1 l := by
  simp [addAlpha, moveUnit, Fin.ext_iff]

lemma subAlpha_apply (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) (l : Fin (n + 1)) :
    (subAlpha μ i h).1 l =
      if (l : ℕ) = i + 1 then μ.1 l + 1 else if (l : ℕ) = i then μ.1 l - 1 else μ.1 l := by
  simp [subAlpha, moveUnit, Fin.ext_iff]

@[simp] lemma addAlpha_castSucc (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    (addAlpha μ i h).1 i.castSucc = μ.1 i.castSucc + 1 := by
  rw [addAlpha_apply]; simp

@[simp] lemma addAlpha_succ (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    (addAlpha μ i h).1 i.succ = μ.1 i.succ - 1 := by
  rw [addAlpha_apply]; simp

@[simp] lemma subAlpha_castSucc (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    (subAlpha μ i h).1 i.castSucc = μ.1 i.castSucc - 1 := by
  rw [subAlpha_apply]; simp

@[simp] lemma subAlpha_succ (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    (subAlpha μ i h).1 i.succ = μ.1 i.succ + 1 := by
  rw [subAlpha_apply]; simp

lemma subAlpha_addAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ)
    (h' : 0 < (addAlpha μ i h).1 i.castSucc) : subAlpha (addAlpha μ i h) i h' = μ := by
  apply Subtype.ext; funext l
  have hs : μ.1 l = μ.1 i.succ ∨ (l : ℕ) ≠ i + 1 := by
    by_cases hl : (l : ℕ) = i + 1
    · exact Or.inl (congrArg μ.1 (Fin.ext (by simp [hl])))
    · exact Or.inr hl
  rw [subAlpha_apply, addAlpha_apply]
  split_ifs <;> omega

lemma addAlpha_subAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc)
    (h' : 0 < (subAlpha μ i h).1 i.succ) : addAlpha (subAlpha μ i h) i h' = μ := by
  apply Subtype.ext; funext l
  have hs : μ.1 l = μ.1 i.castSucc ∨ (l : ℕ) ≠ i := by
    by_cases hl : (l : ℕ) = i
    · exact Or.inl (congrArg μ.1 (Fin.ext (by simp [hl])))
    · exact Or.inr hl
  rw [addAlpha_apply, subAlpha_apply]
  split_ifs <;> omega

/-- `k_l(μ + α_i) = k_l(μ) + [l = i + 1]` (paper: only `k_i` increases). -/
lemma partialSumNat_addAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) (l : ℕ) :
    partialSumNat (addAlpha μ i h) l = partialSumNat μ l + if l = (i : ℕ) + 1 then 1 else 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [partialSumNat_succ, partialSumNat_succ, ih]
    by_cases hl : l < n + 1
    · rw [dite_eq_left hl, dite_eq_left hl, addAlpha_apply]
      have hpos : (l : ℕ) = i + 1 → 0 < μ.1 ⟨l, hl⟩ := fun e =>
        (congrArg μ.1 (Fin.ext (by simp [e]) : (⟨l, hl⟩ : Fin (n + 1)) = i.succ)) ▸ h
      simp only
      split_ifs <;> omega
    · rw [dite_eq_right hl, dite_eq_right hl]
      split_ifs <;> omega

lemma partialSumNat_subAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) (l : ℕ) :
    partialSumNat (subAlpha μ i h) l + (if l = (i : ℕ) + 1 then 1 else 0) =
      partialSumNat μ l := by
  have h' : 0 < (subAlpha μ i h).1 i.succ := by simp
  have := partialSumNat_addAlpha (subAlpha μ i h) i h' l
  rw [addAlpha_subAlpha] at this
  exact this.symm

/-! ### `J_i^±(μ)` -/

/-- The paper's `J_i^+(μ) = L(μ) ∩ L(μ + α_i)`. -/
def Jplus (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) : Set (Fin (m - 1)) :=
  L μ ∩ L (addAlpha μ i h)

/-- The paper's `J_i^-(μ) = L(μ) ∩ L(μ - α_i)`. -/
def Jminus (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) : Set (Fin (m - 1)) :=
  L μ ∩ L (subAlpha μ i h)

/-- `J_i^-(μ + α_i) = J_i^+(μ)`. -/
theorem Jminus_addAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ)
    (h' : 0 < (addAlpha μ i h).1 i.castSucc) : Jminus (addAlpha μ i h) i h' = Jplus μ i h := by
  rw [Jminus, Jplus, subAlpha_addAlpha, Set.inter_comm]

/-- `J_i^+(μ - α_i) = J_i^-(μ)`. -/
theorem Jplus_subAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc)
    (h' : 0 < (subAlpha μ i h).1 i.succ) : Jplus (subAlpha μ i h) i h' = Jminus μ i h := by
  rw [Jminus, Jplus, addAlpha_subAlpha, Set.inter_comm]

/-- The paper's `k_i(μ) = μ_1 + ⋯ + μ_i` for `i ∈ I = {1, …, n}` (our `i : Fin n` is the
paper's `i + 1`, so this is `partialSumNat μ (i + 1)`). -/
def cut (μ : WeakComp n m) (i : Fin n) : ℕ := partialSumNat μ ((i : ℕ) + 1)

lemma cut_eq (μ : WeakComp n m) (i : Fin n) :
    cut μ i = partialSumNat μ i + μ.1 i.castSucc :=
  partialSumNat_succ_of_lt μ i.castSucc

lemma cut_add_le (μ : WeakComp n m) (i : Fin n) : cut μ i + μ.1 i.succ ≤ m := by
  have := partialSumNat_succ_of_lt μ i.succ
  have := partialSumNat_le μ ((i.succ : ℕ) + 1)
  simp only [Fin.val_succ] at *
  unfold cut; omega

lemma partialSumNat_le_cut (μ : WeakComp n m) (i : Fin n) {l : ℕ} (hl : l ≤ (i : ℕ) + 1) :
    partialSumNat μ l ≤ cut μ i := partialSumNat_mono μ hl

lemma cut_add_le_partialSumNat (μ : WeakComp n m) (i : Fin n) {l : ℕ} (hl : (i : ℕ) + 2 ≤ l) :
    cut μ i + μ.1 i.succ ≤ partialSumNat μ l := by
  have := partialSumNat_succ_of_lt μ i.succ
  have := partialSumNat_mono μ hl
  simp only [Fin.val_succ, add_assoc, Nat.reduceAdd] at *
  unfold cut; omega

/-- The distinguished variable `ξ_i = x_{k_i+1}` of `E_i(μ)` (position `k_i(μ)` in our
`0`-based indexing): the first variable of the `(i+1)`-st block of `μ`. -/
def xi (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) : Fin m :=
  ⟨cut μ i, by have := cut_add_le μ i; omega⟩

/-- The distinguished variable `ξ'_i = x_{k_i}` of `F_i(μ)` (position `k_i(μ) - 1`): the last
variable of the `i`-th block of `μ`. -/
def xi' (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) : Fin m :=
  ⟨cut μ i - 1, by have := cut_add_le μ i; have := cut_eq μ i; omega⟩

/-- The last position of the `(i+1)`-st block of `μ` (assumed nonempty). -/
def blockEnd (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) : Fin m :=
  ⟨cut μ i + μ.1 i.succ - 1, by have := cut_add_le μ i; omega⟩

/-- The first position of the `i`-th block of `μ + α_i`, i.e. `k_{i-1}(μ)`. -/
def blockStart (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) : Fin m :=
  ⟨partialSumNat μ i, by have := cut_add_le μ i; have := cut_eq μ i; omega⟩

/-- A characterization of membership in `L μ` through the natural-number partial sums. -/
lemma mem_L_iff_nat {μ : WeakComp n m} {j : Fin (m - 1)} :
    j ∈ L μ ↔ ∀ l, l ≤ n + 1 → (j : ℕ) + 1 ≠ partialSumNat μ l := by
  constructor
  · intro hj l hl; exact hj ⟨l, by omega⟩
  · intro hj l; exact hj l (by omega)

/-- `J_i^+(μ) = L(μ) \ {s}` where `s` swaps the first two positions `k_i, k_i + 1` of the
`(i+1)`-st block of `μ`. -/
theorem Jplus_eq_diff_first (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    Jplus μ i h = L μ \ {j | (j : ℕ) = cut μ i} := by
  ext j
  simp only [Jplus, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, mem_L_iff_nat,
    partialSumNat_addAlpha]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hj => ?_⟩
    have := h2 ((i : ℕ) + 1) (by omega)
    simp only [ite_true] at this
    unfold cut at hj; omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun l hl => ?_⟩
    have := h1 l hl
    split_ifs with he
    · subst he; unfold cut at h2; omega
    · omega

/-- `J_i^+(μ) = L(μ + α_i) \ {s}` where `s` swaps the last two positions `k_i - 1, k_i` of the
`i`-th block of `μ + α_i`. -/
theorem Jplus_eq_diff_last (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    Jplus μ i h = L (addAlpha μ i h) \ {j | (j : ℕ) + 1 = cut μ i} := by
  ext j
  simp only [Jplus, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, mem_L_iff_nat,
    partialSumNat_addAlpha]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun hj => ?_⟩
    exact h1 ((i : ℕ) + 1) (by omega) hj
  · rintro ⟨h2, h3⟩
    refine ⟨fun l hl => ?_, h2⟩
    have := h2 l hl
    split_ifs at this with he
    · subst he; exact h3
    · simpa using this

/-- The `(i+1)`-st block of `μ` is the interval `[k_i, k_{i+1} - 1]`. -/
theorem isBlock_succ (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    IsBlock (L μ) (xi μ i h) (blockEnd μ i h) where
  le := by rw [Fin.le_iff_val_le_val]; simp only [xi, blockEnd]; omega
  inner := by
    intro j h1 h2
    simp only [xi, blockEnd] at h1 h2
    rw [mem_L_iff_nat]
    intro l hl heq
    rcases le_or_gt l ((i : ℕ) + 1) with hl' | hl'
    · have := partialSumNat_le_cut μ i hl'; omega
    · have := cut_add_le_partialSumNat μ i (show (i : ℕ) + 2 ≤ l by omega); omega
  left := by
    intro j hj hjL
    simp only [xi] at hj
    exact (mem_L_iff_nat.1 hjL) ((i : ℕ) + 1) (by omega) hj
  right := by
    intro j hj hjL
    simp only [blockEnd] at hj
    have := partialSumNat_succ_of_lt μ i.succ
    simp only [Fin.val_succ, add_assoc, Nat.reduceAdd] at this
    exact (mem_L_iff_nat.1 hjL) ((i : ℕ) + 2) (by omega) (by unfold cut at hj; omega)

/-- The `i`-th block of `μ + α_i` is the interval `[k_{i-1}(μ), k_i(μ)]`. -/
theorem isBlock_addAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    IsBlock (L (addAlpha μ i h)) (blockStart μ i h) (xi μ i h) where
  le := by
    rw [Fin.le_iff_val_le_val]; simp only [xi, blockStart]
    exact partialSumNat_mono μ (by omega)
  inner := by
    intro j h1 h2
    simp only [xi, blockStart] at h1 h2
    rw [mem_L_iff_nat]
    intro l hl heq
    rw [partialSumNat_addAlpha] at heq
    rcases lt_trichotomy l ((i : ℕ) + 1) with hl' | hl' | hl'
    · have := partialSumNat_mono μ (show l ≤ (i : ℕ) by omega)
      rw [ite_eq_right (by omega)] at heq; omega
    · rw [ite_eq_left hl'] at heq; subst hl'; unfold cut at h2; omega
    · have := cut_add_le_partialSumNat μ i (show (i : ℕ) + 2 ≤ l by omega)
      rw [ite_eq_right (by omega)] at heq; omega
  left := by
    intro j hj hjL
    simp only [blockStart] at hj
    have := (mem_L_iff_nat.1 hjL) i (by omega)
    rw [partialSumNat_addAlpha, ite_eq_right (by omega)] at this
    exact this hj
  right := by
    intro j hj hjL
    simp only [xi] at hj
    have := (mem_L_iff_nat.1 hjL) ((i : ℕ) + 1) (by omega)
    rw [partialSumNat_addAlpha, ite_eq_left rfl] at this
    exact this (by unfold cut at hj; omega)

/-! ### Proposition 5.1 -/

lemma singlesOut_right (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    SinglesOut (L μ) (Jplus μ i h) (xi μ i h) := by
  rw [Jplus_eq_diff_first]
  exact (isBlock_succ μ i h).singlesOut_first

lemma card_right (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    (blockOf (L μ) (xi μ i h)).card = μ.1 i.succ := by
  have hb := isBlock_succ μ i h
  rw [hb.card_blockOf le_rfl hb.le]
  simp only [xi, blockEnd]; omega

lemma singlesOut_left (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    SinglesOut (L (addAlpha μ i h)) (Jplus μ i h) (xi μ i h) := by
  rw [Jplus_eq_diff_last]
  exact (isBlock_addAlpha μ i h).singlesOut_last

lemma card_left (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    (blockOf (L (addAlpha μ i h)) (xi μ i h)).card = μ.1 i.castSucc + 1 := by
  have hb := isBlock_addAlpha μ i h
  rw [hb.card_blockOf hb.le le_rfl]
  simp only [xi, blockStart]
  have := cut_eq μ i
  omega

lemma xi_subAlpha (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc)
    (h' : 0 < (subAlpha μ i h).1 i.succ) : xi (subAlpha μ i h) i h' = xi' μ i h := by
  apply Fin.ext
  simp only [xi, xi', cut]
  have := partialSumNat_subAlpha μ i h ((i : ℕ) + 1)
  rw [ite_eq_left rfl] at this
  omega

lemma singlesOut_F_right (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    SinglesOut (L μ) (Jminus μ i h) (xi' μ i h) := by
  have h' : 0 < (subAlpha μ i h).1 i.succ := by simp
  have := singlesOut_left (subAlpha μ i h) i h'
  rwa [addAlpha_subAlpha, Jplus_subAlpha, xi_subAlpha] at this

lemma card_F_right (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    (blockOf (L μ) (xi' μ i h)).card = μ.1 i.castSucc := by
  have h' : 0 < (subAlpha μ i h).1 i.succ := by simp
  have := card_left (subAlpha μ i h) i h'
  rw [addAlpha_subAlpha, xi_subAlpha, subAlpha_castSucc] at this
  omega

lemma singlesOut_F_left (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    SinglesOut (L (subAlpha μ i h)) (Jminus μ i h) (xi' μ i h) := by
  have h' : 0 < (subAlpha μ i h).1 i.succ := by simp
  have := singlesOut_right (subAlpha μ i h) i h'
  rwa [Jplus_subAlpha, xi_subAlpha] at this

lemma card_F_left (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    (blockOf (L (subAlpha μ i h)) (xi' μ i h)).card = μ.1 i.succ + 1 := by
  have h' : 0 < (subAlpha μ i h).1 i.succ := by simp
  have := card_right (subAlpha μ i h) i h'
  rwa [xi_subAlpha, subAlpha_succ] at this

variable {k : Type*} [CommRing k] [IsDomain k]

/-- **Prop. 5.1**, `E_i(μ)` as a right `R^{L(μ)}`-module: spanned by `1, ξ_i, …, ξ_i^{μ_{i+1}-1}`. -/
theorem E_exists_sum_right (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    ∀ f ∈ invariants k m (Jplus μ i h), ∃ a : Fin (μ.1 i.succ) → MvPolynomial (Fin m) k,
      (∀ r, a r ∈ invariants k m (L μ)) ∧ f = ∑ r, a r * X (xi μ i h) ^ (r : ℕ) :=
  (singlesOut_right μ i h).exists_sum (card_right μ i h)

/-- **Prop. 5.1**, `E_i(μ)` as a right `R^{L(μ)}`-module: `1, ξ_i, …, ξ_i^{μ_{i+1}-1}` are
independent. -/
theorem E_sum_eq_zero_right (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    ∀ a : Fin (μ.1 i.succ) → MvPolynomial (Fin m) k, (∀ r, a r ∈ invariants k m (L μ)) →
      ∑ r, a r * X (xi μ i h) ^ (r : ℕ) = 0 → ∀ r, a r = 0 :=
  (singlesOut_right μ i h).sum_eq_zero (card_right μ i h)

/-- **Prop. 5.1**, `E_i(μ)` as a left `R^{L(μ+α_i)}`-module: spanned by `1, ξ_i, …, ξ_i^{μ_i}`. -/
theorem E_exists_sum_left (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    ∀ f ∈ invariants k m (Jplus μ i h), ∃ a : Fin (μ.1 i.castSucc + 1) → MvPolynomial (Fin m) k,
      (∀ r, a r ∈ invariants k m (L (addAlpha μ i h))) ∧
        f = ∑ r, a r * X (xi μ i h) ^ (r : ℕ) :=
  (singlesOut_left μ i h).exists_sum (card_left μ i h)

/-- **Prop. 5.1**, `E_i(μ)` as a left `R^{L(μ+α_i)}`-module: independence. -/
theorem E_sum_eq_zero_left (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    ∀ a : Fin (μ.1 i.castSucc + 1) → MvPolynomial (Fin m) k,
      (∀ r, a r ∈ invariants k m (L (addAlpha μ i h))) →
      ∑ r, a r * X (xi μ i h) ^ (r : ℕ) = 0 → ∀ r, a r = 0 :=
  (singlesOut_left μ i h).sum_eq_zero (card_left μ i h)

/-- **Prop. 5.1**, `F_i(μ)` as a right `R^{L(μ)}`-module: spanned by
`1, ξ'_i, …, (ξ'_i)^{μ_i-1}`. -/
theorem F_exists_sum_right (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    ∀ f ∈ invariants k m (Jminus μ i h), ∃ a : Fin (μ.1 i.castSucc) → MvPolynomial (Fin m) k,
      (∀ r, a r ∈ invariants k m (L μ)) ∧ f = ∑ r, a r * X (xi' μ i h) ^ (r : ℕ) :=
  (singlesOut_F_right μ i h).exists_sum (card_F_right μ i h)

/-- **Prop. 5.1**, `F_i(μ)` as a right `R^{L(μ)}`-module: independence. -/
theorem F_sum_eq_zero_right (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    ∀ a : Fin (μ.1 i.castSucc) → MvPolynomial (Fin m) k, (∀ r, a r ∈ invariants k m (L μ)) →
      ∑ r, a r * X (xi' μ i h) ^ (r : ℕ) = 0 → ∀ r, a r = 0 :=
  (singlesOut_F_right μ i h).sum_eq_zero (card_F_right μ i h)

/-- **Prop. 5.1**, `F_i(μ)` as a left `R^{L(μ-α_i)}`-module: spanned by
`1, ξ'_i, …, (ξ'_i)^{μ_{i+1}}`. -/
theorem F_exists_sum_left (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    ∀ f ∈ invariants k m (Jminus μ i h), ∃ a : Fin (μ.1 i.succ + 1) → MvPolynomial (Fin m) k,
      (∀ r, a r ∈ invariants k m (L (subAlpha μ i h))) ∧
        f = ∑ r, a r * X (xi' μ i h) ^ (r : ℕ) :=
  (singlesOut_F_left μ i h).exists_sum (card_F_left μ i h)

/-- **Prop. 5.1**, `F_i(μ)` as a left `R^{L(μ-α_i)}`-module: independence. -/
theorem F_sum_eq_zero_left (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    ∀ a : Fin (μ.1 i.succ + 1) → MvPolynomial (Fin m) k,
      (∀ r, a r ∈ invariants k m (L (subAlpha μ i h))) →
      ∑ r, a r * X (xi' μ i h) ^ (r : ℕ) = 0 → ∀ r, a r = 0 :=
  (singlesOut_F_left μ i h).sum_eq_zero (card_F_left μ i h)

/-- The isomorphism `R^{L(μ)}[t]/(P_Y(t)) ≅ E_i(μ) = R^{J_i^+(μ)}`, `t ↦ ξ_i`, with `Y` the
`(i+1)`-st block of `μ` (paragraph after the proof of Prop. 5.1). -/
noncomputable def E_adjoinRootEquiv (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) :
    AdjoinRoot (blockCharPoly (k := k) (L μ) (xi μ i h)) ≃+* invariants k m (Jplus μ i h) :=
  (singlesOut_right μ i h).adjoinRootEquiv

/-- The isomorphism `R^{L(μ)}[t]/(P_Y(t)) ≅ F_i(μ) = R^{J_i^-(μ)}`, `t ↦ ξ'_i`, with `Y` the
`i`-th block of `μ`. -/
noncomputable def F_adjoinRootEquiv (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.castSucc) :
    AdjoinRoot (blockCharPoly (k := k) (L μ) (xi' μ i h)) ≃+* invariants k m (Jminus μ i h) :=
  (singlesOut_F_right μ i h).adjoinRootEquiv

end WeakComp

end CatSW

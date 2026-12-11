/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.SchurWeyl.ParabolicF

/-!
# The Poincaré polynomials `∑_{w ∈ W_J} v^{-2ℓ(w)}`

* `poincare v J = ∑_{w ∈ W_J} v^{-2ℓ(w)}` (the factor appearing in the proof of Lemma 7.4 of the
  paper), `piJ_eq_poincare`: `π(J) = v^{ℓ(w_J)} ∑_{w ∈ W_J} v^{-2ℓ(w)}`;
* `qIntInv v k = ∑_{r < k} v^{-2r} = 1 + v^{-2} + ⋯ + v^{-2(k-1)}`;
* recursions: `poincare_L_eq_E` (`∑_{W_{L(μ)}} = ∑_{W_{J_i^+(μ)}} · (1 + ⋯ + v^{-2(b-1)})`),
  `poincare_L_eq_F`, `piJ_L_eq_E` (`π(L(μ)) = π(J_i^+(μ)) [b]`), `piJ_L_eq_F`;
* the generic recursion `poincare_eq_of_isBlock` (removing the last reflection of a block of size
  `c` divides by `1 + ⋯ + v^{-2(c-1)}`), and **the product formula**
  `poincare_eq_prod`: `∑_{w ∈ W_J} v^{-2ℓ(w)} = ∏_{a} (1 + v^{-2} + ⋯ + v^{-2(r_J(a)-1)})`, where
  `r_J(a)` is the rank of the position `a` inside its `J`-block (so that each block of size `c`
  contributes the quantum factorial `∏_{k=1}^{c} (1 + ⋯ + v^{-2(k-1)})`); for `J = L(μ)` the
  blocks have sizes `μ_1, …, μ_{n+1}` (`poincare_L_eq_prod`).
-/

@[expose] public section

noncomputable section

namespace CatSW.SW

open Finset Function

variable {A : Type*} [CommRing A] (v : Aˣ) {n m : ℕ}

local notation "Perm" => Equiv.Perm (Fin m)

/-- `∑_{w ∈ W_J} v^{-2ℓ(w)}`. -/
def poincare (J : Set (Fin (m - 1))) : A := ∑ w ∈ parabolic J, vpow v (-2 * (len w : ℤ))

/-- `1 + v^{-2} + ⋯ + v^{-2(k-1)}`. -/
def qIntInv (k : ℕ) : A := ∑ r ∈ range k, vpow v (-2 * (r : ℤ))

lemma piJ_eq_poincare (J : Set (Fin (m - 1))) :
    piJ v J = vpow v (len (longest J)) * poincare v J := by
  rw [piJ, poincare, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← vpow_add]; ring_nf

lemma qInt_eq_qIntInv (k : ℕ) : qInt v k = vpow v ((k : ℤ) - 1) * qIntInv v k := by
  rw [qInt, qIntInv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← vpow_add]; ring_nf

/-- Splitting `W_J = ⊔_d W_I d` in the Poincaré sums. -/
lemma poincare_eq_sum_minReps {I J : Set (Fin (m - 1))} (hIJ : I ⊆ J) :
    poincare v J = poincare v I *
      ∑ d ∈ (minReps I).filter (· ∈ parabolic J), vpow v (-2 * (len d : ℤ)) := by
  classical
  rw [poincare, sum_parabolic_eq_sum_minReps hIJ, poincare, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_filter] at hd
  rw [len_mul_minReps hx hd.1, ← vpow_add]; congr 1; push_cast; ring

/-! ## The `E_i` and `F_i` recursions -/

section EF

variable (μ : WeakComp n m) (i : Fin n)

theorem poincare_L_eq_E (hb : 0 < μ.1 i.succ) :
    poincare v (WeakComp.L μ) =
      poincare v (WeakComp.Jplus μ i hb) * qIntInv v (μ.1 i.succ) := by
  have hk := cut_add_lt μ i
  rw [poincare_eq_sum_minReps v (Jplus_subset_L μ i hb), sum_minReps_Jplus μ i hb, qIntInv,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [len_cycPerm (by have := r.2; omega)]

theorem poincare_L_eq_F (ha : 0 < μ.1 i.castSucc) :
    poincare v (WeakComp.L μ) =
      poincare v (WeakComp.Jminus μ i ha) * qIntInv v (μ.1 i.castSucc) := by
  rw [poincare_eq_sum_minReps v (Jminus_subset_L μ i ha), sum_minReps_Jminus μ i ha, qIntInv,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [len_cycF μ i r.2]

/-- **`π(L(μ)) = π(J_i^+(μ)) [μ_{i+1}]`.** -/
theorem piJ_L_eq_E (hb : 0 < μ.1 i.succ) :
    piJ v (WeakComp.L μ) = piJ v (WeakComp.Jplus μ i hb) * qInt v (μ.1 i.succ) := by
  rw [piJ_eq_poincare, piJ_eq_poincare, poincare_L_eq_E v μ i hb, qInt_eq_qIntInv]
  have := len_longest_L_sub_Jplus μ i hb
  rw [show (len (longest (WeakComp.L μ)) : ℤ) =
    len (longest (WeakComp.Jplus μ i hb)) + ((μ.1 i.succ : ℤ) - 1) by omega, vpow_add]
  ring

/-- **`π(L(μ)) = π(J_i^-(μ)) [μ_i]`.** -/
theorem piJ_L_eq_F (ha : 0 < μ.1 i.castSucc) :
    piJ v (WeakComp.L μ) = piJ v (WeakComp.Jminus μ i ha) * qInt v (μ.1 i.castSucc) := by
  rw [piJ_eq_poincare, piJ_eq_poincare, poincare_L_eq_F v μ i ha, qInt_eq_qIntInv]
  have := len_longest_L_sub_Jminus μ i ha
  rw [show (len (longest (WeakComp.L μ)) : ℤ) =
    len (longest (WeakComp.Jminus μ i ha)) + ((μ.1 i.castSucc : ℤ) - 1) by omega, vpow_add]
  ring

end EF

/-! ## Generic recursion: removing the last reflection of a block -/

section Generic

variable {J : Set (Fin (m - 1))} {p q : Fin m}

/-- The cycle moving the last position `q` of a block to `q - r`. -/
def cycG (q : Fin m) (r : ℕ) : Perm := (cycPerm ((q : ℕ) - r) r)⁻¹

lemma cycG_val {r : ℕ} (hr : r ≤ (q : ℕ)) (x : Fin m) :
    (cycG q r x : ℕ) =
      if (q : ℕ) - r < (x : ℕ) ∧ (x : ℕ) ≤ q then (x : ℕ) - 1
      else if (x : ℕ) = (q : ℕ) - r then (q : ℕ) else (x : ℕ) := by
  have := q.isLt
  rw [cycG, cycPerm_inv_val (by omega)]
  split_ifs <;> omega

lemma len_cycG {r : ℕ} (hr : r ≤ (q : ℕ)) : len (cycG q r) = r := by
  have := q.isLt
  rw [cycG, len_inv, len_cycPerm (by omega)]

lemma isBlock_sameBlock_iff (hB : IsBlock J p q) {x c : Fin m} (hx : (p : ℕ) ≤ x)
    (hx' : (x : ℕ) ≤ q) : SameBlock J x c ↔ (p : ℕ) ≤ c ∧ (c : ℕ) ≤ q := by
  rw [hB.sameBlock_iff (by rw [Fin.le_iff_val_le_val]; exact hx)
    (by rw [Fin.le_iff_val_le_val]; exact hx')]
  simp only [Fin.le_iff_val_le_val]

lemma cycG_mem_parabolic (hB : IsBlock J p q) {r : ℕ} (hr : r ≤ (q : ℕ) - p) :
    cycG q r ∈ parabolic J := by
  have hpq := hB.le; rw [Fin.le_iff_val_le_val] at hpq
  refine mem_parabolic.2 fun x => ?_
  by_cases hx : (q : ℕ) - r ≤ (x : ℕ) ∧ (x : ℕ) ≤ q
  · rw [isBlock_sameBlock_iff hB (by omega) (by omega), cycG_val (by omega)]
    split_ifs <;> omega
  · have : cycG q r x = x := Fin.ext (by rw [cycG_val (by omega)]; split_ifs <;> omega)
    rw [this]; exact SameBlock.refl x

lemma cycG_mem_minReps (hB : IsBlock J p q) {r : ℕ} (hr : r ≤ (q : ℕ) - p) :
    cycG q r ∈ minReps (J \ {j | (j : ℕ) + 1 = q}) := by
  have hpq := hB.le; rw [Fin.le_iff_val_le_val] at hpq
  have := q.isLt
  refine mem_minReps.2 fun j hj => ?_
  have hjq : (j : ℕ) + 1 ≠ q := hj.2
  rw [cycG, inv_inv, Fin.lt_def]
  obtain ⟨k, hk⟩ : ∃ k, (q : ℕ) - r = k := ⟨_, rfl⟩
  rw [hk]
  have h1 := cycPerm_val (m := m) (k := k) (r := r) (by omega) (swapLo m j)
  have h2 := cycPerm_val (m := m) (k := k) (r := r) (by omega) (swapHi m j)
  have hlo : (swapLo m j : ℕ) = j := swapLo_val m j
  have hhi : (swapHi m j : ℕ) = j + 1 := swapHi_val m j
  rw [h1, h2]
  split_ifs <;> omega

lemma cycG_injective {r r' : ℕ} (hr : r ≤ (q : ℕ)) (hr' : r' ≤ (q : ℕ))
    (h : cycG q r = cycG q r') : r = r' := by
  have := congrArg (fun d : Perm => (d ⟨(q : ℕ) - r, by omega⟩ : ℕ)) h
  rw [cycG_val hr, cycG_val hr'] at this
  have hx : ((⟨(q : ℕ) - r, by omega⟩ : Fin m) : ℕ) = (q : ℕ) - r := rfl
  split_ifs at this <;> omega

theorem exists_cycG_eq (hB : IsBlock J p q) {d : Perm}
    (hd : d ∈ minReps (J \ {j | (j : ℕ) + 1 = q})) (hdJ : d ∈ parabolic J) :
    ∃ r ≤ (q : ℕ) - p, cycG q r = d := by
  have hpq := hB.le; rw [Fin.le_iff_val_le_val] at hpq
  set x0 := d⁻¹ q
  have hx0 : SameBlock J q x0 := mem_parabolic.1 (inv_mem_parabolic hdJ) q
  rw [isBlock_sameBlock_iff hB (by omega) le_rfl] at hx0
  set r := (q : ℕ) - (x0 : ℕ)
  have hr : r ≤ (q : ℕ) - p := by omega
  set c := cycG q r
  have hcx0 : c x0 = q := by
    apply Fin.ext; rw [cycG_val (by omega)]; split_ifs <;> omega
  set y := c * d⁻¹
  have hyJ : y ∈ parabolic J :=
    mul_mem_parabolic (cycG_mem_parabolic hB hr) (inv_mem_parabolic hdJ)
  have hyq : y q = q := by simp only [y, Equiv.Perm.mul_apply]; exact hcx0
  have hyI : y ∈ parabolic (J \ {j | (j : ℕ) + 1 = q}) := by
    refine mem_parabolic.2 fun x => (hB.singlesOut_last x (y x)).2
      ⟨mem_parabolic.1 hyJ x, ?_, ?_⟩
    · rintro rfl; exact hyq
    · intro h; exact y.injective (h.trans hyq.symm)
  have e : y * d = 1 * c := by simp [y]
  exact ⟨r, hr, ((parabolic_mul_minReps_inj hyI one_mem_parabolic hd
    (cycG_mem_minReps hB hr) e).2).symm⟩

/-- **Removing the last reflection of a block `[p, q]`**:
`∑_{W_J} v^{-2ℓ} = ∑_{W_{J'}} v^{-2ℓ} · (1 + ⋯ + v^{-2(q - p)})`. -/
theorem poincare_eq_of_isBlock (hB : IsBlock J p q) :
    poincare v J =
      poincare v (J \ {j | (j : ℕ) + 1 = q}) * qIntInv v ((q : ℕ) - p + 1) := by
  classical
  have hpq := hB.le; rw [Fin.le_iff_val_le_val] at hpq
  rw [poincare_eq_sum_minReps v Set.sdiff_subset, qIntInv]
  congr 1
  symm
  refine Finset.sum_bij (fun r hr => cycG q r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_filter]
    exact ⟨cycG_mem_minReps hB (by omega), cycG_mem_parabolic hB (by omega)⟩
  · intro r hr r' hr' h
    rw [Finset.mem_range] at hr hr'
    exact cycG_injective (by omega) (by omega) h
  · intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨r, hr, rfl⟩ := exists_cycG_eq hB hd.1 hd.2
    exact ⟨r, Finset.mem_range.2 (by omega), rfl⟩
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [len_cycG (by omega)]

end Generic

/-! ## The product formula -/

section Product

open Classical in
/-- The rank `r_J(a)` of the position `a` in its `J`-block (`1` for the first position). -/
def blockRank (J : Set (Fin (m - 1))) (a : Fin m) : ℕ := #{c | SameBlock J a c ∧ c ≤ a}

open Classical in
/-- Every position lies in a block `[p, q]`. -/
lemma exists_isBlock (J : Set (Fin (m - 1))) (a : Fin m) :
    ∃ p q : Fin m, IsBlock J p q ∧ p ≤ a ∧ a ≤ q := by
  have hne : (blockOf J a).Nonempty := ⟨a, self_mem_blockOf J a⟩
  set p := (blockOf J a).min' hne
  set q := (blockOf J a).max' hne
  have hp : SameBlock J a p := mem_blockOf.1 ((blockOf J a).min'_mem hne)
  have hq : SameBlock J a q := mem_blockOf.1 ((blockOf J a).max'_mem hne)
  have hpa : p ≤ a := (blockOf J a).min'_le a (self_mem_blockOf J a)
  have haq : a ≤ q := (blockOf J a).le_max' a (self_mem_blockOf J a)
  have hpq : SameBlock J p q := hp.symm.trans hq
  refine ⟨p, q, ⟨hpa.trans haq, ?_, ?_, ?_⟩, hpa, haq⟩
  · intro j h1 h2
    have := hpa.trans haq; rw [Fin.le_iff_val_le_val] at this
    exact hpq j (by omega) (by omega)
  · intro j hj hjJ
    have hs : SameBlock J a (swapLo m j) := hp.trans
      (by rw [show p = swapHi m j from Fin.ext (by simp; omega)]
          exact (sameBlock_swapLo_swapHi_of_mem hjJ).symm)
    have := (blockOf J a).min'_le _ (mem_blockOf.2 hs)
    rw [Fin.le_iff_val_le_val] at this; simp at this; omega
  · intro j hj hjJ
    have hs : SameBlock J a (swapHi m j) := hq.trans
      (by rw [show q = swapLo m j from Fin.ext (by simp; omega)]
          exact sameBlock_swapLo_swapHi_of_mem hjJ)
    have := (blockOf J a).le_max' _ (mem_blockOf.2 hs)
    rw [Fin.le_iff_val_le_val] at this; simp at this; omega

lemma blockRank_of_isBlock {J : Set (Fin (m - 1))} {p q : Fin m} (hB : IsBlock J p q) :
    blockRank J q = (q : ℕ) - p + 1 := by
  classical
  have hpq := hB.le; rw [Fin.le_iff_val_le_val] at hpq
  rw [blockRank]
  have e : (univ.filter fun c : Fin m => SameBlock J q c ∧ c ≤ q) =
      univ.filter fun c : Fin m => (p : ℕ) ≤ c ∧ (c : ℕ) < p + ((q : ℕ) - p + 1) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isBlock_sameBlock_iff hB hpq le_rfl, Fin.le_iff_val_le_val]
    omega
  rw [e, card_fin_interval _ _ (by have := q.isLt; omega)]

lemma blockRank_diff_self {J : Set (Fin (m - 1))} {p q : Fin m} (hB : IsBlock J p q) :
    blockRank (J \ {j | (j : ℕ) + 1 = q}) q = 1 := by
  classical
  rw [blockRank, Finset.card_eq_one]
  refine ⟨q, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [hB.singlesOut_last q c]
  constructor
  · rintro ⟨⟨_, h⟩, _⟩; exact (h.1 rfl)
  · rintro rfl; exact ⟨⟨SameBlock.refl _, Iff.rfl⟩, le_rfl⟩

lemma blockRank_diff_of_ne {J : Set (Fin (m - 1))} {p q : Fin m} (hB : IsBlock J p q)
    {a : Fin m} (ha : a ≠ q) : blockRank (J \ {j | (j : ℕ) + 1 = q}) a = blockRank J a := by
  classical
  rw [blockRank, blockRank]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hB.singlesOut_last a c]
  constructor
  · rintro ⟨⟨h, _⟩, hc⟩; exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    refine ⟨⟨h, fun h' => absurd h' ha, fun h' => ?_⟩, hc⟩
    exfalso
    rw [h'] at h hc
    have hnc := hB.not_cross_right h
    rw [Fin.le_iff_val_le_val] at hc
    have : (a : ℕ) ≠ q := fun e => ha (Fin.ext e)
    by_cases hap : (p : ℕ) ≤ a
    · omega
    · have := hB.not_cross_left h
      have hpq := hB.le; rw [Fin.le_iff_val_le_val] at hpq
      omega

lemma parabolic_empty : parabolic (∅ : Set (Fin (m - 1))) = {1} := by
  ext w
  simp only [mem_parabolic, SameBlock.empty_iff, Finset.mem_singleton]
  constructor
  · intro h; ext a; exact congrArg Fin.val (h a).symm
  · rintro rfl a; rfl

lemma blockRank_empty (a : Fin m) : blockRank (∅ : Set (Fin (m - 1))) a = 1 := by
  classical
  rw [blockRank, Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SameBlock.empty_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨rfl, _⟩; rfl
  · rintro rfl; exact ⟨rfl, le_rfl⟩

lemma qIntInv_one : qIntInv v 1 = 1 := by simp [qIntInv]

open Classical in
/-- **The product formula**: `∑_{w ∈ W_J} v^{-2ℓ(w)} = ∏_a (1 + v^{-2} + ⋯ + v^{-2(r_J(a) - 1)})`
(each `J`-block of size `c` contributes `∏_{k=1}^{c} (1 + ⋯ + v^{-2(k-1)})`). -/
theorem poincare_eq_prod (J : Set (Fin (m - 1))) :
    poincare v J = ∏ a : Fin m, qIntInv v (blockRank J a) := by
  induction hN : J.ncard using Nat.strong_induction_on generalizing J with
  | _ N ih =>
  by_cases hJ : J = ∅
  · subst hJ
    simp [poincare, parabolic_empty, blockRank_empty, qIntInv_one]
  · obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.2 hJ
    obtain ⟨p, q, hB, hp, hq⟩ := exists_isBlock J (swapLo m j)
    have hhi : swapHi m j ≤ q := by
      have := (isBlock_sameBlock_iff hB (x := swapLo m j) (c := swapHi m j)
        (by rw [Fin.le_iff_val_le_val] at hp; exact hp)
        (by rw [Fin.le_iff_val_le_val] at hq; exact hq)).1
        (sameBlock_swapLo_swapHi_of_mem hj)
      rw [Fin.le_iff_val_le_val]; exact this.2
    rw [Fin.le_iff_val_le_val] at hp hhi
    simp only [swapLo_val, swapHi_val] at hp hhi
    -- the reflection `s_{q-1}` lies in `J`
    have hq1 : (q : ℕ) - 1 < m - 1 := by have := q.isLt; omega
    have hmem : (⟨(q : ℕ) - 1, hq1⟩ : Fin (m - 1)) ∈ J := hB.inner _ (by simp; omega) (by simp; omega)
    set J' := J \ {j | (j : ℕ) + 1 = q}
    have hlt : J'.ncard < N := by
      rw [← hN]
      refine Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => ?_⟩ (Set.toFinite J)
      have := h hmem
      exact this.2 (by simp; omega)
    rw [poincare_eq_of_isBlock v hB, ih _ hlt J' rfl,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ q),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ q), blockRank_diff_self hB, qIntInv_one,
      mul_one, blockRank_of_isBlock hB]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [blockRank_diff_of_ne hB (Finset.ne_of_mem_erase ha)]

/-- The quantum factorial in `v^{-2}`: `∏_{k=1}^{c} (1 + v^{-2} + ⋯ + v^{-2(k-1)})`. -/
def qFactInv (c : ℕ) : A := ∏ k ∈ range c, qIntInv v (k + 1)

open Classical in
/-- In `L(μ)`, the rank of `a` in its block is `a - k_l(μ) + 1`, `l` the block of `a`. -/
lemma blockRank_L (μ : WeakComp n m) (a : Fin m) :
    blockRank (WeakComp.L μ) a =
      (a : ℕ) - WeakComp.partialSum μ (tOf (m := m) μ.1 a).castSucc + 1 := by
  have ha := (tOf_eq_iff' μ a (tOf μ.1 a)).1 rfl
  rw [blockRank]
  have e : (univ.filter fun c : Fin m => SameBlock (WeakComp.L μ) a c ∧ c ≤ a) =
      univ.filter fun c : Fin m => WeakComp.partialSum μ (tOf (m := m) μ.1 a).castSucc ≤ c ∧
        (c : ℕ) < WeakComp.partialSum μ (tOf (m := m) μ.1 a).castSucc +
          ((a : ℕ) - WeakComp.partialSum μ (tOf (m := m) μ.1 a).castSucc + 1) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sameBlock_L_iff_tOf,
      Fin.le_iff_val_le_val]
    rw [eq_comm, tOf_eq_iff']
    omega
  rw [e, card_fin_interval _ _ (by have := a.isLt; omega)]

/-- **`∑_{w ∈ W_{L(μ)}} v^{-2ℓ(w)} = ∏_l [μ_l]^!`** (quantum factorials in `v^{-2}`). -/
theorem poincare_L_eq_prod (μ : WeakComp n m) :
    poincare v (WeakComp.L μ) = ∏ l : Fin (n + 1), qFactInv v (μ.1 l) := by
  classical
  rw [poincare_eq_prod, ← Finset.prod_fiberwise univ (fun a => tOf (m := m) μ.1 a)]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [qFactInv]
  have hle : WeakComp.partialSum μ l.castSucc + μ.1 l ≤ m := by
    have := WeakComp.partialSum_succ μ l
    have := WeakComp.partialSum_mono μ (Fin.le_last l.succ)
    simp only [WeakComp.partialSum_last] at this
    omega
  refine Finset.prod_bij (fun a _ => (a : ℕ) - WeakComp.partialSum μ l.castSucc) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, tOf_eq_iff', WeakComp.partialSum_succ] at ha
    rw [Finset.mem_range]; omega
  · intro a ha a' ha' h
    rw [Finset.mem_filter, tOf_eq_iff', WeakComp.partialSum_succ] at ha ha'
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨⟨WeakComp.partialSum μ l.castSucc + k, by omega⟩, ?_, ?_⟩
    · rw [Finset.mem_filter, tOf_eq_iff', WeakComp.partialSum_succ]
      exact ⟨Finset.mem_univ _, by simp, by simp; omega⟩
    · simp
  · intro a ha
    rw [Finset.mem_filter] at ha
    rw [blockRank_L, ha.2]

end Product

end CatSW.SW

end

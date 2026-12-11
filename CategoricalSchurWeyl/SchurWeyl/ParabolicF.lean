/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.SchurWeyl.ParabolicE

/-!
# Compatibility of `θ_μ` with `F_i` (paper, end of the proof of Theorem 7.5 `thm:decatV`, eq. (7.3) `eq:chF`)

Let `μ ∈ WC_{n+1}(m)`, `i : Fin n` (the paper's `i + 1`), `a = μ_i > 0` (our `μ.1 i.castSucc`),
`ν = μ - α_i`, `J = L(μ)`, `K = L(ν)`, `I = J ∩ K = J_i^-(μ)`, `k = cut μ i` (so that the `i`-th
block of `μ` is `[k - a, k)`, its last position being `k - 1`).

* `cycF r = (cycPerm (k - 1 - r) r)⁻¹ = s_{k-2} s_{k-3} ⋯ s_{k-1-r}`: it moves the last entry
  `k - 1` of the block to position `k - 1 - r` using `r` simple transpositions (the paper's
  `d'_p`, `p = a - r`);
* `sum_minReps_Jminus`, `len_longest_L_sub_Jminus` (**`ℓ(w_J) - ℓ(w_I) = a - 1`**),
  `HJ_eq_F`: **`H̲_J = v^{1-a} H̲_I ∑_{p=1}^{a} T_{d'_p}`**;
* `rho_Tw_cycF_u_tOf`: **`u_{t_ν} T_{d'_p} = v^{a-p} u'^{(p)}`**, `u'^{(p)}` being `u_{t_μ}` with
  the `p`-th occurrence of `u_i` changed into `u_{i+1}`;
* `fOp_u_tOf`: **`f_i u_{t_μ} = ∑_{p=1}^{a} v^{1-p} u'^{(p)}`**;
* `theta_res_incl_eq_fOp`: **`θ_ν(res(x)) = f_i(θ_μ(x))`** for `x ∈ H̲_J H`;
* `fOp_eq_zero_of_mem_weightSpace`: if `a = 0`, `f_i` kills `V_μ`.
-/

@[expose] public section

noncomputable section

namespace CatSW.SW

open Finset Function

variable {A : Type*} [CommRing A] (v : Aˣ) {n m : ℕ}

local notation "Perm" => Equiv.Perm (Fin m)

/-- `(cycPerm k r)⁻¹` sends `x ↦ x - 1` on `(k, k + r]` and `k ↦ k + r`. -/
theorem cycPerm_inv_val {k r : ℕ} (hk : k + r < m) (y : Fin m) :
    ((cycPerm k r)⁻¹ y : ℕ) =
      if k < (y : ℕ) ∧ (y : ℕ) ≤ k + r then (y : ℕ) - 1
      else if (y : ℕ) = k then k + r else (y : ℕ) := by
  have h := cycPerm_val (m := m) hk ((cycPerm k r)⁻¹ y)
  rw [show cycPerm k r ((cycPerm k r)⁻¹ y) = y by simp] at h
  split_ifs at h ⊢ <;> omega

section FSetting

variable (μ : WeakComp n m) (i : Fin n) (ha : 0 < μ.1 i.castSucc)

/-- The `F`-cycle `d'_{a-r}`. -/
def cycF (r : ℕ) : Perm := (cycPerm (WeakComp.cut μ i - 1 - r) r)⁻¹

lemma cut_eq' : WeakComp.cut μ i = WeakComp.partialSumNat μ i + μ.1 i.castSucc :=
  WeakComp.cut_eq μ i

lemma cut_le_m : WeakComp.cut μ i ≤ m := by
  have := WeakComp.cut_add_le μ i; omega

include ha in
/-- The `i`-th block of `μ` is `[k - a, k)`. -/
lemma sameBlock_L_iff_of_mem_blockF {x c : Fin m} (hx : WeakComp.partialSumNat μ i ≤ x)
    (hx' : (x : ℕ) < WeakComp.cut μ i) :
    SameBlock (WeakComp.L μ) x c ↔
      WeakComp.partialSumNat μ i ≤ c ∧ (c : ℕ) < WeakComp.cut μ i := by
  have h' : 0 < (WeakComp.subAlpha μ i ha).1 i.succ := by simp
  have hB := WeakComp.isBlock_addAlpha (WeakComp.subAlpha μ i ha) i h'
  rw [WeakComp.addAlpha_subAlpha] at hB
  have e0 := WeakComp.partialSumNat_subAlpha μ i ha i
  have e1 := WeakComp.partialSumNat_subAlpha μ i ha ((i : ℕ) + 1)
  simp only [show (i : ℕ) ≠ i + 1 by omega, ↓reduceIte, add_zero] at e0 e1
  have hs : (WeakComp.blockStart (WeakComp.subAlpha μ i ha) i h' : ℕ) =
      WeakComp.partialSumNat μ i := by simp only [WeakComp.blockStart]; omega
  have he : (WeakComp.xi (WeakComp.subAlpha μ i ha) i h' : ℕ) + 1 = WeakComp.cut μ i := by
    simp only [WeakComp.xi, WeakComp.cut]; omega
  rw [hB.sameBlock_iff (by rw [Fin.le_iff_val_le_val]; omega)
    (by rw [Fin.le_iff_val_le_val]; omega)]
  simp only [Fin.le_iff_val_le_val]
  omega

lemma Jminus_subset_L : WeakComp.Jminus μ i ha ⊆ WeakComp.L μ := fun _ hj => hj.1

lemma Jminus_subset_L_subAlpha :
    WeakComp.Jminus μ i ha ⊆ WeakComp.L (WeakComp.subAlpha μ i ha) := fun _ hj => hj.2

lemma xi'_val : (WeakComp.xi' μ i ha : ℕ) = WeakComp.cut μ i - 1 := rfl

lemma cycF_val {r : ℕ} (hr : r < μ.1 i.castSucc) (x : Fin m) :
    (cycF μ i r x : ℕ) =
      if WeakComp.cut μ i - 1 - r < (x : ℕ) ∧ (x : ℕ) ≤ WeakComp.cut μ i - 1 then (x : ℕ) - 1
      else if (x : ℕ) = WeakComp.cut μ i - 1 - r then WeakComp.cut μ i - 1 else (x : ℕ) := by
  have := cut_eq' μ i; have := cut_le_m μ i
  rw [cycF, cycPerm_inv_val (by omega)]
  split_ifs <;> omega

lemma len_cycF {r : ℕ} (hr : r < μ.1 i.castSucc) : len (cycF μ i r) = r := by
  have := cut_eq' μ i; have := cut_le_m μ i
  rw [cycF, len_inv, len_cycPerm (by omega)]

include ha in
lemma cycF_mem_parabolic {r : ℕ} (hr : r < μ.1 i.castSucc) :
    cycF μ i r ∈ parabolic (WeakComp.L μ) := by
  have := cut_eq' μ i; have := cut_le_m μ i
  refine mem_parabolic.2 fun x => ?_
  by_cases hx : WeakComp.cut μ i - 1 - r ≤ (x : ℕ) ∧ (x : ℕ) ≤ WeakComp.cut μ i - 1
  · rw [sameBlock_L_iff_of_mem_blockF μ i ha (by omega) (by omega), cycF_val μ i hr]
    split_ifs <;> omega
  · have : cycF μ i r x = x := Fin.ext (by rw [cycF_val μ i hr]; split_ifs <;> omega)
    rw [this]; exact SameBlock.refl x

lemma cycF_mem_minReps {r : ℕ} (hr : r < μ.1 i.castSucc) :
    cycF μ i r ∈ minReps (WeakComp.Jminus μ i ha) := by
  have := cut_eq' μ i; have := cut_le_m μ i
  refine mem_minReps.2 fun j hj => ?_
  have hne := (WeakComp.singlesOut_F_right μ i ha).swapHi_ne hj
  have hjq : (j : ℕ) + 1 ≠ WeakComp.cut μ i - 1 := by
    intro e; apply hne; apply Fin.ext; rw [swapHi_val, xi'_val]; omega
  rw [cycF, inv_inv, Fin.lt_def]
  obtain ⟨k, hk⟩ : ∃ k, WeakComp.cut μ i - 1 - r = k := ⟨_, rfl⟩
  rw [hk]
  have h1 := cycPerm_val (m := m) (k := k) (r := r) (by omega) (swapLo m j)
  have h2 := cycPerm_val (m := m) (k := k) (r := r) (by omega) (swapHi m j)
  have hlo : (swapLo m j : ℕ) = j := swapLo_val m j
  have hhi : (swapHi m j : ℕ) = j + 1 := swapHi_val m j
  rw [h1, h2]
  split_ifs <;> omega

lemma cycF_injective {r r' : ℕ} (hr : r < μ.1 i.castSucc) (hr' : r' < μ.1 i.castSucc)
    (h : cycF μ i r = cycF μ i r') : r = r' := by
  have := cut_eq' μ i; have := cut_le_m μ i
  have := congrArg (fun d : Perm => (d ⟨WeakComp.cut μ i - 1 - r, by omega⟩ : ℕ)) h
  rw [cycF_val μ i hr, cycF_val μ i hr'] at this
  have hx : ((⟨WeakComp.cut μ i - 1 - r, by omega⟩ : Fin m) : ℕ) = WeakComp.cut μ i - 1 - r :=
    rfl
  split_ifs at this <;> omega

theorem exists_cycF_eq {d : Perm} (hd : d ∈ minReps (WeakComp.Jminus μ i ha))
    (hdJ : d ∈ parabolic (WeakComp.L μ)) :
    ∃ r < μ.1 i.castSucc, cycF μ i r = d := by
  have := cut_eq' μ i; have := cut_le_m μ i
  have hqv := xi'_val μ i ha
  set q : Fin m := WeakComp.xi' μ i ha
  set x0 := d⁻¹ q
  have hx0 : SameBlock (WeakComp.L μ) q x0 := mem_parabolic.1 (inv_mem_parabolic hdJ) q
  rw [sameBlock_L_iff_of_mem_blockF μ i ha (by omega) (by omega)] at hx0
  set r := WeakComp.cut μ i - 1 - (x0 : ℕ)
  have hr : r < μ.1 i.castSucc := by omega
  set c := cycF μ i r
  have hcx0 : c x0 = q := by
    apply Fin.ext; rw [cycF_val μ i hr]; split_ifs <;> omega
  set y := c * d⁻¹
  have hyJ : y ∈ parabolic (WeakComp.L μ) :=
    mul_mem_parabolic (cycF_mem_parabolic μ i ha hr) (inv_mem_parabolic hdJ)
  have hyq : y q = q := by simp only [y, Equiv.Perm.mul_apply]; exact hcx0
  have hyI : y ∈ parabolic (WeakComp.Jminus μ i ha) := by
    refine mem_parabolic.2 fun x => (WeakComp.singlesOut_F_right μ i ha x (y x)).2
      ⟨mem_parabolic.1 hyJ x, ?_, ?_⟩
    · rintro rfl; exact hyq
    · intro h; exact y.injective (h.trans hyq.symm)
  have e : y * d = 1 * c := by simp [y]
  exact ⟨r, hr, ((parabolic_mul_minReps_inj hyI one_mem_parabolic hd
    (cycF_mem_minReps μ i ha hr) e).2).symm⟩

theorem sum_minReps_Jminus {M : Type*} [AddCommMonoid M] (F : Perm → M) :
    ∑ d ∈ (minReps (WeakComp.Jminus μ i ha)).filter (· ∈ parabolic (WeakComp.L μ)), F d =
      ∑ r : Fin (μ.1 i.castSucc), F (cycF μ i r) := by
  symm
  refine Finset.sum_bij (fun (r : Fin (μ.1 i.castSucc)) _ => cycF μ i r) ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro r _
    rw [Finset.mem_filter]
    exact ⟨cycF_mem_minReps μ i ha r.2, cycF_mem_parabolic μ i ha r.2⟩
  · intro r _ r' _ h
    exact Fin.ext (cycF_injective μ i r.2 r'.2 h)
  · intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨r, hr, rfl⟩ := exists_cycF_eq μ i ha hd.1 hd.2
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩

open Classical in
/-- **`ℓ(w_J) - ℓ(w_I) = a - 1`** (`I = J_i^-(μ)`). -/
theorem len_longest_L_sub_Jminus :
    (len (longest (WeakComp.L μ)) : ℤ) - len (longest (WeakComp.Jminus μ i ha)) =
      μ.1 i.castSucc - 1 := by
  have := cut_eq' μ i; have := cut_le_m μ i
  have hqv := xi'_val μ i ha
  set q : Fin m := WeakComp.xi' μ i ha
  rw [len_longest, len_longest]
  have hI : ∀ a c : Fin m, SameBlock (WeakComp.Jminus μ i ha) a c ↔
      SameBlock (WeakComp.L μ) a c ∧ (a = q ↔ c = q) := WeakComp.singlesOut_F_right μ i ha
  have hsplit : (univ.filter fun p : Fin m × Fin m =>
      p.1 < p.2 ∧ SameBlock (WeakComp.L μ) p.1 p.2) =
      (univ.filter fun p : Fin m × Fin m =>
        p.1 < p.2 ∧ SameBlock (WeakComp.Jminus μ i ha) p.1 p.2) ∪
      (univ.filter fun p : Fin m × Fin m => p.2 = q ∧ p.1 < q ∧
        SameBlock (WeakComp.L μ) q p.1) := by
    ext ⟨a, c⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hI]
    constructor
    · rintro ⟨hac, hs⟩
      by_cases ha' : a = q
      · subst ha'
        exfalso
        have := (sameBlock_L_iff_of_mem_blockF μ i ha (x := q) (c := c) (by omega)
          (by omega)).1 hs
        rw [Fin.lt_def] at hac; omega
      · by_cases hc : c = q
        · subst hc; exact Or.inr ⟨rfl, hac, hs.symm⟩
        · exact Or.inl ⟨hac, hs, ⟨fun h => absurd h ha', fun h => absurd h hc⟩⟩
    · rintro (⟨hac, hs, _⟩ | ⟨rfl, hac, hs⟩)
      · exact ⟨hac, hs⟩
      · exact ⟨hac, hs.symm⟩
  have hdisj : Disjoint (univ.filter fun p : Fin m × Fin m =>
      p.1 < p.2 ∧ SameBlock (WeakComp.Jminus μ i ha) p.1 p.2)
      (univ.filter fun p : Fin m × Fin m => p.2 = q ∧ p.1 < q ∧
        SameBlock (WeakComp.L μ) q p.1) := by
    rw [Finset.disjoint_filter]
    rintro ⟨a, c⟩ _ ⟨hac, hs⟩ ⟨rfl, haq, _⟩
    exact (ne_of_lt haq) (((hI _ _).1 hs).2.2 rfl)
  have hcard : (univ.filter fun p : Fin m × Fin m => p.2 = q ∧ p.1 < q ∧
      SameBlock (WeakComp.L μ) q p.1).card = μ.1 i.castSucc - 1 := by
    have e : (univ.filter fun p : Fin m × Fin m => p.2 = q ∧ p.1 < q ∧
        SameBlock (WeakComp.L μ) q p.1) =
        (univ.filter fun c : Fin m => WeakComp.partialSumNat μ i ≤ (c : ℕ) ∧
          (c : ℕ) < WeakComp.partialSumNat μ i + (μ.1 i.castSucc - 1)).map
          ⟨fun c => (c, q), fun c c' h => (Prod.mk.inj h).1⟩ := by
      ext ⟨a, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      rw [sameBlock_L_iff_of_mem_blockF μ i ha (x := q) (c := a) (by omega) (by omega),
        Fin.lt_def]
      constructor
      · rintro ⟨rfl, h1, h2, h3⟩; exact ⟨a, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨c', ⟨h1, h2⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨rfl, by omega, by omega, by omega⟩
    rw [e, Finset.card_map, card_fin_interval _ _ (by omega)]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard]
  push_cast
  have : 1 ≤ μ.1 i.castSucc := ha
  omega

/-- **`H̲_J = v^{1-a} H̲_I ∑_{p=1}^{a} T_{d'_p}`** (`J = L(μ)`, `I = J_i^-(μ)`). -/
theorem HJ_eq_F :
    HJ v (WeakComp.L μ) = vpow v (1 - (μ.1 i.castSucc : ℤ)) •
      (HJ v (WeakComp.Jminus μ i ha) * ∑ r : Fin (μ.1 i.castSucc), Tw v (cycF μ i r)) := by
  rw [HJ_eq_HI_mul v (Jminus_subset_L μ i ha), sum_minReps_Jminus μ i ha]
  congr 1
  have := len_longest_L_sub_Jminus μ i ha
  congr 1; omega

end FSetting

/-! ## Tensor space -/

section FTensor

variable (μ : WeakComp n m) (i : Fin n) (ha : 0 < μ.1 i.castSucc)

lemma tOf_eq_castSucc_iff (x : Fin m) :
    tOf (m := m) μ.1 x = i.castSucc ↔
      WeakComp.partialSumNat μ i ≤ x ∧ (x : ℕ) < WeakComp.cut μ i := by
  rw [tOf_eq_iff']; rfl

lemma cut_le_of_tOf_eq_succ {x : Fin m} (hx : tOf (m := m) μ.1 x = i.succ) :
    WeakComp.cut μ i ≤ (x : ℕ) := by
  rw [tOf_eq_succ_iff] at hx; exact hx.1

/-- `t_{μ - α_i}` is `t_μ` with the last entry `i` changed into `i + 1`. -/
theorem tOf_subAlpha :
    tOf (m := m) (WeakComp.subAlpha μ i ha).1 =
      update (tOf μ.1) (WeakComp.xi' μ i ha) i.succ := by
  have := cut_eq' μ i; have := cut_le_m μ i
  have hqv := xi'_val μ i ha
  have e := WeakComp.partialSumNat_subAlpha μ i ha
  funext x
  by_cases hx : x = WeakComp.xi' μ i ha
  · subst hx
    rw [update_self, tOf_eq_iff']
    simp only [WeakComp.partialSum, Fin.val_castSucc, Fin.val_succ]
    have e1 := e ((i : ℕ) + 1)
    have e2 := e ((i : ℕ) + 1 + 1)
    have hm := WeakComp.partialSumNat_mono μ (show (i : ℕ) + 1 ≤ i + 1 + 1 by omega)
    simp only [WeakComp.cut] at *
    simp only [↓reduceIte, show (i : ℕ) + 1 + 1 ≠ i + 1 by omega] at e1 e2
    omega
  · rw [update_of_ne hx]
    have hx' : (x : ℕ) ≠ WeakComp.cut μ i - 1 := fun h => hx (Fin.ext (by rw [h]; rfl))
    set l := tOf (m := m) μ.1 x
    have hl := (tOf_eq_iff' μ x l).1 rfl
    rw [tOf_eq_iff']
    simp only [WeakComp.partialSum, Fin.val_castSucc, Fin.val_succ] at hl ⊢
    have e1 := e l
    have e2 := e ((l : ℕ) + 1)
    simp only [WeakComp.cut] at *
    by_cases h1 : (l : ℕ) = i + 1
    · rw [h1] at hl e1 e2 ⊢
      simp only [↓reduceIte, show (i : ℕ) + 1 + 1 ≠ i + 1 by omega] at e1 e2
      omega
    · by_cases h2 : (l : ℕ) = i
      · rw [h2] at hl e1 e2 ⊢
        simp only [↓reduceIte, show (i : ℕ) ≠ i + 1 by omega] at e1 e2
        omega
      · simp only [h1, show (l : ℕ) + 1 ≠ i + 1 by omega, ↓reduceIte] at e1 e2
        omega

/-- `t_ν ∘ d'_{a-r}` is `t_μ` with the entry `i` at position `k - 1 - r` changed into `i + 1`
(the paper's `u'^{(p)}`, `p = a - r`). -/
theorem tOf_subAlpha_comp_cycF (r : Fin (μ.1 i.castSucc)) :
    tOf (m := m) (WeakComp.subAlpha μ i ha).1 ∘ ⇑(cycF μ i r) =
      update (tOf μ.1) ⟨WeakComp.cut μ i - 1 - r, by
        have := cut_le_m μ i; have := cut_eq' μ i; have := r.2; omega⟩ i.succ := by
  have := cut_eq' μ i; have := cut_le_m μ i
  have hqv := xi'_val μ i ha
  have hr := r.2
  funext x
  rw [Function.comp_apply, tOf_subAlpha]
  have hc := cycF_val μ i hr x
  by_cases h1 : WeakComp.cut μ i - 1 - r < (x : ℕ) ∧ (x : ℕ) ≤ WeakComp.cut μ i - 1
  · simp only [h1, and_self, ↓reduceIte] at hc
    rw [update_of_ne (fun e => by rw [Fin.ext_iff] at e; omega),
      update_of_ne (fun e => by rw [Fin.ext_iff] at e; simp at e; omega),
      (tOf_eq_castSucc_iff μ i _).2 (by omega), (tOf_eq_castSucc_iff μ i _).2 (by omega)]
  · simp only [h1, ↓reduceIte] at hc
    by_cases h2 : (x : ℕ) = WeakComp.cut μ i - 1 - r
    · simp only [h2, ↓reduceIte] at hc
      have e1 : cycF μ i r x = WeakComp.xi' μ i ha := Fin.ext (by rw [hc, hqv])
      have e2 : x = ⟨WeakComp.cut μ i - 1 - r, by omega⟩ := Fin.ext h2
      rw [e1, update_self, e2, update_self]
    · simp only [h2, ↓reduceIte] at hc
      have e1 : cycF μ i r x = x := Fin.ext hc
      rw [e1, update_of_ne (fun e => by rw [Fin.ext_iff] at e; omega),
        update_of_ne (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]

/-- **`u_{t_ν} T_{d'_p} = v^{a-p} u'^{(p)}`** (`p = a - r`). -/
theorem rho_Tw_cycF_u_tOf (r : Fin (μ.1 i.castSucc)) :
    rho v (MulOpposite.op (Tw v (cycF μ i r)))
        (u (tOf (WeakComp.subAlpha μ i ha).1) : Tensor A n m) =
      vpow v (r : ℤ) • u (update (tOf μ.1)
        ⟨WeakComp.cut μ i - 1 - r, by
        have := cut_le_m μ i; have := cut_eq' μ i; have := r.2; omega⟩ i.succ) := by
  have := cut_eq' μ i; have := cut_le_m μ i
  have hr := r.2
  rw [rho_Tw_u_of_inc, len_cycF μ i hr, tOf_subAlpha_comp_cycF]
  intro a b' hab h
  have hca := cycF_val μ i hr a
  have hcb := cycF_val μ i hr b'
  rw [Fin.lt_def] at hab h
  have ha' : (a : ℕ) = WeakComp.cut μ i - 1 - r ∧ WeakComp.cut μ i - 1 - r < (b' : ℕ) ∧
      (b' : ℕ) ≤ WeakComp.cut μ i - 1 := by
    rw [hca, hcb] at h; split_ifs at h <;> omega
  have e1 := congrFun (tOf_subAlpha_comp_cycF μ i ha r) a
  have e2 := congrFun (tOf_subAlpha_comp_cycF μ i ha r) b'
  simp only [Function.comp_apply] at e1 e2
  rw [e1, e2, show a = ⟨WeakComp.cut μ i - 1 - r, by omega⟩ from Fin.ext ha'.1, update_self,
    update_of_ne (a := b') (fun e => by rw [Fin.ext_iff] at e; simp at e; omega),
    (tOf_eq_castSucc_iff μ i _).2 (by omega)]
  exact Fin.castSucc_lt_succ

/-- **`f_i u_{t_μ} = ∑_{p=1}^{a} v^{1-p} u'^{(p)}`** (with `p = a - r`). -/
theorem fOp_u_tOf :
    fOp v i (u (tOf μ.1) : Tensor A n m) =
      ∑ r : Fin (μ.1 i.castSucc), vpow v ((r : ℤ) + 1 - μ.1 i.castSucc) •
        u (update (tOf μ.1) ⟨WeakComp.cut μ i - 1 - r, by
        have := cut_le_m μ i; have := cut_eq' μ i; have := r.2; omega⟩
          i.succ) := by
  have := cut_eq' μ i; have := cut_le_m μ i
  rw [fOp_u]
  symm
  refine Finset.sum_nbij (fun r : Fin (μ.1 i.castSucc) =>
    (⟨WeakComp.cut μ i - 1 - r, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro r _
    rw [Finset.mem_filter, tOf_eq_castSucc_iff]
    have := r.2
    exact ⟨Finset.mem_univ _, by simp; omega, by simp; omega⟩
  · intro r _ r' _ h
    simp only [Fin.mk.injEq] at h
    have := r.2; have := r'.2
    exact Fin.ext (by omega)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, tOf_eq_castSucc_iff] at hx
    refine ⟨⟨WeakComp.cut μ i - 1 - (x : ℕ), by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _),
      ?_⟩
    apply Fin.ext
    show WeakComp.cut μ i - 1 - (WeakComp.cut μ i - 1 - (x : ℕ)) = x
    omega
  · intro r _
    congr 1
    have hr := r.2
    have c1 : #{b' | b' < (⟨WeakComp.cut μ i - 1 - r, by omega⟩ : Fin m) ∧
        tOf (m := m) μ.1 b' = i.castSucc} = μ.1 i.castSucc - 1 - r := by
      rw [← card_fin_interval (m := m) (WeakComp.partialSumNat μ i) (μ.1 i.castSucc - 1 - r)
        (by omega)]
      congr 1
      ext b'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tOf_eq_castSucc_iff, Fin.lt_def]
      omega
    have c2 : #{b' | b' < (⟨WeakComp.cut μ i - 1 - r, by omega⟩ : Fin m) ∧
        tOf (m := m) μ.1 b' = i.succ} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro b' _ ⟨h1, h2⟩
      have := cut_le_of_tOf_eq_succ μ i h2
      rw [Fin.lt_def] at h1; simp at h1; omega
    rw [c1, c2]
    push_cast [Nat.sub_sub, show (1 : ℕ) + r ≤ μ.1 i.castSucc by omega]
    ring_nf

/-- `f_i` commutes with the right action of `H`. -/
lemma rho_commute_fOp (h : Hecke A v m) (x : Tensor A n m) :
    fOp v i (rho v (MulOpposite.op h) x) = rho v (MulOpposite.op h) (fOp v i x) := by
  have := ((mem_udotCentralizer_iff _).1 (rho_mem_udotCentralizer (n := n) v
    (MulOpposite.op h))).2.2 i 1
  rw [fDiv_one] at this
  exact (comm_apply this x).symm

/-- **Compatibility with `F_i`**: `θ_ν(res(x)) = f_i(θ_μ(x))` for `x ∈ H̲_J H` (`J = L(μ)`,
`ν = μ - α_i`, `res : H̲_I H → H̲_K H`, `I = J_i^-(μ)`, `K = L(ν)`). -/
theorem theta_res_incl_eq_fOp (x : rightIdeal v (WeakComp.L μ)) :
    (theta v (WeakComp.subAlpha μ i ha)
        (resMap v (Jminus_subset_L_subAlpha μ i ha)
          (Submodule.inclusion (rightIdeal_mono v (Jminus_subset_L μ i ha)) x)) :
        Tensor A n m) =
      fOp v i (theta v μ x) := by
  obtain ⟨_, ⟨h, rfl⟩⟩ := x
  set S := ∑ r : Fin (μ.1 i.castSucc), Tw v (cycF μ i r)
  set z := vpow v (1 - (μ.1 i.castSucc : ℤ)) • S * h
  have e1 : (Submodule.inclusion (rightIdeal_mono v (Jminus_subset_L μ i ha))
      ⟨LinearMap.mulLeft A (HJ v (WeakComp.L μ)) h, ⟨h, rfl⟩⟩ :
        rightIdeal v (WeakComp.Jminus μ i ha)) =
        ⟨HJ v (WeakComp.Jminus μ i ha) * z, ⟨z, rfl⟩⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_inclusion, LinearMap.mulLeft_apply, z]
    rw [HJ_eq_F v μ i ha, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have e2 : resMap v (Jminus_subset_L_subAlpha μ i ha)
      ⟨HJ v (WeakComp.Jminus μ i ha) * z, ⟨z, rfl⟩⟩ =
      ⟨HJ v (WeakComp.L (WeakComp.subAlpha μ i ha)) * z, ⟨z, rfl⟩⟩ :=
    Subtype.ext (resMap_HJ_mul v _ z)
  rw [e1, e2, theta_HJ_mul]
  have e3 : (⟨LinearMap.mulLeft A (HJ v (WeakComp.L μ)) h, ⟨h, rfl⟩⟩ :
      rightIdeal v (WeakComp.L μ)) = ⟨HJ v (WeakComp.L μ) * h, ⟨h, rfl⟩⟩ := rfl
  rw [e3, theta_HJ_mul, rho_commute_fOp, fOp_u_tOf]
  simp only [z, S, rho_op_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  congr 1
  rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply, Finset.op_sum, map_sum,
    LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rho_Tw_cycF_u_tOf, smul_smul, ← vpow_add]
  congr 2; ring_nf

/-- If `μ_i = 0`, then `f_i` kills the weight space `V_μ`. -/
theorem fOp_eq_zero_of_mem_weightSpace (μ : Fin (n + 1) → ℕ) (ha0 : μ i.castSucc = 0)
    {x : Tensor A n m} (hx : x ∈ weightSpace μ) : fOp v i x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single t a =>
    have e : (Finsupp.single t a : Tensor A n m) = a • u t := by simp [u]
    rw [e, map_smul, map_smul, proj_u]
    split_ifs with ht
    · rw [fOp_u, Finset.sum_eq_zero, smul_zero]
      intro a' ha'
      exfalso
      rw [Finset.mem_filter] at ha'
      have : 0 < content t i.castSucc := by
        rw [content]; exact Finset.card_pos.2 ⟨a', by simp [ha'.2]⟩
      rw [ht, ha0] at this; exact lt_irrefl _ this
    · simp

end FTensor

end CatSW.SW

end

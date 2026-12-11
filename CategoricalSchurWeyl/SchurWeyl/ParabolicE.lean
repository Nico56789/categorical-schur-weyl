/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.SchurWeyl.ParabolicWeight

/-!
# Compatibility of `θ_μ` with `E_i` (paper, second half of the proof of Theorem 7.5 `thm:decatV`, after eq. (7.2) `eq:chE`)

Generic part (`I ⊆ J`):
* `HJ_eq_mul_HI`: `H̲_J = v^{ℓ(w_I) - ℓ(w_J)} (∑_d T_{d⁻¹}) H̲_I`;
* `rightIdeal_mono`: **`H̲_J H ⊆ H̲_I H`**;
* `resMap`: **the right `H`-linear map `res : H̲_I H → H̲_J H`, `H̲_I h ↦ H̲_J h`**
  (`resMap_HJ_mul`; it is left multiplication by a fixed element, hence well defined).

The `E_i` case.  Let `μ ∈ WC_{n+1}(m)`, `i : Fin n` (the paper's `i + 1`), `b = μ_{i+1} > 0`
(our `μ.1 i.succ`), `ν = μ + α_i`, `J = L(μ)`, `K = L(ν)`, `I = J ∩ K = J_i^+(μ)` and
`k = cut μ i` (0-based position of the first entry of the `(i+1)`-st block).

* `cycPerm k r = s_k s_{k+1} ⋯ s_{k+r-1}` (0-based indices; the paper's `d_{r+1}`),
  `len_cycPerm`: `ℓ(d_p) = p - 1`;
* `filter_minReps_eq`: the minimal representatives of `W_I \ S_m` lying in `W_J` are exactly the
  `d_p`, `1 ≤ p ≤ b` (`sum_minReps_Jplus`);
* `len_longest_L_sub_Jplus`: **`ℓ(w_J) - ℓ(w_I) = b - 1`**;
* `HJ_eq_E`: **`H̲_J = v^{1-b} H̲_I ∑_{p=1}^{b} T_{d_p}`**;
* `rho_Tw_cyc_u_tOf`: **`u_{t_ν} T_{d_p} = v^{p-1} u^{(p)}`**, where `u^{(p)}` is `u_{t_μ}` with the
  `p`-th occurrence of `u_{i+1}` changed into `u_i`;
* `eOp_u_tOf`: **`e_i u_{t_μ} = ∑_{p=1}^{b} v^{p-b} u^{(p)}`**;
* `theta_res_incl_eq_eOp`: **`θ_ν(res(x)) = e_i(θ_μ(x))`** for `x ∈ H̲_J H`;
* `eOp_eq_zero_of_mem_weightSpace`: if `b = 0`, `e_i` kills `V_μ`.
-/

@[expose] public section

noncomputable section

namespace CatSW.SW

open Finset Function

variable {A : Type*} [CommRing A] (v : Aˣ) {n m : ℕ}

local notation "Perm" => Equiv.Perm (Fin m)

/-! ## Inclusions and restrictions between the right ideals -/

section Generic

variable {I J : Set (Fin (m - 1))}

/-- `H̲_J = v^{ℓ(w_I) - ℓ(w_J)} (∑_d T_{d⁻¹}) H̲_I` for `I ⊆ J`, `d` over the minimal
representatives of `W_I \ S_m` lying in `W_J`. -/
theorem HJ_eq_mul_HI (hIJ : I ⊆ J) :
    HJ v J = vpow v ((len (longest I) : ℤ) - len (longest J)) •
      ((∑ d ∈ (minReps I).filter (· ∈ parabolic J), Tw v d⁻¹) * HJ v I) := by
  classical
  have hinv : ∀ K : Set (Fin (m - 1)), PJ v K = ∑ w ∈ parabolic K, Tw v w⁻¹ := by
    intro K
    refine Finset.sum_nbij' (·⁻¹) (·⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro w hw; exact inv_mem_parabolic hw
    · intro w hw; exact inv_mem_parabolic hw
    · intro w _; simp
    · intro w _; simp
    · intro w _; simp
  rw [HJ_eq_PJ, HJ_eq_PJ, mul_smul_comm, smul_smul, ← vpow_add, hinv J,
    sum_parabolic_eq_sum_minReps hIJ, Finset.sum_mul]
  have e : ∀ d ∈ (minReps I).filter (· ∈ parabolic J),
      ∑ x ∈ parabolic I, Tw v (x * d)⁻¹ = Tw v d⁻¹ * PJ v I := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [hinv I, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Tw_mul_Tw, mul_inv_rev]
    rw [← mul_inv_rev, len_inv, len_inv, len_inv, len_mul_minReps hx hd.1, add_comm]
  rw [Finset.sum_congr rfl e]
  congr 1; ring_nf

/-- **`H̲_J H ⊆ H̲_I H`** for `I ⊆ J`. -/
theorem rightIdeal_mono (hIJ : I ⊆ J) : rightIdeal v J ≤ rightIdeal v I := by
  rintro _ ⟨h, rfl⟩
  rw [LinearMap.mulLeft_apply, HJ_eq_HI_mul v hIJ, smul_mul_assoc, mul_assoc]
  exact Submodule.smul_mem _ _ ⟨_, rfl⟩

/-- The element `Z` with `H̲_J = Z H̲_I`. -/
def resElt (I J : Set (Fin (m - 1))) : Hecke A v m :=
  vpow v ((len (longest I) : ℤ) - len (longest J)) •
    ∑ d ∈ (minReps I).filter (· ∈ parabolic J), Tw v d⁻¹

lemma resElt_mul (hIJ : I ⊆ J) : resElt v I J * HJ v I = HJ v J := by
  rw [resElt, smul_mul_assoc, ← HJ_eq_mul_HI v hIJ]

/-- **The restriction map `res : H̲_I H → H̲_J H`, `H̲_I h ↦ H̲_J h`** (`I ⊆ J`). -/
def resMap (hIJ : I ⊆ J) : rightIdeal v I →ₗ[A] rightIdeal v J :=
  LinearMap.codRestrict (rightIdeal v J)
    (LinearMap.mulLeft A (resElt v I J) ∘ₗ (rightIdeal v I).subtype) (by
      rintro ⟨_, ⟨h, rfl⟩⟩
      refine ⟨h, ?_⟩
      simp only [LinearMap.mulLeft_apply, LinearMap.comp_apply, Submodule.subtype_apply]
      rw [← mul_assoc, resElt_mul v hIJ])

/-- `res(H̲_I h) = H̲_J h`. -/
theorem resMap_HJ_mul (hIJ : I ⊆ J) (h : Hecke A v m) :
    (resMap v hIJ ⟨HJ v I * h, ⟨h, rfl⟩⟩ : Hecke A v m) = HJ v J * h := by
  simp only [resMap, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.mulLeft_apply]
  rw [← mul_assoc, resElt_mul v hIJ]

/-- `res` is right `H`-linear. -/
theorem resMap_mul (hIJ : I ⊆ J) (x : rightIdeal v I) (h : Hecke A v m) :
    (resMap v hIJ ⟨x * h, rightIdeal_mul_mem v x.2 h⟩ : Hecke A v m) =
      (resMap v hIJ x : Hecke A v m) * h := by
  simp only [resMap, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.mulLeft_apply, mul_assoc]

end Generic

/-! ## The cycles `d_p = s_k s_{k+1} ⋯ s_{k+p-2}` -/

section Cycles

/-- `cycPerm k r = s_k s_{k+1} ⋯ s_{k+r-1}` (0-based indices of simple reflections; a factor with
an out-of-range index is omitted). The paper's `d_p` is `cycPerm k (p - 1)`. -/
def cycPerm (k : ℕ) : ℕ → Perm
  | 0 => 1
  | r + 1 => cycPerm k r * if h : k + r + 1 < m then simpleSwap m ⟨k + r, by omega⟩ else 1

/-- `d = cycPerm k r` sends `x ↦ x + 1` on `[k, k + r)` and `k + r ↦ k`. -/
theorem cycPerm_val {k r : ℕ} (hk : k + r < m) (x : Fin m) :
    (cycPerm k r x : ℕ) =
      if k ≤ (x : ℕ) ∧ (x : ℕ) < k + r then (x : ℕ) + 1
      else if (x : ℕ) = k + r then k else (x : ℕ) := by
  induction r generalizing x with
  | zero =>
    simp only [cycPerm, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ r ih =>
    rw [cycPerm, dite_eq_left_of_eq_true (eq_true (by omega)), Equiv.Perm.mul_apply,
      ih (by omega), simpleSwap_val]
    dsimp only
    split_ifs <;> omega

lemma cycPerm_apply_top {k r : ℕ} (hk : k + r < m) :
    (cycPerm (m := m) k r ⟨k + r, hk⟩ : ℕ) = k := by
  rw [cycPerm_val hk]; simp

lemma cycPerm_apply_of_lt {k r : ℕ} (hk : k + r < m) {x : Fin m} (hx : k + r < (x : ℕ)) :
    (cycPerm (m := m) k r x : ℕ) = x := by
  rw [cycPerm_val hk]; split_ifs <;> omega

theorem len_cycPerm {k r : ℕ} (hk : k + r < m) : len (cycPerm (m := m) k r) = r := by
  induction r with
  | zero => simp [cycPerm]
  | succ r ih =>
    have hasc : (cycPerm (m := m) k r) (swapLo m ⟨k + r, by omega⟩) <
        (cycPerm k r) (swapHi m ⟨k + r, by omega⟩) := by
      rw [Fin.lt_def]
      show (cycPerm (m := m) k r ⟨k + r, by omega⟩ : ℕ) <
        (cycPerm (m := m) k r ⟨k + r + 1, by omega⟩ : ℕ)
      rw [cycPerm_apply_top (by omega), cycPerm_apply_of_lt (by omega) (by simp)]
      show k < k + r + 1
      omega
    rw [cycPerm, dite_eq_left_of_eq_true (eq_true (by omega)), len_mul_simpleSwap_of_lt hasc,
      ih (by omega)]

lemma cycPerm_apply_eq_self {k r : ℕ} (hk : k + r < m) {x : Fin m}
    (hx : ¬ (k ≤ (x : ℕ) ∧ (x : ℕ) ≤ k + r)) : cycPerm k r x = x := by
  apply Fin.ext
  rw [cycPerm_val hk]
  split_ifs <;> omega

end Cycles

/-! ## The `E_i` setting -/

section ESetting

variable (μ : WeakComp n m) (i : Fin n) (hb : 0 < μ.1 i.succ)

lemma cut_add_lt : WeakComp.cut μ i + μ.1 i.succ ≤ m := WeakComp.cut_add_le μ i

include hb in
/-- The `(i+1)`-st block of `μ` is `[k, k + b)`. -/
lemma sameBlock_L_iff_of_mem_block {a c : Fin m} (ha : WeakComp.cut μ i ≤ a)
    (ha' : (a : ℕ) < WeakComp.cut μ i + μ.1 i.succ) :
    SameBlock (WeakComp.L μ) a c ↔
      WeakComp.cut μ i ≤ c ∧ (c : ℕ) < WeakComp.cut μ i + μ.1 i.succ := by
  have hB := WeakComp.isBlock_succ μ i hb
  rw [hB.sameBlock_iff (by rw [Fin.le_iff_val_le_val]; simpa [WeakComp.xi] using ha)
    (by rw [Fin.le_iff_val_le_val]; simp only [WeakComp.blockEnd]; omega)]
  simp only [Fin.le_iff_val_le_val, WeakComp.xi, WeakComp.blockEnd]
  omega

lemma Jplus_subset_L : WeakComp.Jplus μ i hb ⊆ WeakComp.L μ := fun _ hj => hj.1

lemma Jplus_subset_L_addAlpha :
    WeakComp.Jplus μ i hb ⊆ WeakComp.L (WeakComp.addAlpha μ i hb) := fun _ hj => hj.2

include hb in
lemma cycPerm_mem_parabolic {r : ℕ} (hr : r < μ.1 i.succ) :
    cycPerm (m := m) (WeakComp.cut μ i) r ∈ parabolic (WeakComp.L μ) := by
  have hk := cut_add_lt μ i
  refine mem_parabolic.2 fun x => ?_
  by_cases hx : WeakComp.cut μ i ≤ (x : ℕ) ∧ (x : ℕ) ≤ WeakComp.cut μ i + r
  · rw [sameBlock_L_iff_of_mem_block μ i hb (by omega) (by omega), cycPerm_val (by omega)]
    split_ifs <;> omega
  · rw [cycPerm_apply_eq_self (by omega) hx]; exact SameBlock.refl x

lemma cycPerm_mem_minReps {r : ℕ} (hr : r < μ.1 i.succ) :
    cycPerm (m := m) (WeakComp.cut μ i) r ∈ minReps (WeakComp.Jplus μ i hb) := by
  have hk := cut_add_lt μ i
  refine mem_minReps.2 fun j hj => ?_
  have hjq : (j : ℕ) ≠ WeakComp.cut μ i := by
    rw [WeakComp.Jplus_eq_diff_first] at hj; exact hj.2
  set c := cycPerm (m := m) (WeakComp.cut μ i) r
  have h1 : (c (c⁻¹ (swapLo m j)) : ℕ) = j := by simp
  have h2 : (c (c⁻¹ (swapHi m j)) : ℕ) = j + 1 := by simp
  rw [cycPerm_val (by omega)] at h1 h2
  rw [Fin.lt_def]
  split_ifs at h1 h2 <;> omega

lemma cycPerm_injective {r r' : ℕ} (hr : r < μ.1 i.succ) (hr' : r' < μ.1 i.succ)
    (h : cycPerm (m := m) (WeakComp.cut μ i) r = cycPerm (WeakComp.cut μ i) r') : r = r' := by
  have hk := cut_add_lt μ i
  have := congrArg (fun d : Perm => (d ⟨WeakComp.cut μ i + r, by omega⟩ : ℕ)) h
  rw [cycPerm_val (by omega), cycPerm_val (by omega)] at this
  have hx : ((⟨WeakComp.cut μ i + r, by omega⟩ : Fin m) : ℕ) = WeakComp.cut μ i + r := rfl
  split_ifs at this <;> omega

/-- The minimal representatives of `W_I \ S_m` lying in `W_J` are exactly the `d_p`. -/
theorem exists_cycPerm_eq {d : Perm} (hd : d ∈ minReps (WeakComp.Jplus μ i hb))
    (hdJ : d ∈ parabolic (WeakComp.L μ)) :
    ∃ r < μ.1 i.succ, cycPerm (WeakComp.cut μ i) r = d := by
  have hk := cut_add_lt μ i
  set q : Fin m := WeakComp.xi μ i hb
  have hqv : (q : ℕ) = WeakComp.cut μ i := rfl
  set x0 := d⁻¹ q
  have hx0 : SameBlock (WeakComp.L μ) q x0 := mem_parabolic.1 (inv_mem_parabolic hdJ) q
  rw [sameBlock_L_iff_of_mem_block μ i hb (by omega) (by omega)] at hx0
  set r := (x0 : ℕ) - WeakComp.cut μ i
  have hr : r < μ.1 i.succ := by omega
  set c := cycPerm (m := m) (WeakComp.cut μ i) r
  have hcx0 : c x0 = q := by
    apply Fin.ext; rw [cycPerm_val (by omega)]; split_ifs <;> omega
  set y := c * d⁻¹
  have hyJ : y ∈ parabolic (WeakComp.L μ) :=
    mul_mem_parabolic (cycPerm_mem_parabolic μ i hb hr) (inv_mem_parabolic hdJ)
  have hyq : y q = q := by simp only [y, Equiv.Perm.mul_apply]; exact hcx0
  have hyI : y ∈ parabolic (WeakComp.Jplus μ i hb) := by
    refine mem_parabolic.2 fun x => (WeakComp.singlesOut_right μ i hb x (y x)).2
      ⟨mem_parabolic.1 hyJ x, ?_, ?_⟩
    · rintro rfl; exact hyq
    · intro h; exact y.injective (h.trans hyq.symm)
  have e : y * d = 1 * c := by simp [y]
  exact ⟨r, hr, ((parabolic_mul_minReps_inj hyI one_mem_parabolic hd
    (cycPerm_mem_minReps μ i hb hr) e).2).symm⟩

/-- Reindexing sums over `{d_p}`. -/
theorem sum_minReps_Jplus {M : Type*} [AddCommMonoid M] (F : Perm → M) :
    ∑ d ∈ (minReps (WeakComp.Jplus μ i hb)).filter (· ∈ parabolic (WeakComp.L μ)), F d =
      ∑ r : Fin (μ.1 i.succ), F (cycPerm (WeakComp.cut μ i) r) := by
  symm
  refine Finset.sum_bij (fun (r : Fin (μ.1 i.succ)) _ => cycPerm (WeakComp.cut μ i) r) ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro r _
    rw [Finset.mem_filter]
    exact ⟨cycPerm_mem_minReps μ i hb r.2, cycPerm_mem_parabolic μ i hb r.2⟩
  · intro r _ r' _ h
    exact Fin.ext (cycPerm_injective μ i r.2 r'.2 h)
  · intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨r, hr, rfl⟩ := exists_cycPerm_eq μ i hb hd.1 hd.2
    exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩

open Classical in
/-- **`ℓ(w_J) - ℓ(w_I) = b - 1`.** -/
theorem len_longest_L_sub_Jplus :
    (len (longest (WeakComp.L μ)) : ℤ) - len (longest (WeakComp.Jplus μ i hb)) =
      μ.1 i.succ - 1 := by
  have hk := cut_add_lt μ i
  have hqv : (WeakComp.xi μ i hb : ℕ) = WeakComp.cut μ i := rfl
  set q : Fin m := WeakComp.xi μ i hb
  rw [len_longest, len_longest]
  have hI : ∀ a c : Fin m, SameBlock (WeakComp.Jplus μ i hb) a c ↔
      SameBlock (WeakComp.L μ) a c ∧ (a = q ↔ c = q) := WeakComp.singlesOut_right μ i hb
  have hsplit : (univ.filter fun p : Fin m × Fin m =>
      p.1 < p.2 ∧ SameBlock (WeakComp.L μ) p.1 p.2) =
      (univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ SameBlock (WeakComp.Jplus μ i hb) p.1 p.2) ∪
      (univ.filter fun p : Fin m × Fin m => p.1 = q ∧ q < p.2 ∧
        SameBlock (WeakComp.L μ) q p.2) := by
    ext ⟨a, c⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hI]
    constructor
    · rintro ⟨hac, hs⟩
      by_cases hc : c = q
      · subst hc
        -- `a < q` in the block of `q`: impossible
        exfalso
        have := (sameBlock_L_iff_of_mem_block μ i hb (a := q) (c := a) (by omega)
          (by omega)).1 hs.symm
        rw [Fin.lt_def] at hac; omega
      · by_cases ha : a = q
        · subst ha; exact Or.inr ⟨rfl, hac, hs⟩
        · exact Or.inl ⟨hac, hs, ⟨fun h => absurd h ha, fun h => absurd h hc⟩⟩
    · rintro (⟨hac, hs, _⟩ | ⟨rfl, hac, hs⟩)
      · exact ⟨hac, hs⟩
      · exact ⟨hac, hs⟩
  have hdisj : Disjoint (univ.filter fun p : Fin m × Fin m =>
      p.1 < p.2 ∧ SameBlock (WeakComp.Jplus μ i hb) p.1 p.2)
      (univ.filter fun p : Fin m × Fin m => p.1 = q ∧ q < p.2 ∧
        SameBlock (WeakComp.L μ) q p.2) := by
    rw [Finset.disjoint_filter]
    rintro ⟨a, c⟩ _ ⟨hac, hs⟩ ⟨rfl, hqc, _⟩
    exact (ne_of_lt hqc) (((hI _ _).1 hs).2.1 rfl).symm
  have hcard : (univ.filter fun p : Fin m × Fin m => p.1 = q ∧ q < p.2 ∧
      SameBlock (WeakComp.L μ) q p.2).card = μ.1 i.succ - 1 := by
    have e : (univ.filter fun p : Fin m × Fin m => p.1 = q ∧ q < p.2 ∧
        SameBlock (WeakComp.L μ) q p.2) =
        (univ.filter fun c : Fin m => WeakComp.cut μ i + 1 ≤ (c : ℕ) ∧
          (c : ℕ) < WeakComp.cut μ i + 1 + (μ.1 i.succ - 1)).map
          ⟨fun c => (q, c), fun c c' h => (Prod.mk.inj h).2⟩ := by
      ext ⟨a, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      rw [sameBlock_L_iff_of_mem_block μ i hb (a := q) (c := c) (by omega) (by omega), Fin.lt_def]
      constructor
      · rintro ⟨rfl, h1, h2, h3⟩; exact ⟨c, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨c', ⟨h1, h2⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨rfl, by omega, by omega, by omega⟩
    rw [e, Finset.card_map, card_fin_interval _ _ (by omega)]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard]
  push_cast
  have : 1 ≤ μ.1 i.succ := hb
  omega

/-- **`H̲_J = v^{1-b} H̲_I ∑_{p=1}^{b} T_{d_p}`** (`J = L(μ)`, `I = J_i^+(μ)`). -/
theorem HJ_eq_E :
    HJ v (WeakComp.L μ) = vpow v (1 - (μ.1 i.succ : ℤ)) •
      (HJ v (WeakComp.Jplus μ i hb) *
        ∑ r : Fin (μ.1 i.succ), Tw v (cycPerm (WeakComp.cut μ i) r)) := by
  rw [HJ_eq_HI_mul v (Jplus_subset_L μ i hb), sum_minReps_Jplus μ i hb]
  congr 1
  have := len_longest_L_sub_Jplus μ i hb
  congr 1; omega

end ESetting

/-! ## Tensor space -/

section ETensor

variable (μ : WeakComp n m) (i : Fin n) (hb : 0 < μ.1 i.succ)

lemma partialSum_succ_castSucc : WeakComp.partialSum μ i.succ.castSucc = WeakComp.cut μ i := rfl

lemma tOf_eq_succ_iff (a : Fin m) :
    tOf (m := m) μ.1 a = i.succ ↔
      WeakComp.cut μ i ≤ a ∧ (a : ℕ) < WeakComp.cut μ i + μ.1 i.succ := by
  rw [tOf_eq_iff', WeakComp.partialSum_succ, partialSum_succ_castSucc]

lemma lt_cut_of_tOf_eq_castSucc {a : Fin m} (ha : tOf (m := m) μ.1 a = i.castSucc) :
    (a : ℕ) < WeakComp.cut μ i := by
  rw [tOf_eq_iff'] at ha
  have : WeakComp.partialSum μ i.castSucc.succ = WeakComp.cut μ i := rfl
  omega

/-- `t_{μ + α_i}` is `t_μ` with the first entry `i + 1` changed into `i`. -/
theorem tOf_addAlpha :
    tOf (m := m) (WeakComp.addAlpha μ i hb).1 =
      update (tOf μ.1) (WeakComp.xi μ i hb) i.castSucc := by
  have hk := cut_add_lt μ i
  funext x
  by_cases hx : x = WeakComp.xi μ i hb
  · subst hx
    rw [update_self, tOf_eq_iff']
    simp only [WeakComp.partialSum, Fin.val_castSucc, Fin.val_succ,
      WeakComp.partialSumNat_addAlpha, WeakComp.xi, WeakComp.cut]
    have := WeakComp.partialSumNat_mono μ (show (i : ℕ) ≤ i + 1 by omega)
    split_ifs <;> omega
  · rw [update_of_ne hx]
    have hx' : (x : ℕ) ≠ WeakComp.cut μ i := fun e => hx (Fin.ext e)
    set l := tOf (m := m) μ.1 x
    have hl := (tOf_eq_iff' μ x l).1 rfl
    rw [tOf_eq_iff']
    simp only [WeakComp.partialSum, Fin.val_castSucc, Fin.val_succ,
      WeakComp.partialSumNat_addAlpha] at hl ⊢
    simp only [WeakComp.cut] at hx'
    by_cases h1 : (l : ℕ) = i + 1
    · rw [h1] at hl ⊢; split_ifs <;> omega
    · by_cases h2 : (l : ℕ) = i
      · rw [h2] at hl ⊢; split_ifs <;> omega
      · split_ifs <;> omega

/-- `t_ν ∘ d_{r+1}` is `t_μ` with the `(r+1)`-st entry `i + 1` changed into `i` (this is the
paper's `u^{(p)}`, `p = r + 1`). -/
theorem tOf_addAlpha_comp_cycPerm (r : Fin (μ.1 i.succ)) :
    tOf (m := m) (WeakComp.addAlpha μ i hb).1 ∘ ⇑(cycPerm (WeakComp.cut μ i) r) =
      update (tOf μ.1) ⟨WeakComp.cut μ i + r, by have := cut_add_lt μ i; omega⟩ i.castSucc := by
  have hk := cut_add_lt μ i
  have hr := r.2
  funext x
  rw [Function.comp_apply, tOf_addAlpha]
  have hc := cycPerm_val (m := m) (k := WeakComp.cut μ i) (r := r) (by omega) x
  by_cases h1 : WeakComp.cut μ i ≤ (x : ℕ) ∧ (x : ℕ) < WeakComp.cut μ i + r
  · simp only [h1, and_self, ↓reduceIte] at hc
    rw [update_of_ne (fun e => by rw [Fin.ext_iff] at e; simp [WeakComp.xi] at e; omega),
      update_of_ne (fun e => by rw [Fin.ext_iff] at e; simp at e; omega),
      (tOf_eq_succ_iff μ i _).2 (by omega), (tOf_eq_succ_iff μ i _).2 (by omega)]
  · simp only [h1, ↓reduceIte] at hc
    by_cases h2 : (x : ℕ) = WeakComp.cut μ i + r
    · simp only [h2, ↓reduceIte] at hc
      have e1 : cycPerm (WeakComp.cut μ i) r x = WeakComp.xi μ i hb := Fin.ext hc
      have e2 : x = ⟨WeakComp.cut μ i + r, by omega⟩ := Fin.ext h2
      rw [e1, update_self, e2, update_self]
    · simp only [h2, ↓reduceIte] at hc
      have e1 : cycPerm (WeakComp.cut μ i) r x = x := Fin.ext hc
      rw [e1, update_of_ne (fun e => by rw [Fin.ext_iff] at e; simp [WeakComp.xi] at e; omega),
        update_of_ne (fun e => by rw [Fin.ext_iff] at e; simp at e; omega)]

/-- **`u_{t_ν} T_{d_p} = v^{p-1} u^{(p)}`.** -/
theorem rho_Tw_cyc_u_tOf (r : Fin (μ.1 i.succ)) :
    rho v (MulOpposite.op (Tw v (cycPerm (WeakComp.cut μ i) r)))
        (u (tOf (WeakComp.addAlpha μ i hb).1) : Tensor A n m) =
      vpow v (r : ℤ) • u (update (tOf μ.1)
        ⟨WeakComp.cut μ i + r, by have := cut_add_lt μ i; omega⟩ i.castSucc) := by
  have hk := cut_add_lt μ i
  have hr := r.2
  rw [rho_Tw_u_of_inc, len_cycPerm (by omega), tOf_addAlpha_comp_cycPerm]
  intro a b' hab h
  have hca := cycPerm_val (m := m) (k := WeakComp.cut μ i) (r := r) (by omega) a
  have hcb := cycPerm_val (m := m) (k := WeakComp.cut μ i) (r := r) (by omega) b'
  rw [Fin.lt_def] at hab h
  have hb' : (b' : ℕ) = WeakComp.cut μ i + r ∧ WeakComp.cut μ i ≤ (a : ℕ) ∧
      (a : ℕ) < WeakComp.cut μ i + r := by
    rw [hca, hcb] at h; split_ifs at h <;> omega
  have e1 := congrFun (tOf_addAlpha_comp_cycPerm μ i hb r) a
  have e2 := congrFun (tOf_addAlpha_comp_cycPerm μ i hb r) b'
  simp only [Function.comp_apply] at e1 e2
  rw [e1, e2, show b' = ⟨WeakComp.cut μ i + r, by omega⟩ from Fin.ext hb'.1, update_self,
    update_of_ne (a := a) (fun e => by rw [Fin.ext_iff] at e; simp at e; omega),
    (tOf_eq_succ_iff μ i _).2 (by omega)]
  exact Fin.castSucc_lt_succ

/-- **`e_i u_{t_μ} = ∑_{p=1}^{b} v^{p-b} u^{(p)}`.** -/
theorem eOp_u_tOf :
    eOp v i (u (tOf μ.1) : Tensor A n m) =
      ∑ r : Fin (μ.1 i.succ), vpow v ((r : ℤ) + 1 - μ.1 i.succ) •
        u (update (tOf μ.1) ⟨WeakComp.cut μ i + r, by have := cut_add_lt μ i; omega⟩
          i.castSucc) := by
  have hk := cut_add_lt μ i
  rw [eOp_u]
  symm
  refine Finset.sum_nbij (fun r : Fin (μ.1 i.succ) =>
    (⟨WeakComp.cut μ i + r, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro r _
    rw [Finset.mem_filter, tOf_eq_succ_iff]
    exact ⟨Finset.mem_univ _, by simp, by simp⟩
  · intro r _ r' _ h
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, tOf_eq_succ_iff] at ha
    refine ⟨⟨(a : ℕ) - WeakComp.cut μ i, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    apply Fin.ext
    show WeakComp.cut μ i + ((a : ℕ) - WeakComp.cut μ i) = a
    omega
  · intro r _
    congr 1
    have c1 : #{b' | (⟨WeakComp.cut μ i + r, by omega⟩ : Fin m) < b' ∧
        tOf (m := m) μ.1 b' = i.castSucc} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro b' _ ⟨h1, h2⟩
      have := lt_cut_of_tOf_eq_castSucc μ i h2
      rw [Fin.lt_def] at h1; simp at h1; omega
    have c2 : #{b' | (⟨WeakComp.cut μ i + r, by omega⟩ : Fin m) < b' ∧
        tOf (m := m) μ.1 b' = i.succ} = μ.1 i.succ - 1 - r := by
      rw [← card_fin_interval (m := m) (WeakComp.cut μ i + r + 1) (μ.1 i.succ - 1 - r)
        (by have := r.2; omega)]
      congr 1
      ext b'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tOf_eq_succ_iff, Fin.lt_def]
      have := r.2
      omega
    rw [c1, c2]
    have := r.2
    push_cast [Nat.sub_sub, show (1 : ℕ) + r ≤ μ.1 i.succ by omega]
    ring_nf

/-- `e_i` commutes with the right action of `H`. -/
lemma rho_commute_eOp (h : Hecke A v m) (x : Tensor A n m) :
    eOp v i (rho v (MulOpposite.op h) x) = rho v (MulOpposite.op h) (eOp v i x) := by
  have := ((mem_udotCentralizer_iff _).1 (rho_mem_udotCentralizer (n := n) v
    (MulOpposite.op h))).2.1 i 1
  rw [eDiv_one] at this
  exact (comm_apply this x).symm

/-- **Compatibility with `E_i`**: `θ_ν(res(x)) = e_i(θ_μ(x))` for `x ∈ H̲_J H` (`J = L(μ)`,
`ν = μ + α_i`, `res : H̲_I H → H̲_K H`, `I = J_i^+(μ)`, `K = L(ν)`). -/
theorem theta_res_incl_eq_eOp (x : rightIdeal v (WeakComp.L μ)) :
    (theta v (WeakComp.addAlpha μ i hb)
        (resMap v (Jplus_subset_L_addAlpha μ i hb)
          (Submodule.inclusion (rightIdeal_mono v (Jplus_subset_L μ i hb)) x)) :
        Tensor A n m) =
      eOp v i (theta v μ x) := by
  obtain ⟨_, ⟨h, rfl⟩⟩ := x
  set S := ∑ r : Fin (μ.1 i.succ), Tw v (cycPerm (WeakComp.cut μ i) r)
  set z := vpow v (1 - (μ.1 i.succ : ℤ)) • S * h
  have e1 : (Submodule.inclusion (rightIdeal_mono v (Jplus_subset_L μ i hb))
      ⟨LinearMap.mulLeft A (HJ v (WeakComp.L μ)) h, ⟨h, rfl⟩⟩ :
        rightIdeal v (WeakComp.Jplus μ i hb)) = ⟨HJ v (WeakComp.Jplus μ i hb) * z, ⟨z, rfl⟩⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_inclusion, LinearMap.mulLeft_apply, z]
    rw [HJ_eq_E v μ i hb, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc]
  have e2 : resMap v (Jplus_subset_L_addAlpha μ i hb)
      ⟨HJ v (WeakComp.Jplus μ i hb) * z, ⟨z, rfl⟩⟩ =
      ⟨HJ v (WeakComp.L (WeakComp.addAlpha μ i hb)) * z, ⟨z, rfl⟩⟩ :=
    Subtype.ext (resMap_HJ_mul v _ z)
  rw [e1, e2, theta_HJ_mul]
  have e3 : (⟨LinearMap.mulLeft A (HJ v (WeakComp.L μ)) h, ⟨h, rfl⟩⟩ :
      rightIdeal v (WeakComp.L μ)) = ⟨HJ v (WeakComp.L μ) * h, ⟨h, rfl⟩⟩ := rfl
  rw [e3, theta_HJ_mul, rho_commute_eOp, eOp_u_tOf]
  simp only [z, S, rho_op_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
  congr 1
  rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply, Finset.op_sum, map_sum,
    LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rho_Tw_cyc_u_tOf, smul_smul, ← vpow_add]
  congr 2; ring_nf

/-- If `μ_{i+1} = 0`, then `e_i` kills the weight space `V_μ`. -/
theorem eOp_eq_zero_of_mem_weightSpace (μ : Fin (n + 1) → ℕ) (hb0 : μ i.succ = 0)
    {x : Tensor A n m} (hx : x ∈ weightSpace μ) : eOp v i x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single t a =>
    have e : (Finsupp.single t a : Tensor A n m) = a • u t := by simp [u]
    rw [e, map_smul, map_smul, proj_u]
    split_ifs with ht
    · rw [eOp_u, Finset.sum_eq_zero, smul_zero]
      intro a' ha'
      exfalso
      rw [Finset.mem_filter] at ha'
      have : 0 < content t i.succ := by
        rw [content]; exact Finset.card_pos.2 ⟨a', by simp [ha'.2]⟩
      rw [ht, hb0] at this; exact lt_irrefl _ this
    · simp

end ETensor

end CatSW.SW

end

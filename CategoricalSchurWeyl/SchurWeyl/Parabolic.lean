/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.SchurWeyl.ParabolicBasis

/-!
# Parabolic elements `H̲_J` of the Hecke algebra (paper, §2.3.3)

For a set `J` of simple reflections (`J : Set (Fin (m - 1))`; `W_J = parabolic J`,
`w_J = longest J`), over any commutative ring `A` with a unit `v`:

* `HJ v J := ∑_{w ∈ W_J} v^{ℓ(w_J) - ℓ(w)} H_w` (the paper's `H̲_J`) and
  `piJ v J := ∑_{w ∈ W_J} v^{ℓ(w_J) - 2ℓ(w)}` (the paper's `π(J)`);
* `HJ_eq_PJ`: **`H̲_J = v^{-ℓ(w_J)} ∑_{w ∈ W_J} T_w`**;
* `gen_mul_HJ`, `HJ_mul_gen`: **`H_s H̲_J = H̲_J H_s = v⁻¹ H̲_J`** for `s ∈ J`;
* `HJ_mul_HJ`, `HJ_mul_HJ'`: **`H̲_K H̲_J = H̲_J H̲_K = π(J) H̲_K`** for `J ⊆ K`;
* `rightIdeal v J` (the paper's `H̲_J H`) and `mem_rightIdeal_iff` (the paper's (HJ)):
  **`H̲_J H = {c | H_s c = v⁻¹ c ∀ s ∈ J}`**;
* `rightIdealBasis v J`: **the elements `H̲_J T_d`, `d` running over the minimal length
  representatives of `W_J \ S_m`, form a basis of `H̲_J H`**;
* `HJ_eq_HI_mul`: for `I ⊆ J`, `H̲_J = v^{ℓ(w_I) - ℓ(w_J)} H̲_I ∑_{d} T_d`, `d` running over the
  minimal representatives of `W_I \ S_m` lying in `W_J`;
* `eq_sum_kappa`: the decomposition `φ(h) = ∑_d κ_J(h)_d φ(T_d)` for any linear `φ` with
  `φ(T_s h) = v² φ(h)` (`s ∈ J`), used for both `H̲_J H` and the weight spaces of tensor space.
-/

@[expose] public section

noncomputable section

namespace CatSW.SW

open Finset Function

variable {A : Type*} [CommRing A] (v : Aˣ) {m : ℕ}

local notation "Perm" => Equiv.Perm (Fin m)

/-! ## Multiplying `T`-expansions by `T_s` -/

section TExpansion

lemma mul_simpleSwap_lt_iff (y : Perm) (j : Fin (m - 1)) :
    (y * simpleSwap m j) (swapLo m j) < (y * simpleSwap m j) (swapHi m j) ↔
      ¬ y (swapLo m j) < y (swapHi m j) := by
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, simpleSwap_swapLo, simpleSwap_swapHi]
  constructor
  · exact fun h h' => lt_asymm h h'
  · intro h
    exact lt_of_le_of_ne (not_lt.1 h) (fun e => swapLo_ne_swapHi j (y.injective e.symm))

lemma simpleSwap_mul_inv_lt_iff (y : Perm) (j : Fin (m - 1)) :
    (simpleSwap m j * y)⁻¹ (swapLo m j) < (simpleSwap m j * y)⁻¹ (swapHi m j) ↔
      ¬ y⁻¹ (swapLo m j) < y⁻¹ (swapHi m j) := by
  rw [mul_inv_rev, simpleSwap_inv]
  exact mul_simpleSwap_lt_iff y⁻¹ j

/-- Right multiplication of a `T`-expansion by `T_s`. -/
theorem sum_mul_Tgen (f : Perm → A) (j : Fin (m - 1)) :
    (∑ w, f w • Tw v w) * Hecke.Tgen j =
      ∑ y, (if y (swapLo m j) < y (swapHi m j) then vpow v 2 * f (y * simpleSwap m j)
        else f (y * simpleSwap m j) + ((v : A) ^ 2 - 1) * f y) • Tw v y := by
  set s := simpleSwap m j
  let g : Perm → A := fun z =>
    if (z * s) (swapLo m j) < (z * s) (swapHi m j) then f (z * s) else vpow v 2 * f (z * s)
  let k : Perm → A := fun z =>
    if z (swapLo m j) < z (swapHi m j) then 0 else ((v : A) ^ 2 - 1) * f z
  have step : ∀ w, f w • (Tw v w * Hecke.Tgen j) = g (w * s) • Tw v (w * s) + k w • Tw v w := by
    intro w
    simp only [g, k, mul_simpleSwap_mul_simpleSwap, s]
    rw [Tw_mul_Tgen]
    split_ifs <;> simp [smul_add, smul_smul, mul_comm]
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc]
  rw [Finset.sum_congr rfl (fun w _ => step w), Finset.sum_add_distrib]
  rw [Fintype.sum_equiv (Equiv.mulRight s) (fun w => g (w * s) • Tw v (w * s))
    (fun z => g z • Tw v z) (fun _ => rfl), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_smul]
  congr 1
  simp only [g, k, s, mul_simpleSwap_lt_iff]
  split_ifs <;> ring

/-- Left multiplication of a `T`-expansion by `T_s`. -/
theorem Tgen_mul_sum (f : Perm → A) (j : Fin (m - 1)) :
    Hecke.Tgen j * (∑ w, f w • Tw v w) =
      ∑ y, (if y⁻¹ (swapLo m j) < y⁻¹ (swapHi m j) then vpow v 2 * f (simpleSwap m j * y)
        else f (simpleSwap m j * y) + ((v : A) ^ 2 - 1) * f y) • Tw v y := by
  set s := simpleSwap m j
  let g : Perm → A := fun z =>
    if (s * z)⁻¹ (swapLo m j) < (s * z)⁻¹ (swapHi m j) then f (s * z) else vpow v 2 * f (s * z)
  let k : Perm → A := fun z =>
    if z⁻¹ (swapLo m j) < z⁻¹ (swapHi m j) then 0 else ((v : A) ^ 2 - 1) * f z
  have step : ∀ w, f w • (Hecke.Tgen j * Tw v w) = g (s * w) • Tw v (s * w) + k w • Tw v w := by
    intro w
    simp only [g, k, simpleSwap_mul_simpleSwap_mul, s]
    rw [Tgen_mul_Tw]
    split_ifs <;> simp [smul_add, smul_smul, mul_comm]
  rw [Finset.mul_sum]
  simp only [mul_smul_comm]
  rw [Finset.sum_congr rfl (fun w _ => step w), Finset.sum_add_distrib]
  rw [Fintype.sum_equiv (Equiv.mulLeft s) (fun w => g (s * w) • Tw v (s * w))
    (fun z => g z • Tw v z) (fun _ => rfl), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← add_smul]
  congr 1
  simp only [g, k, s, simpleSwap_mul_inv_lt_iff]
  split_ifs <;> ring

/-- Coefficients in the `T`-basis are unique. -/
lemma coeff_eq_of_sum_eq {f g : Perm → A} (h : ∑ w, f w • Tw v w = ∑ w, g w • Tw v w) :
    f = g := by
  have hli := (TBasis v m).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (f - g) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, TBasis_apply, h, sub_self])
  funext w; exact sub_eq_zero.1 (this w)

lemma sum_repr_Tw (h : Hecke A v m) : ∑ w, (TBasis v m).repr h w • Tw v w = h := by
  have := (TBasis v m).sum_repr h
  simpa using this

end TExpansion

/-! ## The element `P_J = ∑_{w ∈ W_J} T_w` -/

section PJ

variable {J K : Set (Fin (m - 1))}

/-- `P_J = ∑_{w ∈ W_J} T_w`. -/
def PJ (J : Set (Fin (m - 1))) : Hecke A v m := ∑ w ∈ parabolic J, Tw v w

open Classical in
lemma PJ_eq_sum (J : Set (Fin (m - 1))) :
    PJ v J = ∑ w, (if w ∈ parabolic J then (1 : A) else 0) • Tw v w := by
  simp only [PJ, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]

/-- `P_J T_s = v² P_J` for `s ∈ J`. -/
theorem PJ_mul_Tgen {j : Fin (m - 1)} (hj : j ∈ J) :
    PJ v J * Hecke.Tgen j = vpow v 2 • PJ v J := by
  classical
  rw [PJ_eq_sum, sum_mul_Tgen, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_smul]
  congr 1
  simp only [mul_simpleSwap_mem_parabolic_iff hj]
  split_ifs <;> simp [vpow]

/-- `T_s P_J = v² P_J` for `s ∈ J`. -/
theorem Tgen_mul_PJ {j : Fin (m - 1)} (hj : j ∈ J) :
    Hecke.Tgen j * PJ v J = vpow v 2 • PJ v J := by
  classical
  rw [PJ_eq_sum, Tgen_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_smul]
  congr 1
  simp only [simpleSwap_mul_mem_parabolic_iff hj]
  split_ifs <;> simp [vpow]

/-- Induction principle along reduced words in `W_J`. -/
@[elab_as_elim]
theorem parabolic_induction {P : Perm → Prop} (h1 : P 1)
    (hstep : ∀ y j, j ∈ J → y (swapLo m j) < y (swapHi m j) → y ∈ parabolic J → P y →
      P (y * simpleSwap m j)) {y : Perm} (hy : y ∈ parabolic J) : P y := by
  induction hN : len y using Nat.strong_induction_on generalizing y with
  | _ N ih =>
  by_cases hy1 : y = 1
  · subst hy1; exact h1
  · obtain ⟨j, hjJ, hj⟩ := exists_descent_mem hy hy1
    have hy' : y * simpleSwap m j ∈ parabolic J := (mul_simpleSwap_mem_parabolic_iff hjJ).2 hy
    have hlen := len_mul_simpleSwap_of_gt hj
    have hasc : (y * simpleSwap m j) (swapLo m j) < (y * simpleSwap m j) (swapHi m j) := by
      simpa using hj
    have := hstep _ j hjJ hasc hy' (ih _ (by omega) hy' rfl)
    rwa [mul_simpleSwap_mul_simpleSwap] at this

lemma Tw_mul_simpleSwap_of_mem {y : Perm} {j : Fin (m - 1)}
    (hasc : y (swapLo m j) < y (swapHi m j)) :
    Tw v (y * simpleSwap m j) = Tw v y * Hecke.Tgen j ∧
      len (y * simpleSwap m j) = len y + 1 :=
  ⟨(Tw_mul_Tgen_of_lt v hasc).symm, len_mul_simpleSwap_of_lt hasc⟩

/-- `P_J T_y = v^{2ℓ(y)} P_J` for `y ∈ W_J`. -/
theorem PJ_mul_Tw {y : Perm} (hy : y ∈ parabolic J) :
    PJ v J * Tw v y = vpow v (2 * len y) • PJ v J := by
  refine parabolic_induction (by simp) (fun y j hj hasc _ ih => ?_) hy
  obtain ⟨e1, e2⟩ := Tw_mul_simpleSwap_of_mem v hasc
  rw [e1, ← mul_assoc, ih, smul_mul_assoc, PJ_mul_Tgen v hj, smul_smul, ← vpow_add, e2]
  congr 1

/-- `T_y P_J = v^{2ℓ(y)} P_J` for `y ∈ W_J`. -/
theorem Tw_mul_PJ {y : Perm} (hy : y ∈ parabolic J) :
    Tw v y * PJ v J = vpow v (2 * len y) • PJ v J := by
  refine parabolic_induction (by simp) (fun y j hj hasc _ ih => ?_) hy
  obtain ⟨e1, e2⟩ := Tw_mul_simpleSwap_of_mem v hasc
  rw [e1, mul_assoc, Tgen_mul_PJ v hj, mul_smul_comm, ih, smul_smul, ← vpow_add, e2]
  congr 1; push_cast; ring_nf

end PJ

/-! ## `H̲_J` and `π(J)` -/

section HJ

variable {J K : Set (Fin (m - 1))}

/-- **The element `H̲_J = ∑_{w ∈ W_J} v^{ℓ(w_J) - ℓ(w)} H_w`** (paper, §2.3.3). -/
@[irreducible] def HJ (J : Set (Fin (m - 1))) : Hecke A v m :=
  ∑ w ∈ parabolic J, vpow v ((len (longest J) : ℤ) - len w) • Hw v w

lemma HJ_def (J : Set (Fin (m - 1))) :
    HJ v J = ∑ w ∈ parabolic J, vpow v ((len (longest J) : ℤ) - len w) • Hw v w := by
  unfold HJ; rfl

/-- **The Poincaré-type polynomial `π(J) = ∑_{w ∈ W_J} v^{ℓ(w_J) - 2ℓ(w)}`.** -/
def piJ (J : Set (Fin (m - 1))) : A :=
  ∑ w ∈ parabolic J, vpow v ((len (longest J) : ℤ) - 2 * len w)

/-- `H_w T_{w_J} = v^{ℓ(w)} T_{w w_J}` for `w ∈ W_J`. -/
lemma Hw_mul_Tw_longest {w : Perm} (hw : w ∈ parabolic J) :
    Hw v w * Tw v (longest J) = vpow v (len w) • Tw v (w * longest J) := by
  have hl := len_mul_longest hw
  have e : Tw v (longest J) = Tw v w⁻¹ * Tw v (w * longest J) := by
    rw [Tw_mul_Tw, inv_mul_cancel_left]
    rw [inv_mul_cancel_left, len_inv]; omega
  rw [e, ← mul_assoc, Hw_mul_Tw_inv, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- **`H̲_J = v^{-ℓ(w_J)} ∑_{w ∈ W_J} T_w`** (the paper's expansion in the `T`-basis). -/
theorem HJ_eq_PJ (J : Set (Fin (m - 1))) :
    HJ v J = vpow v (-(len (longest J) : ℤ)) • PJ v J := by
  apply (isUnit_Tw v (longest J)).mul_left_injective
  simp only
  rw [smul_mul_assoc, PJ_mul_Tw v (longest_mem J), smul_smul, ← vpow_add, HJ_def, Finset.sum_mul]
  have e1 : ∀ w ∈ parabolic J, vpow v ((len (longest J) : ℤ) - len w) • Hw v w *
      Tw v (longest J) = vpow v (len (longest J)) • Tw v (w * longest J) := by
    intro w hw
    rw [smul_mul_assoc, Hw_mul_Tw_longest v hw, smul_smul, ← vpow_add]
    congr 1; ring_nf
  rw [Finset.sum_congr rfl e1, ← Finset.smul_sum]
  have e2 : ∑ w ∈ parabolic J, Tw v (w * longest J) = PJ v J := by
    refine Finset.sum_nbij' (· * longest J) (· * longest J) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw; exact mul_mem_parabolic hw (longest_mem J)
    · intro w hw; exact mul_mem_parabolic hw (longest_mem J)
    · intro w _; simp [mul_assoc]
    · intro w _; simp [mul_assoc]
  rw [e2]
  congr 1; ring_nf

/-- `T_s H̲_J = v² H̲_J` for `s ∈ J`. -/
lemma Tgen_mul_HJ {j : Fin (m - 1)} (hj : j ∈ J) :
    Hecke.Tgen j * HJ v J = vpow v 2 • HJ v J := by
  rw [HJ_eq_PJ, mul_smul_comm, Tgen_mul_PJ v hj, smul_comm]

/-- `H̲_J T_s = v² H̲_J` for `s ∈ J`. -/
lemma HJ_mul_Tgen {j : Fin (m - 1)} (hj : j ∈ J) :
    HJ v J * Hecke.Tgen j = vpow v 2 • HJ v J := by
  rw [HJ_eq_PJ, smul_mul_assoc, PJ_mul_Tgen v hj, smul_comm]

lemma gen_eq_Tgen (j : Fin (m - 1)) :
    Hecke.gen (v := v) j =
      ((v⁻¹ : Aˣ) : A) • (Hecke.Tgen j - algebraMap A _ ((v : A) ^ 2 - 1)) := by
  rw [Hecke.Tgen, add_sub_cancel_right, smul_smul, Units.inv_mul, one_smul]

/-- **`H_s H̲_J = v⁻¹ H̲_J`** for `s ∈ J`. -/
theorem gen_mul_HJ {j : Fin (m - 1)} (hj : j ∈ J) :
    Hecke.gen j * HJ v J = vpow v (-1) • HJ v J := by
  rw [gen_eq_Tgen, smul_mul_assoc, sub_mul, Tgen_mul_HJ v hj, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  match_scalars; vring v

/-- **`H̲_J H_s = v⁻¹ H̲_J`** for `s ∈ J`. -/
theorem HJ_mul_gen {j : Fin (m - 1)} (hj : j ∈ J) :
    HJ v J * Hecke.gen j = vpow v (-1) • HJ v J := by
  rw [gen_eq_Tgen, mul_smul_comm, mul_sub, HJ_mul_Tgen v hj, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one]
  match_scalars; vring v

/-- `H̲_K H_y = v^{-ℓ(y)} H̲_K` for `y ∈ W_K`. -/
theorem HJ_mul_Hw {y : Perm} (hy : y ∈ parabolic K) :
    HJ v K * Hw v y = vpow v (-(len y : ℤ)) • HJ v K := by
  refine parabolic_induction (by simp) (fun y j hj hasc _ ih => ?_) hy
  rw [← Hw_mul_gen_of_lt v hasc, ← mul_assoc, ih, smul_mul_assoc, HJ_mul_gen v hj, smul_smul,
    ← vpow_add, len_mul_simpleSwap_of_lt hasc]
  congr 1; push_cast; ring_nf

/-- `H_y H̲_K = v^{-ℓ(y)} H̲_K` for `y ∈ W_K`. -/
theorem Hw_mul_HJ {y : Perm} (hy : y ∈ parabolic K) :
    Hw v y * HJ v K = vpow v (-(len y : ℤ)) • HJ v K := by
  refine parabolic_induction (by simp) (fun y j hj hasc _ ih => ?_) hy
  rw [← Hw_mul_gen_of_lt v hasc, mul_assoc, gen_mul_HJ v hj, mul_smul_comm, ih, smul_smul,
    ← vpow_add, len_mul_simpleSwap_of_lt hasc]
  congr 1; push_cast; ring_nf

/-- **`H̲_K H̲_J = π(J) H̲_K`** for `J ⊆ K`. -/
theorem HJ_mul_HJ (hJK : J ⊆ K) : HJ v K * HJ v J = piJ v J • HJ v K := by
  rw [HJ_def v J,
    Finset.mul_sum, piJ, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mul_smul_comm, HJ_mul_Hw v (parabolic_mono hJK hw), smul_smul, ← vpow_add]
  congr 1; ring_nf

/-- **`H̲_J H̲_K = π(J) H̲_K`** for `J ⊆ K`. -/
theorem HJ_mul_HJ' (hJK : J ⊆ K) : HJ v J * HJ v K = piJ v J • HJ v K := by
  rw [HJ_def v J,
    Finset.sum_mul, piJ, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [smul_mul_assoc, Hw_mul_HJ v (parabolic_mono hJK hw), smul_smul, ← vpow_add]
  congr 1; ring_nf

/-- `H̲_J T_y = v^{2ℓ(y)} H̲_J` for `y ∈ W_J`. -/
lemma HJ_mul_Tw {y : Perm} (hy : y ∈ parabolic J) :
    HJ v J * Tw v y = vpow v (2 * len y) • HJ v J := by
  rw [HJ_eq_PJ, smul_mul_assoc, PJ_mul_Tw v hy, smul_comm]

/-- For `I ⊆ J`: `H̲_J = v^{ℓ(w_I) - ℓ(w_J)} H̲_I ∑_d T_d`, `d` over the minimal representatives
of `W_I \ S_m` lying in `W_J`. -/
theorem HJ_eq_HI_mul {I : Set (Fin (m - 1))} (hIJ : I ⊆ J) :
    HJ v J = vpow v ((len (longest I) : ℤ) - len (longest J)) •
      (HJ v I * ∑ d ∈ (minReps I).filter (· ∈ parabolic J), Tw v d) := by
  classical
  rw [HJ_eq_PJ, HJ_eq_PJ, smul_mul_assoc, smul_smul, ← vpow_add, PJ, PJ,
    sum_parabolic_eq_sum_minReps hIJ, Finset.mul_sum]
  have e : ∀ d ∈ (minReps I).filter (· ∈ parabolic J),
      ∑ x ∈ parabolic I, Tw v (x * d) = (∑ x ∈ parabolic I, Tw v x) * Tw v d := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => (Tw_mul_Tw v x d (len_mul_minReps hx hd.1)).symm
  rw [Finset.sum_congr rfl e]
  congr 1; ring_nf

end HJ

/-! ## The right ideal `H̲_J H` -/

section RightIdeal

variable {J : Set (Fin (m - 1))}

/-- **The right ideal `H̲_J H`** (as an `A`-submodule of `H`; it is stable under right
multiplication, `rightIdeal_mul_mem`). -/
def rightIdeal (J : Set (Fin (m - 1))) : Submodule A (Hecke A v m) :=
  LinearMap.range (LinearMap.mulLeft A (HJ v J))

lemma mem_rightIdeal {c : Hecke A v m} : c ∈ rightIdeal v J ↔ ∃ h, HJ v J * h = c := Iff.rfl

lemma rightIdeal_mul_mem {c : Hecke A v m} (hc : c ∈ rightIdeal v J) (h : Hecke A v m) :
    c * h ∈ rightIdeal v J := by
  obtain ⟨h', rfl⟩ := hc
  exact ⟨h' * h, by simp [mul_assoc]⟩

/-- The coefficients `κ_J(h)_d = ∑_{x ∈ W_J} v^{2ℓ(x)} c_{xd}(h)` (`c` = coordinates in the
`T`-basis). -/
def kappa (J : Set (Fin (m - 1))) : Hecke A v m →ₗ[A] (minReps J → A) where
  toFun h d := ∑ x ∈ parabolic J, vpow v (2 * len x) * (TBasis v m).repr h (x * d)
  map_add' h h' := by funext d; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c h := by funext d; simp [Finset.mul_sum, mul_left_comm]

/-- **Decomposition along `W_J \ S_m`.** If `φ` is linear with `φ(T_s h) = v² φ(h)` for `s ∈ J`,
then `φ(h) = ∑_d κ_J(h)_d φ(T_d)`. -/
theorem eq_sum_kappa {M : Type*} [AddCommGroup M] [Module A M] (φ : Hecke A v m →ₗ[A] M)
    (hφ : ∀ j ∈ J, ∀ h, φ (Hecke.Tgen j * h) = vpow v 2 • φ h) (h : Hecke A v m) :
    φ h = ∑ d : minReps J, kappa v J h d • φ (Tw v d) := by
  have hT : ∀ x ∈ parabolic J, ∀ h, φ (Tw v x * h) = vpow v (2 * len x) • φ h := by
    intro x hx
    refine parabolic_induction (by simp) (fun y j hj hasc _ ih => ?_) hx
    intro h
    obtain ⟨e1, e2⟩ := Tw_mul_simpleSwap_of_mem v hasc
    rw [e1, mul_assoc, ih, hφ j hj, smul_smul, ← vpow_add, e2]
    congr 1
  conv_lhs => rw [← sum_repr_Tw v h]
  rw [map_sum, sum_eq_sum_minReps J, ← Finset.sum_coe_sort (minReps J)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [kappa, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_smul, ← Tw_mul_Tw v x d (len_mul_minReps hx d.2), hT x hx, smul_smul, mul_comm]

/-- `H̲_J h = ∑_d κ_J(h)_d H̲_J T_d`. -/
theorem HJ_mul_eq (h : Hecke A v m) :
    HJ v J * h = ∑ d : minReps J, kappa v J h d • (HJ v J * Tw v d) :=
  eq_sum_kappa v (LinearMap.mulLeft A (HJ v J))
    (fun j hj h => by simp only [LinearMap.mulLeft_apply, ← mul_assoc, HJ_mul_Tgen v hj,
      smul_mul_assoc]) h

lemma HJ_mul_Tw_mem (d : Perm) : HJ v J * Tw v d ∈ rightIdeal v J := ⟨Tw v d, rfl⟩

/-- The family `d ↦ H̲_J T_d`. -/
def rightIdealFamily (J : Set (Fin (m - 1))) : minReps J → rightIdeal v J :=
  fun d => ⟨HJ v J * Tw v d.1, HJ_mul_Tw_mem v (J := J) d.1⟩

theorem linearIndependent_rightIdealFamily :
    LinearIndependent A (fun d : minReps J => HJ v J * Tw v d) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  -- expand in the `T`-basis
  let g : Perm → A := fun w => if hw : minRep J w ∈ minReps J then a ⟨_, hw⟩ else 0
  have hg : ∀ x ∈ parabolic J, ∀ d : minReps J, g (x * d) = a d := by
    intro x hx d
    simp only [g, minRep_mul hx d.2, d.2, ↓reduceDIte]
  have e : ∑ d : minReps J, a d • (HJ v J * Tw v d) =
      vpow v (-(len (longest J) : ℤ)) • ∑ w, g w • Tw v w := by
    rw [sum_eq_sum_minReps J, ← Finset.sum_coe_sort (minReps J), Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [HJ_eq_PJ, smul_mul_assoc, PJ, Finset.sum_mul, Finset.smul_sum, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hg x hx d, Tw_mul_Tw v x d (len_mul_minReps hx d.2), smul_comm]
  rw [e] at ha
  have ha' : ∑ w, g w • Tw v w = ∑ w, (0 : A) • Tw v w := by
    have := congrArg (fun z => vpow v (len (longest J) : ℤ) • z) ha
    simp only [smul_smul, ← vpow_add, smul_zero] at this
    simpa using this
  have := coeff_eq_of_sum_eq v ha'
  intro d
  have h1 := congrFun this d
  simpa [g, minRep_of_mem d.2, d.2] using h1

lemma span_rightIdealFamily :
    Submodule.span A (Set.range (fun d : minReps J => HJ v J * Tw v d)) = rightIdeal v J := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact HJ_mul_Tw_mem v (J := J) d.1
  · rintro _ ⟨h, rfl⟩
    rw [LinearMap.mulLeft_apply, HJ_mul_eq]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)

/-- **The basis `{H̲_J T_d}` of `H̲_J H`**, `d` running over the minimal length representatives of
`W_J \ S_m`. -/
def rightIdealBasis (J : Set (Fin (m - 1))) : Module.Basis (minReps J) A (rightIdeal v J) :=
  (Module.Basis.span (linearIndependent_rightIdealFamily v (J := J))).map
    (LinearEquiv.ofEq _ _ (span_rightIdealFamily v))

lemma rightIdealBasis_apply (d : minReps J) :
    (rightIdealBasis v J d : Hecke A v m) = HJ v J * Tw v d := by
  simp [rightIdealBasis, Module.Basis.span_apply]

/-- **(HJ): `H̲_J H = {c ∈ H | H_s c = v⁻¹ c for all s ∈ J}`.** -/
theorem mem_rightIdeal_iff (c : Hecke A v m) :
    c ∈ rightIdeal v J ↔ ∀ j ∈ J, Hecke.gen j * c = vpow v (-1) • c := by
  constructor
  · rintro ⟨h, rfl⟩ j hj
    simp only [LinearMap.mulLeft_apply]
    rw [← mul_assoc, gen_mul_HJ v hj, smul_mul_assoc]
  · intro hc
    -- `T_s c = v² c`
    have hT : ∀ j ∈ J, Hecke.Tgen j * c = vpow v 2 • c := by
      intro j hj
      rw [Hecke.Tgen, add_mul, smul_mul_assoc, hc j hj, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_smul, ← add_smul]
      congr 1
      rw [vpow_neg_one]
      simp only [vpow, zpow_ofNat, Units.val_pow_eq_pow_val]
      linear_combination (Units.mul_inv v)
    set f := (TBasis v m).repr c
    have hcf : c = ∑ w, f w • Tw v w := (sum_repr_Tw v c).symm
    -- the coefficients are constant on left `s`-orbits
    have hs : ∀ j ∈ J, ∀ y, f (simpleSwap m j * y) = f y := by
      intro j hj
      have h1 := hT j hj
      rw [hcf, Tgen_mul_sum, Finset.smul_sum] at h1
      simp only [smul_smul] at h1
      have h2 := coeff_eq_of_sum_eq v h1
      intro y
      have h3 := congrFun h2 y
      have hv2 : IsUnit (vpow v 2) := Units.isUnit _
      split_ifs at h3
      · exact hv2.mul_left_cancel h3
      · simp only [vpow, zpow_ofNat, Units.val_pow_eq_pow_val] at h3
        linear_combination h3
    have hW : ∀ x ∈ parabolic J, ∀ y, f (x * y) = f y := by
      intro x hx
      refine parabolic_induction (by simp) (fun x j hj _ _ ih => ?_) hx
      intro y; rw [mul_assoc, ih, hs j hj]
    refine ⟨vpow v (len (longest J) : ℤ) • ∑ d ∈ minReps J, f d • Tw v d, ?_⟩
    rw [LinearMap.mulLeft_apply, mul_smul_comm, HJ_eq_PJ, smul_mul_assoc, smul_smul, ← vpow_add,
      add_neg_cancel, vpow_zero, one_smul, hcf, sum_eq_sum_minReps J, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_smul_comm, PJ, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hW x hx, Tw_mul_Tw v x d (len_mul_minReps hx hd)]

end RightIdeal

end CatSW.SW

end

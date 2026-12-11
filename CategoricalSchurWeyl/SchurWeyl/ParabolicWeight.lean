/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.SchurWeyl.Parabolic
public import CategoricalSchurWeyl.Soergel.WeakComp

/-!
# Weight spaces of tensor space as right ideals `H̲_J H` (paper, proof of Theorem 7.5)

Let `μ ∈ WC_{n+1}(m)` (`μ : WeakComp n m`), `J = L(μ)` and `t_μ = (1^{μ_1}, 2^{μ_2}, …)`
(`tOf μ.1`).  Over any commutative ring `A` with a unit `v`:

* `sameBlock_L_iff_tOf`: the `L(μ)`-blocks are the fibres of `t_μ`;
* `rho_Tgen_u_tOf`, `rho_gen_u_tOf`: **`u_{t_μ} H_s = v⁻¹ u_{t_μ}`** (equivalently
  `u_{t_μ} T_s = v² u_{t_μ}`) for `s ∈ J`;
* `rho_Tw_u_of_inc`: `u_t T_d = v^{ℓ(d)} u_{t d}` whenever every inversion of `d` interchanges two
  entries of `t` in increasing order; `rho_Tw_u_tOf`: **`u_{t_μ} T_d = v^{ℓ(d)} u_{t_μ d}`** for `d`
  a minimal representative of `W_J \ S_m`;
* `weightSpace μ` (the weight space `V_μ`, the image of `1_μ`), `range_orbitMap_tOf`:
  `u_{t_μ} H = V_μ`;
* **`theta μ : H̲_J H ≃ₗ[A] V_μ`** with `theta_HJ_mul : θ_μ(H̲_J h) = u_{t_μ} h`
  (hence right `H`-linear, `theta_mul`), and uniqueness `theta_unique`.
-/

@[expose] public section

noncomputable section

namespace CatSW.SW

open Finset Function

variable {A : Type*} [CommRing A] (v : Aˣ) {n m : ℕ}

local notation "Perm" => Equiv.Perm (Fin m)

/-! ## `t_μ` and the blocks of `L(μ)` -/

section Blocks

lemma psum_eq_partialSum (μ : WeakComp n m) (l : Fin (n + 1)) :
    psum μ.1 l = WeakComp.partialSum μ l.castSucc := by
  simp only [psum, WeakComp.partialSum, WeakComp.partialSumNat, Fin.val_castSucc]
  congr 1

lemma tOf_eq_iff' (μ : WeakComp n m) (a : Fin m) (l : Fin (n + 1)) :
    tOf (m := m) μ.1 a = l ↔
      WeakComp.partialSum μ l.castSucc ≤ a ∧ (a : ℕ) < WeakComp.partialSum μ l.succ := by
  rw [tOf_eq_iff μ.2, psum_eq_partialSum, WeakComp.partialSum_succ]

/-- **The `L(μ)`-blocks are the fibres of `t_μ`.** -/
theorem sameBlock_L_iff_tOf (μ : WeakComp n m) (a b : Fin m) :
    SameBlock (WeakComp.L μ) a b ↔ tOf (m := m) μ.1 a = tOf μ.1 b := by
  rw [WeakComp.sameBlock_L_iff_interval]
  constructor
  · rintro ⟨l, h1, h2, h3, h4⟩
    rw [(tOf_eq_iff' μ a l).2 ⟨h1, h2⟩, (tOf_eq_iff' μ b l).2 ⟨h3, h4⟩]
  · intro h
    have ha := (tOf_eq_iff' μ a (tOf μ.1 a)).1 rfl
    have hb := (tOf_eq_iff' μ b (tOf μ.1 a)).1 h.symm
    exact ⟨_, ha.1, ha.2, hb.1, hb.2⟩

lemma tOf_lt_of_not_sameBlock (μ : WeakComp n m) {a b : Fin m} (hab : a < b)
    (h : ¬ SameBlock (WeakComp.L μ) a b) : tOf (m := m) μ.1 a < tOf μ.1 b :=
  lt_of_le_of_ne (tOf_mono μ.1 hab.le) (fun e => h ((sameBlock_L_iff_tOf μ a b).2 e))

end Blocks

/-! ## The action of `T_w` on `u_{t_μ}` -/

section Action

/-- `u_{t_μ} T_s = v² u_{t_μ}` for `s ∈ L(μ)`. -/
theorem rho_Tgen_u_tOf (μ : WeakComp n m) {j : Fin (m - 1)} (hj : j ∈ WeakComp.L μ) :
    rho v (MulOpposite.op (Hecke.Tgen j)) (u (tOf μ.1) : Tensor A n m) =
      vpow v 2 • u (tOf μ.1) := by
  have he : tOf (m := m) μ.1 (swapLo m j) = tOf μ.1 (swapHi m j) :=
    (sameBlock_L_iff_tOf μ _ _).1 (sameBlock_swapLo_swapHi_of_mem hj)
  rw [rho_Tgen_u, he]
  simp

/-- **`u_{t_μ} H_s = v⁻¹ u_{t_μ}`** for `s ∈ L(μ)`. -/
theorem rho_gen_u_tOf (μ : WeakComp n m) {j : Fin (m - 1)} (hj : j ∈ WeakComp.L μ) :
    rho v (MulOpposite.op (Hecke.gen j)) (u (tOf μ.1) : Tensor A n m) =
      vpow v (-1) • u (tOf μ.1) := by
  have he : tOf (m := m) μ.1 (swapLo m j) = tOf μ.1 (swapHi m j) :=
    (sameBlock_L_iff_tOf μ _ _).1 (sameBlock_swapLo_swapHi_of_mem hj)
  rw [rho_gen, hOp_u]
  show (if tOf μ.1 (swapHi m j) < tOf μ.1 (swapLo m j) then _ else
    if tOf μ.1 (swapLo m j) < tOf μ.1 (swapHi m j) then _ else _) = _
  rw [he]
  simp

/-- `u_t T_d = v^{ℓ(d)} u_{t d}` if every inversion of `d` interchanges two entries of `t` in
increasing order. -/
theorem rho_Tw_u_of_inc (t : Fin m → Fin (n + 1)) (d : Perm)
    (hd : ∀ a b, a < b → d b < d a → t (d b) < t (d a)) :
    rho v (MulOpposite.op (Tw v d)) (u t : Tensor A n m) = vpow v (len d) • u (t ∘ ⇑d) := by
  induction hN : len d using Nat.strong_induction_on generalizing d with
  | _ N ih =>
  by_cases hd1 : d = 1
  · subst hd1; rw [← hN]; simp
  · obtain ⟨j, hj⟩ := exists_descent hd1
    set d' := d * simpleSwap m j
    have hlen : len d' + 1 = len d := len_mul_simpleSwap_of_gt hj
    have hde : d = d' * simpleSwap m j := (mul_simpleSwap_mul_simpleSwap d j).symm
    have hasc : d' (swapLo m j) < d' (swapHi m j) := by simpa [d'] using hj
    have hd' : ∀ a b, a < b → d' b < d' a → t (d' b) < t (d' a) := by
      intro a b hab h
      have h1 : ¬ (a = swapLo m j ∧ b = swapHi m j) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm h hasc
      have h2 : ¬ (a = swapHi m j ∧ b = swapLo m j) := by
        rintro ⟨rfl, rfl⟩; exact lt_asymm hab (swapLo_lt_swapHi j)
      exact hd _ _ ((simpleSwap_lt_simpleSwap_iff j h1 h2).2 hab) h
    have hinc : (t ∘ ⇑d') (swapLo m j) < (t ∘ ⇑d') (swapHi m j) := by
      simp only [Function.comp_apply, d', Equiv.Perm.coe_mul, simpleSwap_swapLo,
        simpleSwap_swapHi]
      exact hd _ _ (swapLo_lt_swapHi j) hj
    rw [hde, ← Tw_mul_Tgen_of_lt v hasc, rho_op_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
      ih _ (by omega) d' hd' rfl, map_smul, rho_Tgen_u]
    simp only [hinc, ↓reduceIte]
    rw [smul_smul, ← hN, ← hlen, comp_mul_simpleSwap]
    congr 1
    push_cast
    rw [vpow_add, vpow_one]

/-- **`u_{t_μ} T_d = v^{ℓ(d)} u_{t_μ d}`** for `d` a minimal representative of `W_{L(μ)} \ S_m`. -/
theorem rho_Tw_u_tOf (μ : WeakComp n m) {d : Perm} (hd : d ∈ minReps (WeakComp.L μ)) :
    rho v (MulOpposite.op (Tw v d)) (u (tOf μ.1) : Tensor A n m) =
      vpow v (len d) • u (tOf μ.1 ∘ ⇑d) := by
  refine rho_Tw_u_of_inc v _ d fun a b hab h => ?_
  apply tOf_lt_of_not_sameBlock μ h
  intro hs
  have := lt_of_sameBlock (⇑d⁻¹) (mem_minReps.1 hd) h hs
  simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
  exact lt_asymm hab this

/-- `t_μ d` determines `d ∈ W_J \ S_m`. -/
lemma tOf_comp_injective (μ : WeakComp n m) {d d' : Perm} (hd : d ∈ minReps (WeakComp.L μ))
    (hd' : d' ∈ minReps (WeakComp.L μ)) (h : tOf (m := m) μ.1 ∘ ⇑d = tOf μ.1 ∘ ⇑d') :
    d = d' := by
  set y := d' * d⁻¹
  have hy : y ∈ parabolic (WeakComp.L μ) := by
    refine mem_parabolic.2 fun x => (sameBlock_L_iff_tOf μ _ _).2 ?_
    have := congrFun h (d⁻¹ x)
    simp only [Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    simpa [y] using this
  have e : y * d = 1 * d' := by simp [y]
  exact (parabolic_mul_minReps_inj hy one_mem_parabolic hd hd' e).2

end Action

/-! ## Weight spaces -/

section WeightSpace

/-- The weight space `V_μ` of tensor space: the image of the projection `1_μ`. -/
def weightSpace (μ : Fin (n + 1) → ℕ) : Submodule A (Tensor A n m) :=
  LinearMap.range (proj μ)

lemma mem_weightSpace_iff {μ : Fin (n + 1) → ℕ} (x : Tensor A n m) :
    x ∈ weightSpace μ ↔ proj μ x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    have := LinearMap.congr_fun (proj_comp_proj (A := A) (m := m) μ μ) y
    simpa using this
  · intro h; exact ⟨x, h⟩

/-- `u_s H = V_{content s}` for `s` weakly increasing. -/
theorem range_orbitMap_monotone {s : Fin m → Fin (n + 1)} (hs : Monotone s) :
    LinearMap.range (orbitMap v (u s : Tensor A n m)) = weightSpace (content s) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    rw [mem_weightSpace_iff, orbitMap_apply, ← comm_apply (((mem_udotCentralizer_iff _).1
      (rho_mem_udotCentralizer v (MulOpposite.op y))).1 (content s))]
    congr 1
    simp [proj_u]
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single t a =>
      have e : (Finsupp.single t a : Tensor A n m) = a • u t := by simp [u]
      rw [e, map_smul, proj_u]
      refine Submodule.smul_mem _ a ?_
      split_ifs with ht
      · exact mem_range_orbitMap v hs t ht
      · exact Submodule.zero_mem _

lemma range_orbitMap_tOf (μ : WeakComp n m) :
    LinearMap.range (orbitMap v (u (tOf μ.1) : Tensor A n m)) = weightSpace μ.1 := by
  rw [range_orbitMap_monotone v (tOf_mono μ.1), content_tOf μ.2]

end WeightSpace

/-! ## The isomorphism `θ_μ : H̲_J H ≃ V_μ` -/

section Theta

variable (μ : WeakComp n m)

/-- `d ↦ u_{t_μ} T_d` extended linearly. -/
def gammaMap : (minReps (WeakComp.L μ) → A) →ₗ[A] Tensor A n m :=
  Fintype.linearCombination A fun d => orbitMap v (u (tOf μ.1)) (Tw v d.1)

lemma gammaMap_apply (a : minReps (WeakComp.L μ) → A) :
    gammaMap v μ a = ∑ d, a d • vpow v (len d.1) • (u (tOf μ.1 ∘ ⇑d.1) : Tensor A n m) := by
  simp only [gammaMap, Fintype.linearCombination_apply, orbitMap_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [rho_Tw_u_tOf v μ d.2]

lemma gammaMap_injective : Injective (gammaMap (A := A) v μ) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  funext d
  have h := congrArg (fun x : Tensor A n m => x (tOf μ.1 ∘ ⇑d.1)) ha
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h
  rw [gammaMap_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single d] at h
  · simp only [Finsupp.smul_apply, u, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
    have := congrArg (· * vpow v (-(len d.1 : ℤ))) h
    rw [mul_assoc, ← vpow_add, add_neg_cancel, vpow_zero, mul_one, zero_mul] at this
    exact this
  · intro d' _ hne
    have hne' : tOf μ.1 ∘ ⇑d'.1 ≠ tOf μ.1 ∘ ⇑d.1 := fun e =>
      hne (Subtype.ext (tOf_comp_injective μ d'.2 d.2 e))
    simp [u, hne']
  · simp

/-- `u_{t_μ} h = ∑_d κ_J(h)_d u_{t_μ} T_d`. -/
lemma orbitMap_tOf_eq (h : Hecke A v m) :
    orbitMap v (u (tOf μ.1) : Tensor A n m) h = gammaMap v μ (kappa v (WeakComp.L μ) h) := by
  rw [eq_sum_kappa v (orbitMap v (u (tOf μ.1) : Tensor A n m)) (fun j hj h => by
    rw [orbitMap_mul, orbitMap_apply, rho_Tgen_u_tOf v μ hj, map_smul, orbitMap_apply]) h]
  simp [gammaMap, Fintype.linearCombination_apply]

lemma range_gammaMap : LinearMap.range (gammaMap (A := A) v μ) = weightSpace (m := m) μ.1 := by
  rw [← range_orbitMap_tOf v μ]
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    simp only [gammaMap, Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ ⟨_, rfl⟩
  · rintro _ ⟨h, rfl⟩
    rw [orbitMap_tOf_eq]
    exact ⟨_, rfl⟩

/-- **The isomorphism `θ_μ : H̲_J H ≃ V_μ`** (`J = L(μ)`), `H̲_J h ↦ u_{t_μ} h`. -/
def theta : rightIdeal v (WeakComp.L μ) ≃ₗ[A] weightSpace (A := A) (m := m) μ.1 :=
  (rightIdealBasis v (WeakComp.L μ)).equivFun.trans
    ((LinearEquiv.ofInjective _ (gammaMap_injective v μ)).trans
      (LinearEquiv.ofEq _ _ (range_gammaMap v μ)))

lemma theta_apply (x : rightIdeal v (WeakComp.L μ)) :
    (theta v μ x : Tensor A n m) = gammaMap v μ ((rightIdealBasis v (WeakComp.L μ)).equivFun x) :=
  rfl

lemma equivFun_HJ_mul (h : Hecke A v m) :
    (rightIdealBasis v (WeakComp.L μ)).equivFun ⟨HJ v (WeakComp.L μ) * h, ⟨h, rfl⟩⟩ =
      kappa v (WeakComp.L μ) h := by
  apply (rightIdealBasis v (WeakComp.L μ)).equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul, rightIdealBasis_apply]
  exact HJ_mul_eq v h

/-- **`θ_μ(H̲_J h) = u_{t_μ} h`.** -/
theorem theta_HJ_mul (h : Hecke A v m) :
    (theta v μ ⟨HJ v (WeakComp.L μ) * h, ⟨h, rfl⟩⟩ : Tensor A n m) =
      rho v (MulOpposite.op h) (u (tOf μ.1)) := by
  rw [theta_apply, equivFun_HJ_mul, ← orbitMap_tOf_eq, orbitMap_apply]

/-- `θ_μ(H̲_J) = u_{t_μ}`. -/
theorem theta_HJ :
    (theta v μ ⟨HJ v (WeakComp.L μ), ⟨1, mul_one _⟩⟩ : Tensor A n m) = u (tOf μ.1) := by
  have := theta_HJ_mul v μ 1
  simp only [mul_one, MulOpposite.op_one, map_one, one_apply_eq_self] at this
  exact this

/-- **`θ_μ` is right `H`-linear**: `θ_μ(x h) = θ_μ(x) h`. -/
theorem theta_mul (x : rightIdeal v (WeakComp.L μ)) (h : Hecke A v m) :
    (theta v μ ⟨x * h, rightIdeal_mul_mem v x.2 h⟩ : Tensor A n m) =
      rho v (MulOpposite.op h) (theta v μ x) := by
  obtain ⟨x, ⟨h', rfl⟩⟩ := x
  have e : (⟨LinearMap.mulLeft A (HJ v (WeakComp.L μ)) h' * h,
      rightIdeal_mul_mem v ⟨h', rfl⟩ h⟩ : rightIdeal v (WeakComp.L μ)) =
      ⟨HJ v (WeakComp.L μ) * (h' * h), ⟨h' * h, rfl⟩⟩ := by
    apply Subtype.ext; simp [mul_assoc]
  rw [e, theta_HJ_mul]
  have e2 : (⟨LinearMap.mulLeft A (HJ v (WeakComp.L μ)) h', ⟨h', rfl⟩⟩ :
      rightIdeal v (WeakComp.L μ)) = ⟨HJ v (WeakComp.L μ) * h', ⟨h', rfl⟩⟩ := rfl
  rw [e2, theta_HJ_mul, rho_op_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]

/-- **Uniqueness**: a right `H`-linear map `H̲_J H → V^{⊗ m}` sending `H̲_J` to `u_{t_μ}` is `θ_μ`. -/
theorem theta_unique (f : rightIdeal v (WeakComp.L μ) →ₗ[A] Tensor A n m)
    (hf : ∀ (x : rightIdeal v (WeakComp.L μ)) (h : Hecke A v m),
      f ⟨x * h, rightIdeal_mul_mem v x.2 h⟩ = rho v (MulOpposite.op h) (f x))
    (h1 : f ⟨HJ v (WeakComp.L μ), ⟨1, mul_one _⟩⟩ = u (tOf μ.1)) :
    ∀ x, f x = theta v μ x := by
  rintro ⟨_, ⟨h, rfl⟩⟩
  have e : (⟨LinearMap.mulLeft A (HJ v (WeakComp.L μ)) h, ⟨h, rfl⟩⟩ :
      rightIdeal v (WeakComp.L μ)) =
      ⟨(⟨HJ v (WeakComp.L μ), ⟨1, mul_one _⟩⟩ : rightIdeal v (WeakComp.L μ)) * h,
        rightIdeal_mul_mem v ⟨1, mul_one _⟩ h⟩ := rfl
  rw [e, hf, h1]
  have e' : (⟨(⟨HJ v (WeakComp.L μ), ⟨1, mul_one _⟩⟩ : rightIdeal v (WeakComp.L μ)) * h,
      rightIdeal_mul_mem v ⟨1, mul_one _⟩ h⟩ : rightIdeal v (WeakComp.L μ)) =
      ⟨HJ v (WeakComp.L μ) * h, ⟨h, rfl⟩⟩ := rfl
  rw [e', theta_HJ_mul]

/-- `θ_μ(H̲_J T_d) = u_{t_μ} T_d = v^{ℓ(d)} u_{t_μ d}`. -/
theorem theta_rightIdealBasis (d : minReps (WeakComp.L μ)) :
    (theta v μ (rightIdealBasis v (WeakComp.L μ) d) : Tensor A n m) =
      vpow v (len d.1) • u (tOf μ.1 ∘ ⇑d.1) := by
  have e : rightIdealBasis v (WeakComp.L μ) d =
      ⟨HJ v (WeakComp.L μ) * Tw v d.1, ⟨Tw v d.1, rfl⟩⟩ :=
    Subtype.ext (rightIdealBasis_apply v d)
  rw [e, theta_HJ_mul, rho_Tw_u_tOf v μ d.2]

end Theta

end CatSW.SW

end

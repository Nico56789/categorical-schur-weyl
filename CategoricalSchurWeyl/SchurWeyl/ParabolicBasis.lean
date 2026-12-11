/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.SchurWeyl.HeckeBasis
public import CategoricalSchurWeyl.SchurWeyl.ParabolicLength

/-!
# The standard bases `{H_w}` and `{T_w}` of the Hecke algebra (paper, §2.3.3)

Let `A` be a commutative ring, `v ∈ Aˣ`.  We construct, for `w ∈ S_m`:

* `Tw v w` (the paper's `T_w`), characterized through the faithful right action of the Hecke
  algebra on the weight space `(1, …, 1)` of `V^{⊗ m}` with `n + 1 = m` colours
  (`orbitMap_injective`): `u₀ · T_w = v^{ℓ(w)} u_{t₀ w}` (`regMap_Tw`), where
  `u₀ = u_1 ⊗ ⋯ ⊗ u_m`.  Multiplication rules: `Tw_mul_Tgen_of_lt` (`T_w T_s = T_{ws}` if
  `ℓ(ws) > ℓ(w)`), `Tw_mul_Tgen_of_gt` (`T_w T_s = v² T_{ws} + (v² - 1) T_w` otherwise),
  `Tw_mul_Tw` (`T_x T_y = T_{xy}` if `ℓ(xy) = ℓ(x) + ℓ(y)`), `Tw_simpleSwap` (`T_s = v H_s + v² - 1`),
  and the left versions.
* `Hw v w` (the paper's `H_w`), defined by `H_w = v^{ℓ(w)} (T_{w⁻¹})⁻¹`; equivalently
  (`Tw_mul_Hw_inv`, `Hw_inv_mul_Tw`) **`T_w = v^{ℓ(w)} (H_{w⁻¹})⁻¹`**, the paper's definition of `T_w`.
  Rules: `Hw_simpleSwap` (`H_{s_j} = Hecke.gen j`), `Hw_mul_gen_of_lt`
  (`H_w H_s = H_{ws}` if `ℓ(ws) > ℓ(w)`), `Hw_mul_gen_of_gt` (quadratic rule otherwise),
  `Hw_mul_Hw`, `Hw_list_prod` (**`H_w = H_s H_t ⋯ H_u` for any reduced expression**).
* `HBasis v m`, `TBasis v m`: both families are bases of the Hecke algebra.
-/

@[expose] public section

noncomputable section

namespace CatSW.SW

open Finset Function

variable {A : Type*} [CommRing A] (v : Aˣ) {m : ℕ}

local notation "Perm" => Equiv.Perm (Fin m)

/-! ## The action of `T_s` on tensor space -/

section TgenAction

variable {n : ℕ}

lemma rho_Tgen (j : Fin (m - 1)) :
    rho (n := n) v (MulOpposite.op (Hecke.Tgen j)) =
      (v : A) • hOp v j + algebraMap A _ ((v : A) ^ 2 - 1) := by
  rw [Hecke.Tgen, MulOpposite.op_add, map_add, MulOpposite.op_smul, map_smul, rho_gen,
    ← MulOpposite.algebraMap_apply, AlgHom.commutes]

/-- The right action of `T_s` on `u_t`: `u_t T_s = v u_{t s}` if `t_j < t_{j+1}`,
`v u_{ts} + (v² - 1) u_t` if `t_j > t_{j+1}`, and `v² u_t` if `t_j = t_{j+1}`. -/
theorem rho_Tgen_u (j : Fin (m - 1)) (t : Fin m → Fin (n + 1)) :
    rho v (MulOpposite.op (Hecke.Tgen j)) (u t : Tensor A n m) =
      if t (swapLo m j) < t (swapHi m j) then (v : A) • u (t ∘ ⇑(simpleSwap m j))
      else if t (swapHi m j) < t (swapLo m j) then
        (v : A) • u (t ∘ ⇑(simpleSwap m j)) + ((v : A) ^ 2 - 1) • u t
      else vpow v 2 • u t := by
  rw [rho_Tgen, LinearMap.add_apply, LinearMap.smul_apply, hOp_u, Module.algebraMap_end_apply]
  show (v : A) • (if t (swapHi m j) < t (swapLo m j) then u (t ∘ ⇑(simpleSwap m j))
      else if t (swapLo m j) < t (swapHi m j) then u (t ∘ ⇑(simpleSwap m j)) + (((v⁻¹ : Aˣ) : A) - v) • u t
      else ((v⁻¹ : Aˣ) : A) • u t) + ((v : A) ^ 2 - 1) • u t = _
  rcases lt_trichotomy (t (swapLo m j)) (t (swapHi m j)) with h | h | h
  · simp only [h, not_lt_of_gt h, ↓reduceIte, smul_add, smul_smul]
    rw [add_assoc, ← add_smul]
    have : (v : A) * (((v⁻¹ : Aˣ) : A) - v) + ((v : A) ^ 2 - 1) = 0 := by
      rw [mul_sub, Units.mul_inv]; ring
    rw [this, zero_smul, add_zero]
  · simp only [h, lt_irrefl, ↓reduceIte, smul_smul, ← add_smul]
    congr 1
    rw [mul_comm, Units.inv_mul]
    simp [vpow]
  · simp only [h, not_lt_of_gt h, ↓reduceIte]

end TgenAction

/-! ## The regular representation and the elements `T_w` -/

section Tw

lemma le_pred_add_one (m : ℕ) : m ≤ m - 1 + 1 := by omega

/-- The multi-index `t₀ = (1, …, m)` with `n + 1 = m` colours. -/
abbrev tReg (m : ℕ) : Fin m → Fin (m - 1 + 1) := tId (le_pred_add_one m)

/-- The faithful orbit map `h ↦ u₀ · h` onto the weight space `(1, …, 1)` of `V^{⊗ m}`,
`n + 1 = m`. -/
abbrev regMap (v : Aˣ) (m : ℕ) : Hecke A v m →ₗ[A] Tensor A (m - 1) m :=
  orbitMap (n := m - 1) v (uId (le_pred_add_one m))

lemma regMap_injective : Injective (regMap v m) := orbitMap_injective v _

lemma tReg_lt_iff (a b : Fin m) : tReg m a < tReg m b ↔ a < b := by
  simp only [Fin.lt_def, tReg, tId, Fin.val_castLE]

lemma u_tReg_mem_range (w : Perm) :
    (u (tReg m ∘ ⇑w) : Tensor A (m - 1) m) ∈ LinearMap.range (regMap v m) :=
  mem_range_orbitMap v (tId_monotone _) _ (content_comp_perm _ _)

/-- `H ≅ u₀ · H`. -/
def regEquiv : Hecke A v m ≃ₗ[A] LinearMap.range (regMap v m) :=
  LinearEquiv.ofInjective _ (regMap_injective v)

/-- **The element `T_w`**, normalized by `u₀ · T_w = v^{ℓ(w)} u_{t₀ w}` (see `regMap_Tw`; that this
is the paper's `T_w = v^{ℓ(w)} (H_{w⁻¹})⁻¹` is `Tw_mul_Hw_inv`). -/
def Tw (w : Perm) : Hecke A v m :=
  vpow v (len w) • (regEquiv v).symm ⟨u (tReg m ∘ ⇑w), u_tReg_mem_range v w⟩

theorem regMap_Tw (w : Perm) :
    regMap v m (Tw v w) = vpow v (len w) • (u (tReg m ∘ ⇑w) : Tensor A (m - 1) m) := by
  rw [Tw, map_smul]
  congr 1
  have := LinearEquiv.ofInjective_apply (regMap v m) (h := regMap_injective v)
    ((regEquiv v).symm ⟨u (tReg m ∘ ⇑w), u_tReg_mem_range v w⟩)
  rw [← this]
  show (((regEquiv v) ((regEquiv v).symm _) : LinearMap.range (regMap v m)) :
    Tensor A (m - 1) m) = _
  rw [LinearEquiv.apply_symm_apply]

@[simp] theorem Tw_one : Tw v (1 : Perm) = 1 := by
  apply regMap_injective v
  rw [regMap_Tw, regMap, orbitMap_one, len_one]
  simp [uId]

lemma comp_mul_simpleSwap {α : Type*} (t : Fin m → α) (w : Perm) (j : Fin (m - 1)) :
    t ∘ ⇑(w * simpleSwap m j) = (t ∘ ⇑w) ∘ ⇑(simpleSwap m j) := rfl

/-- `T_w T_s = T_{ws}` if `ℓ(ws) > ℓ(w)`. -/
theorem Tw_mul_Tgen_of_lt {w : Perm} {j : Fin (m - 1)} (h : w (swapLo m j) < w (swapHi m j)) :
    Tw v w * Hecke.Tgen j = Tw v (w * simpleSwap m j) := by
  apply regMap_injective v
  rw [regMap, orbitMap_mul, ← regMap, regMap_Tw, map_smul, rho_Tgen_u, regMap_Tw,
    len_mul_simpleSwap_of_lt h]
  have h' : tReg m (w (swapLo m j)) < tReg m (w (swapHi m j)) := (tReg_lt_iff _ _).2 h
  simp only [Function.comp_apply, h', ↓reduceIte, smul_smul, comp_mul_simpleSwap]
  congr 1
  push_cast
  rw [vpow_add, vpow_one]

/-- `T_w T_s = v² T_{ws} + (v² - 1) T_w` if `ℓ(ws) < ℓ(w)`. -/
theorem Tw_mul_Tgen_of_gt {w : Perm} {j : Fin (m - 1)} (h : w (swapHi m j) < w (swapLo m j)) :
    Tw v w * Hecke.Tgen j =
      vpow v 2 • Tw v (w * simpleSwap m j) + ((v : A) ^ 2 - 1) • Tw v w := by
  apply regMap_injective v
  have hl := len_mul_simpleSwap_of_gt h
  rw [regMap, orbitMap_mul, ← regMap, regMap_Tw, map_smul, rho_Tgen_u, map_add, map_smul,
    map_smul, regMap_Tw, regMap_Tw]
  have h' : tReg m (w (swapHi m j)) < tReg m (w (swapLo m j)) := (tReg_lt_iff _ _).2 h
  simp only [Function.comp_apply, h', not_lt_of_gt h', ↓reduceIte, smul_add, smul_smul,
    comp_mul_simpleSwap]
  congr 2
  rw [← hl]; push_cast
  vring v

lemma Tw_mul_Tgen (w : Perm) (j : Fin (m - 1)) :
    Tw v w * Hecke.Tgen j =
      if w (swapLo m j) < w (swapHi m j) then Tw v (w * simpleSwap m j)
      else vpow v 2 • Tw v (w * simpleSwap m j) + ((v : A) ^ 2 - 1) • Tw v w := by
  split_ifs with h
  · exact Tw_mul_Tgen_of_lt v h
  · exact Tw_mul_Tgen_of_gt v (lt_of_le_of_ne (not_lt.1 h)
      (fun e => swapLo_ne_swapHi j (w.injective e.symm)))

/-- `T_{s_j} = Tgen j = v H_s + v² - 1` (the paper's formula for `T_s`). -/
@[simp] theorem Tw_simpleSwap (j : Fin (m - 1)) : Tw v (simpleSwap m j) = Hecke.Tgen j := by
  have := Tw_mul_Tgen_of_lt v (w := 1) (j := j) (by simpa using swapLo_lt_swapHi j)
  rw [Tw_one, one_mul, one_mul] at this
  exact this.symm

/-- **`T_x T_y = T_{xy}` whenever `ℓ(xy) = ℓ(x) + ℓ(y)`.** -/
theorem Tw_mul_Tw (x y : Perm) (h : len (x * y) = len x + len y) :
    Tw v x * Tw v y = Tw v (x * y) := by
  induction hN : len y using Nat.strong_induction_on generalizing y with
  | _ N ih =>
  by_cases hy : y = 1
  · subst hy; simp
  · obtain ⟨j, hj⟩ := exists_descent hy
    set y' := y * simpleSwap m j
    have hy' : len y' + 1 = len y := len_mul_simpleSwap_of_gt hj
    have hye : y = y' * simpleSwap m j := (mul_simpleSwap_mul_simpleSwap y j).symm
    have hasc : y' (swapLo m j) < y' (swapHi m j) := by simpa [y'] using hj
    have hxy'le := len_mul_le x y'
    have h2 := len_mul_simpleSwap (x * y') j
    rw [mul_assoc, ← hye] at h2
    have hxy' : len (x * y') = len x + len y' := by split at h2 <;> omega
    have hasc' : (x * y') (swapLo m j) < (x * y') (swapHi m j) := by
      by_contra hc; simp only [hc, ↓reduceIte] at h2; omega
    rw [hye, ← Tw_mul_Tgen_of_lt v hasc, ← mul_assoc, ih _ (by omega) y' hxy' rfl,
      Tw_mul_Tgen_of_lt v hasc', mul_assoc]

theorem Tgen_mul_Tw_of_lt {w : Perm} {j : Fin (m - 1)}
    (h : w⁻¹ (swapLo m j) < w⁻¹ (swapHi m j)) :
    Hecke.Tgen j * Tw v w = Tw v (simpleSwap m j * w) := by
  rw [← Tw_simpleSwap, Tw_mul_Tw]
  rw [len_simpleSwap_mul_of_lt h, len_simpleSwap]; ring

theorem Tgen_mul_Tw_of_gt {w : Perm} {j : Fin (m - 1)}
    (h : w⁻¹ (swapHi m j) < w⁻¹ (swapLo m j)) :
    Hecke.Tgen j * Tw v w =
      vpow v 2 • Tw v (simpleSwap m j * w) + ((v : A) ^ 2 - 1) • Tw v w := by
  obtain ⟨w', rfl⟩ : ∃ w', w = simpleSwap m j * w' :=
    ⟨simpleSwap m j * w, (simpleSwap_mul_simpleSwap_mul w j).symm⟩
  have h' : w'⁻¹ (swapLo m j) < w'⁻¹ (swapHi m j) := by
    simpa [mul_inv_rev] using h
  have hsq : Hecke.Tgen (v := v) j * Hecke.Tgen j =
      vpow v 2 • 1 + ((v : A) ^ 2 - 1) • Hecke.Tgen j := by
    have := Tw_mul_Tgen_of_gt v (w := simpleSwap m j) (j := j) (by simpa using swapLo_lt_swapHi j)
    rwa [simpleSwap_mul_self, Tw_one, Tw_simpleSwap] at this
  rw [simpleSwap_mul_simpleSwap_mul, ← Tgen_mul_Tw_of_lt v h', ← mul_assoc, hsq, add_mul,
    smul_mul_assoc, smul_mul_assoc, one_mul]

lemma Tgen_mul_Tw (w : Perm) (j : Fin (m - 1)) :
    Hecke.Tgen j * Tw v w =
      if w⁻¹ (swapLo m j) < w⁻¹ (swapHi m j) then Tw v (simpleSwap m j * w)
      else vpow v 2 • Tw v (simpleSwap m j * w) + ((v : A) ^ 2 - 1) • Tw v w := by
  split_ifs with h
  · exact Tgen_mul_Tw_of_lt v h
  · exact Tgen_mul_Tw_of_gt v (lt_of_le_of_ne (not_lt.1 h)
      (fun e => swapLo_ne_swapHi j (w⁻¹.injective e.symm)))

/-- `T_s H_s = v`. -/
lemma Tgen_mul_gen (j : Fin (m - 1)) :
    Hecke.Tgen (v := v) j * Hecke.gen j = algebraMap A _ (v : A) := by
  simp only [Hecke.Tgen, Algebra.algebraMap_eq_smul_one, add_mul, smul_mul_assoc, one_mul,
    Hecke.gen_mul_self, smul_add, smul_smul, hc]
  have : (v : A) * (((v⁻¹ : Aˣ) : A) - v) = -((v : A) ^ 2 - 1) := by
    rw [mul_sub, Units.mul_inv]; ring
  rw [this]; module

/-- `H_s T_s = v`. -/
lemma gen_mul_Tgen (j : Fin (m - 1)) :
    Hecke.gen j * Hecke.Tgen (v := v) j = algebraMap A _ (v : A) := by
  simp only [Hecke.Tgen, Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, mul_one,
    Hecke.gen_mul_self, smul_add, smul_smul, hc]
  have : (v : A) * (((v⁻¹ : Aˣ) : A) - v) = -((v : A) ^ 2 - 1) := by
    rw [mul_sub, Units.mul_inv]; ring
  rw [this]; module

lemma isUnit_Tgen (j : Fin (m - 1)) : IsUnit (Hecke.Tgen (v := v) j) := by
  refine ⟨⟨Hecke.Tgen j, ((v⁻¹ : Aˣ) : A) • Hecke.gen j, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, Tgen_mul_gen, Algebra.algebraMap_eq_smul_one, smul_smul, Units.inv_mul,
      one_smul]
  · rw [smul_mul_assoc, gen_mul_Tgen, Algebra.algebraMap_eq_smul_one, smul_smul, Units.inv_mul,
      one_smul]

theorem isUnit_Tw (w : Perm) : IsUnit (Tw v w) := by
  induction hN : len w using Nat.strong_induction_on generalizing w with
  | _ N ih =>
  by_cases hw : w = 1
  · subst hw; simp
  · obtain ⟨j, hj⟩ := exists_descent hw
    have hw' := len_mul_simpleSwap_of_gt hj
    have hasc : (w * simpleSwap m j) (swapLo m j) < (w * simpleSwap m j) (swapHi m j) := by
      simpa using hj
    have := Tw_mul_Tgen_of_lt v hasc
    rw [mul_simpleSwap_mul_simpleSwap] at this
    rw [← this]
    exact (ih _ (by omega) _ rfl).mul (isUnit_Tgen v j)

end Tw

/-! ## The elements `H_w` -/

section Hw

/-- **The standard basis element `H_w`**, defined by `H_w = v^{ℓ(w)} (T_{w⁻¹})⁻¹`. -/
def Hw (w : Perm) : Hecke A v m :=
  vpow v (len w) • ((isUnit_Tw v w⁻¹).unit⁻¹ : (Hecke A v m)ˣ)

lemma Hw_mul_Tw_inv (w : Perm) :
    Hw v w * Tw v w⁻¹ = algebraMap A _ (vpow v (len w)) := by
  rw [Hw, smul_mul_assoc, Algebra.algebraMap_eq_smul_one]
  congr 1
  exact (isUnit_Tw v w⁻¹).val_inv_mul

lemma Tw_inv_mul_Hw (w : Perm) :
    Tw v w⁻¹ * Hw v w = algebraMap A _ (vpow v (len w)) := by
  rw [Hw, mul_smul_comm, Algebra.algebraMap_eq_smul_one]
  congr 1
  exact (isUnit_Tw v w⁻¹).mul_val_inv

/-- **The paper's definition `T_w = v^{ℓ(w)} (H_{w⁻¹})⁻¹`**: `T_w H_{w⁻¹} = v^{ℓ(w)}`. -/
theorem Tw_mul_Hw_inv (w : Perm) :
    Tw v w * Hw v w⁻¹ = algebraMap A _ (vpow v (len w)) := by
  have := Tw_inv_mul_Hw v w⁻¹
  rwa [inv_inv, len_inv] at this

theorem Hw_inv_mul_Tw (w : Perm) :
    Hw v w⁻¹ * Tw v w = algebraMap A _ (vpow v (len w)) := by
  have := Hw_mul_Tw_inv v w⁻¹
  rwa [inv_inv, len_inv] at this

/-- To identify `H_w`, it suffices to check `x T_{w⁻¹} = v^{ℓ(w)}`. -/
lemma eq_Hw_of_mul_Tw_inv {w : Perm} {x : Hecke A v m}
    (h : x * Tw v w⁻¹ = algebraMap A _ (vpow v (len w))) : x = Hw v w := by
  have hu := isUnit_Tw v w⁻¹
  apply hu.mul_left_injective
  simp only [h, Hw_mul_Tw_inv]

@[simp] theorem Hw_one : Hw v (1 : Perm) = 1 := by
  symm; apply eq_Hw_of_mul_Tw_inv; simp

/-- `H_{s_j} = Hecke.gen j`. -/
@[simp] theorem Hw_simpleSwap (j : Fin (m - 1)) : Hw v (simpleSwap m j) = Hecke.gen j := by
  symm; apply eq_Hw_of_mul_Tw_inv
  rw [simpleSwap_inv, Tw_simpleSwap, gen_mul_Tgen, len_simpleSwap]; simp

/-- **`H_x H_y = H_{xy}` whenever `ℓ(xy) = ℓ(x) + ℓ(y)`.** -/
theorem Hw_mul_Hw (x y : Perm) (h : len (x * y) = len x + len y) :
    Hw v x * Hw v y = Hw v (x * y) := by
  apply eq_Hw_of_mul_Tw_inv
  have h' : len (y⁻¹ * x⁻¹) = len y⁻¹ + len x⁻¹ := by
    rw [← mul_inv_rev, len_inv, len_inv, len_inv, h, add_comm]
  rw [mul_inv_rev, ← Tw_mul_Tw v _ _ h', mul_assoc, ← mul_assoc (Hw v y), Hw_mul_Tw_inv,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, Hw_mul_Tw_inv,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, h]
  push_cast
  rw [vpow_add, mul_comm]

/-- `H_w H_s = H_{ws}` if `ℓ(ws) > ℓ(w)`. -/
theorem Hw_mul_gen_of_lt {w : Perm} {j : Fin (m - 1)} (h : w (swapLo m j) < w (swapHi m j)) :
    Hw v w * Hecke.gen j = Hw v (w * simpleSwap m j) := by
  rw [← Hw_simpleSwap v j, Hw_mul_Hw]
  rw [len_mul_simpleSwap_of_lt h, len_simpleSwap]

/-- `H_w H_s = H_{ws} + (v⁻¹ - v) H_w` if `ℓ(ws) < ℓ(w)`. -/
theorem Hw_mul_gen_of_gt {w : Perm} {j : Fin (m - 1)} (h : w (swapHi m j) < w (swapLo m j)) :
    Hw v w * Hecke.gen j = Hw v (w * simpleSwap m j) + hc v • Hw v w := by
  set w' := w * simpleSwap m j
  have hw : w = w' * simpleSwap m j := (mul_simpleSwap_mul_simpleSwap w j).symm
  have h' : w' (swapLo m j) < w' (swapHi m j) := by simpa [w'] using h
  rw [hw, ← Hw_mul_gen_of_lt v h', mul_assoc, Hecke.gen_mul_self, mul_add, mul_one,
    mul_smul_comm, add_comm]

/-- `H_s H_w = H_{sw}` if `ℓ(sw) > ℓ(w)`. -/
theorem gen_mul_Hw_of_lt {w : Perm} {j : Fin (m - 1)}
    (h : w⁻¹ (swapLo m j) < w⁻¹ (swapHi m j)) :
    Hecke.gen j * Hw v w = Hw v (simpleSwap m j * w) := by
  rw [← Hw_simpleSwap v j, Hw_mul_Hw]
  rw [len_simpleSwap_mul_of_lt h, len_simpleSwap]; ring

/-- `H_s H_w = H_{sw} + (v⁻¹ - v) H_w` if `ℓ(sw) < ℓ(w)`. -/
theorem gen_mul_Hw_of_gt {w : Perm} {j : Fin (m - 1)}
    (h : w⁻¹ (swapHi m j) < w⁻¹ (swapLo m j)) :
    Hecke.gen j * Hw v w = Hw v (simpleSwap m j * w) + hc v • Hw v w := by
  set w' := simpleSwap m j * w
  have hw : w = simpleSwap m j * w' := (simpleSwap_mul_simpleSwap_mul w j).symm
  have h' : w'⁻¹ (swapLo m j) < w'⁻¹ (swapHi m j) := by
    simpa [w', mul_inv_rev] using h
  rw [hw, ← gen_mul_Hw_of_lt v h', ← mul_assoc, Hecke.gen_mul_self, add_mul, one_mul,
    smul_mul_assoc, add_comm]

/-- The length of a product of `k` simple reflections is at most `k`. -/
lemma len_prod_le (l : List (Fin (m - 1))) : len (l.map (simpleSwap m)).prod ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have := len_mul_le (simpleSwap m a) (l.map (simpleSwap m)).prod
    rw [len_simpleSwap] at this; omega

/-- **`H_w = H_{s_1} ⋯ H_{s_k}` for any reduced expression `w = s_1 ⋯ s_k`.** -/
theorem Hw_list_prod (l : List (Fin (m - 1)))
    (hl : len (l.map (simpleSwap m)).prod = l.length) :
    Hw v (l.map (simpleSwap m)).prod = (l.map Hecke.gen).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons] at hl ⊢
    have h1 := len_prod_le l
    have h2 := len_mul_le (simpleSwap m a) (l.map (simpleSwap m)).prod
    rw [len_simpleSwap] at h2
    have hl' : len (l.map (simpleSwap m)).prod = l.length := by omega
    rw [← ih hl', ← Hw_simpleSwap v a, Hw_mul_Hw]
    rw [hl, hl', len_simpleSwap]; ring

/-- `T_w = T_{s_1} ⋯ T_{s_k}` for any reduced expression `w = s_1 ⋯ s_k`. -/
theorem Tw_list_prod (l : List (Fin (m - 1)))
    (hl : len (l.map (simpleSwap m)).prod = l.length) :
    Tw v (l.map (simpleSwap m)).prod = (l.map Hecke.Tgen).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons] at hl ⊢
    have h1 := len_prod_le l
    have h2 := len_mul_le (simpleSwap m a) (l.map (simpleSwap m)).prod
    rw [len_simpleSwap] at h2
    have hl' : len (l.map (simpleSwap m)).prod = l.length := by omega
    rw [← ih hl', ← Tw_simpleSwap v a, Tw_mul_Tw]
    rw [hl, hl', len_simpleSwap]; ring

end Hw

/-! ## Bases -/

section Bases

/-- A submodule containing `1` and stable under right multiplication by the generators is
everything. -/
lemma eq_top_of_mul_gen_mem (S : Submodule A (Hecke A v m)) (h1 : (1 : Hecke A v m) ∈ S)
    (hS : ∀ j, ∀ x ∈ S, x * Hecke.gen j ∈ S) : S = ⊤ := by
  let T : Subalgebra A (Hecke A v m) :=
    { carrier := {h | ∀ x ∈ S, x * h ∈ S}
      mul_mem' := fun {a b} ha hb x hx => by rw [← mul_assoc]; exact hb _ (ha x hx)
      add_mem' := fun {a b} ha hb x hx => by rw [mul_add]; exact S.add_mem (ha x hx) (hb x hx)
      algebraMap_mem' := fun r x hx => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact S.smul_mem r hx }
  have hT : Algebra.adjoin A (Set.range Hecke.gen) ≤ T :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hS j)
  rw [Hecke.adjoin_range_gen] at hT
  rw [eq_top_iff]
  intro h _
  have := hT (Algebra.mem_top (x := h)) 1 h1
  rwa [one_mul] at this

/-- A family of `m!` elements spanning the Hecke algebra is linearly independent. -/
theorem linearIndependent_of_span_eq_top (f : Perm → Hecke A v m)
    (hf : Submodule.span A (Set.range f) = ⊤) : LinearIndependent A f := by
  let g := Fintype.linearCombination A f
  have hg : Surjective g := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hf]
  let e : Hecke A v m ≃ₗ[A] (Perm → A) :=
    (heckeBasis v m).equivFun.trans (LinearEquiv.funCongrLeft A A (lehmerEquiv m).symm)
  have hinj : Injective (e.toLinearMap ∘ₗ g) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (e.surjective.comp hg)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have : (e.toLinearMap ∘ₗ g) c = (e.toLinearMap ∘ₗ g) 0 := by
    simp only [LinearMap.comp_apply, map_zero, g, Fintype.linearCombination_apply, hc]
  rw [hinj this]
  intro i; rfl

lemma span_Tw : Submodule.span A (Set.range (Tw (m := m) v)) = ⊤ := by
  apply eq_top_of_mul_gen_mem
  · rw [← Tw_one v]; exact Submodule.subset_span ⟨1, rfl⟩
  · intro j x hx
    have hgen : Hecke.gen (v := v) j =
        ((v⁻¹ : Aˣ) : A) • (Hecke.Tgen j - algebraMap A _ ((v : A) ^ 2 - 1)) := by
      rw [Hecke.Tgen, add_sub_cancel_right, smul_smul, Units.inv_mul, one_smul]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      rw [hgen, mul_smul_comm, mul_sub, Tw_mul_Tgen, Algebra.algebraMap_eq_smul_one,
        mul_smul_comm, mul_one]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨w, rfl⟩)))
      split_ifs
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

lemma span_Hw : Submodule.span A (Set.range (Hw (m := m) v)) = ⊤ := by
  apply eq_top_of_mul_gen_mem
  · rw [← Hw_one v]; exact Submodule.subset_span ⟨1, rfl⟩
  · intro j x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      rcases lt_or_gt_of_ne (fun e => swapLo_ne_swapHi j (w.injective e)) with h | h
      · rw [Hw_mul_gen_of_lt v h]; exact Submodule.subset_span ⟨_, rfl⟩
      · rw [Hw_mul_gen_of_gt v h]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- **The basis `{T_w}_{w ∈ S_m}` of the Hecke algebra.** -/
def TBasis (v : Aˣ) (m : ℕ) : Module.Basis (Equiv.Perm (Fin m)) A (Hecke A v m) :=
  Module.Basis.mk (linearIndependent_of_span_eq_top v _ (span_Tw v)) (span_Tw v).ge

@[simp] lemma TBasis_apply (w : Perm) : TBasis v m w = Tw v w := by simp [TBasis]

/-- **The standard basis `{H_w}_{w ∈ S_m}` of the Hecke algebra.** -/
def HBasis (v : Aˣ) (m : ℕ) : Module.Basis (Equiv.Perm (Fin m)) A (Hecke A v m) :=
  Module.Basis.mk (linearIndependent_of_span_eq_top v _ (span_Hw v)) (span_Hw v).ge

@[simp] lemma HBasis_apply (w : Perm) : HBasis v m w = Hw v w := by simp [HBasis]

end Bases

end CatSW.SW

end

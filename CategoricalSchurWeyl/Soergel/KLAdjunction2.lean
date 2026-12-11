/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLAdjunction

/-!
# The second local adjunction `E_i(μ) ⊣ F_i(ν)` (paper, §5.1 and Definition 4.2 (R2))

This file is the mirror image of `CatSW.Soergel.KLLocal` / `CatSW.Soergel.KLAdjunction`, with
the roles of `μ` and `ν` exchanged.  For a step `ν = μ + α_i` (`hs : StepRel i μ ν`) write
`a' = ν_{i+1} = μ_{i+1} - 1`, `z = X q` the distinguished variable, `Y` the `(i+1)`-st block of `μ`
(size `a' + 1`, first variable `z`) and `Y' = Y \ {z}` the `(i+1)`-st block of `ν` (size `a'`).
Let `C = R^{L(μ) ∩ L(ν)}`, `E = E_i(μ) = Bim k μ ν`, `F = F_i(ν) = Bim k ν μ`.

* `CatSW.KLLocal.trP'`, `tr'` : the second trace `C → R^{L(μ)}`: the coefficient of `z^{a'}` in
  the expansion over the basis `1, z, …, z^{a'}` of `C` over `R^{L(μ)}` (Prop. 5.1); it maps
  `z^r ↦ h_{r - a'}(Y)` (`trP'_X_pow`).
* `CatSW.KLLocal.cap2Local : F ≫ E ⟶ 𝟙 (R^{L(μ)})`, `c ⊗ c' ↦ tr' (c c')` (degree `-2a'`).
* `CatSW.KLLocal.Δ'` : `∑_{f=0}^{a'} (-1)^{a'-f} z^f ⊗ e_{a'-f}(Y') ∈ E ⊗_{R^{L(μ)}} F`, central
  (`mulL_Δ'`, `lact_Δ'`), and `cup2Local : 𝟙 (R^{L(ν)}) ⟶ E ≫ F`, `1 ↦ Δ'` (degree `2a'`).
* the dual-basis identities, the zigzag identities `zigzagE2`, `zigzagF2` and
  `adjunction2 : Bicategory.Adjunction (Bim k μ ν) (Bim k ν μ)` (unit `cup2Local`, counit
  `cap2Local`).

Together with `CatSW.KLLocal.adjunction : Bim k ν μ ⊣ Bim k μ ν` this makes `E_i(μ)` and
`F_i(ν)` biadjoint (up to grading shifts).
-/

@[expose] public section

open MvPolynomial CategoryTheory Bicategory

namespace CatSW

universe u

open WeakComp

/-! ### The block `Y' = Y \ {z}` -/

namespace StepRel

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}
  (hs : StepRel i μ ν)

/-- `Y' = Y \ {ξ}`: the `(i+1)`-st block of `ν` (size `ν_{i+1} = μ_{i+1} - 1`). -/
noncomputable def Yb' : Finset (Fin m) := hs.Yb.erase hs.q

lemma card_Yb_succ : hs.Yb.card = ν.1 i.succ + 1 := by rw [hs.card_Yb, hs.2.1]

lemma card_blockOf_mu : (blockOf (L μ) hs.q).card = ν.1 i.succ + 1 := hs.card_Yb_succ

lemma q_notMem_Yb' : hs.q ∉ hs.Yb' := Finset.notMem_erase _ _

lemma insert_Yb' : insert hs.q hs.Yb' = hs.Yb := Finset.insert_erase hs.q_mem_Yb

lemma card_Yb' : hs.Yb'.card = ν.1 i.succ := by
  rw [Yb', Finset.card_erase_of_mem hs.q_mem_Yb, hs.card_Yb_succ]; rfl

lemma esymmOn_Yb'_mem (r : ℕ) :
    (esymmOn hs.Yb' r : MvPolynomial (Fin m) k) ∈ invariants k m (L ν) :=
  hs.esymmOn_Yb_erase_mem r

lemma hsymmOn_Yb_mem (r : ℕ) : (hsymmOn hs.Yb r : MvPolynomial (Fin m) k) ∈ invariants k m (L μ) :=
  hsymmOn_blockOf_mem_invariants _ _ r

end StepRel

namespace KLLocal

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}
  (hs : StepRel i μ ν)

open ringBimod

/-! ### The second trace and the second counit -/

section Cap2

lemma val_mul_mem' (x : Bim k ν μ) (y : Bim k μ ν) :
    val x * val y ∈ invariants k m (L μ ∩ L ν) :=
  mul_mem (val_mem x) (StepRel.mem_F_iff.2 (val_mem y))

variable [IsDomain k]

/-- The second trace `tr' : R^{L(μ) ∩ L(ν)} → R^{L(μ)}` on polynomials: the coefficient of
`ξ^{a'}` (`a' = ν_{i+1}`) in the expansion `f = ∑_{r ≤ a'} c_r ξ^r`, `c_r ∈ R^{L(μ)}`
(Prop. 5.1, right basis of `E_i(μ)` over `R^{L(μ)}`). -/
noncomputable def trP' (f : MvPolynomial (Fin m) k) : MvPolynomial (Fin m) k :=
  coeffs (L μ) (L μ ∩ L ν) hs.q (ν.1 i.succ + 1) f ⟨ν.1 i.succ, Nat.lt_succ_self _⟩

lemma trP'_mem (f : MvPolynomial (Fin m) k) : trP' hs f ∈ invariants k m (L μ) := coeffs_mem _ _

lemma trP'_add {f g : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L μ ∩ L ν))
    (hg : g ∈ invariants k m (L μ ∩ L ν)) : trP' hs (f + g) = trP' hs f + trP' hs g := by
  simp only [trP', coeffs_add hs.singlesOut_mu' hs.card_blockOf_mu hf hg, Pi.add_apply]

lemma trP'_mul_left {s f : MvPolynomial (Fin m) k} (hsμ : s ∈ invariants k m (L μ))
    (hf : f ∈ invariants k m (L μ ∩ L ν)) : trP' hs (s * f) = s * trP' hs f := by
  simp only [trP', coeffs_mul_left hs.singlesOut_mu' hs.card_blockOf_mu hsμ hf, Pi.smul_apply,
    smul_eq_mul]

lemma trP'_smul (c : k) {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L μ ∩ L ν)) :
    trP' hs (c • f) = c • trP' hs f := by
  simp only [trP', coeffs_smul hs.singlesOut_mu' hs.card_blockOf_mu c hf, Pi.smul_apply]

lemma trP'_zero : trP' hs (0 : MvPolynomial (Fin m) k) = 0 := by
  simp only [trP', coeffs_zero hs.singlesOut_mu' hs.card_blockOf_mu, Pi.zero_apply]

lemma trP'_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) k)
    (hf : ∀ i ∈ s, f i ∈ invariants k m (L μ ∩ L ν)) :
    trP' hs (∑ i ∈ s, f i) = ∑ i ∈ s, trP' hs (f i) := by
  simp only [trP', coeffs_sum hs.singlesOut_mu' hs.card_blockOf_mu s f hf, Finset.sum_apply]

lemma trP'_X_pow_of_le {r : ℕ} (hr : r ≤ ν.1 i.succ) :
    trP' hs (X hs.q ^ r : MvPolynomial (Fin m) k) = if r = ν.1 i.succ then 1 else 0 := by
  have := coeffs_X_pow (k := k) hs.singlesOut_mu' hs.card_blockOf_mu ⟨r, by omega⟩
  simp only at this
  rw [trP', this]
  dsimp only
  by_cases h : r = ν.1 i.succ
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h (congrArg Fin.val h').symm

/-- `tr'` maps degree `d` to degree `d - 2a'`. -/
lemma trP'_mem_polyDeg {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m (L μ ∩ L ν))
    {d : ℤ} (hd : f ∈ polyDeg k m d) : trP' hs f ∈ polyDeg k m (d - 2 * (ν.1 i.succ : ℕ)) :=
  coeffs_mem_polyDeg hs.singlesOut_mu' hs.card_blockOf_mu hf hd _

/-- **The second trace of the powers of `ξ`**: `tr' (ξ^r) = h_{r-a'}(Y)`, where `Y = Y' ∪ {ξ}`
is the `(i+1)`-st block of `μ`, `a' = ν_{i+1} = μ_{i+1} - 1` and `h_{<0} = 0`. -/
theorem trP'_X_pow (r : ℕ) :
    trP' hs (X hs.q ^ r : MvPolynomial (Fin m) k) =
      if ν.1 i.succ ≤ r then hsymmOn hs.Yb (r - ν.1 i.succ) else 0 := by
  set a := ν.1 i.succ with ha
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  by_cases hr : r ≤ a
  · rw [trP'_X_pow_of_le hs hr]
    by_cases hra : r = a
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), hra, Nat.sub_self, hsymmOn_zero]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨c, rfl⟩ : ∃ c, r = c + (a + 1) := ⟨r - (a + 1), by omega⟩
    have hY := hs.card_Yb_succ
    have hX := X_pow_add_card (k := k) hs.q_mem_Yb c
    rw [hY] at hX
    rw [hX, trP'_sum hs _ _ fun j _ => mul_mem (StepRel.mem_F_of_mu (mul_mem (pow_mem (neg_mem
      (one_mem _)) _) (hs.esymmOn_Yb_mem _))) (pow_mem hs.X_mem_F _)]
    rw [ite_eq_left (by omega), show c + (a + 1) - a = c + 1 by omega, hsymmOn_succ_eq]
    have e1 : ∀ j ∈ Finset.range (a + 1), trP' hs ((-1 : MvPolynomial (Fin m) k) ^ j *
        esymmOn hs.Yb (j + 1) * X hs.q ^ (c + (a + 1) - 1 - j)) = (-1) ^ j * esymmOn hs.Yb (j + 1) *
          (if j ≤ c then hsymmOn hs.Yb (c - j) else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [trP'_mul_left hs (mul_mem (pow_mem (neg_mem (one_mem _)) _) (hs.esymmOn_Yb_mem _))
        (pow_mem hs.X_mem_F _), ih _ (by omega)]
      congr 1
      by_cases hjc : j ≤ c
      · rw [ite_eq_left (by omega), ite_eq_left hjc, show c + (a + 1) - 1 - j - a = c - j by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hjc]
    rw [Finset.sum_congr rfl e1]
    have e2 : ∑ j ∈ Finset.range (c + 1), (-1) ^ j * esymmOn hs.Yb (j + 1) * hsymmOn hs.Yb (c - j)
        = ∑ j ∈ Finset.range (c + 1), (-1) ^ j * esymmOn hs.Yb (j + 1) *
          (if j ≤ c then hsymmOn hs.Yb (c - j) else (0 : MvPolynomial (Fin m) k)) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj; rw [ite_eq_left (by omega)]
    rw [e2, sum_range_eq_of_eq_zero _ (show a + 1 ≤ a + 1 + (c + 1) by omega) (fun j hj _ => by
        rw [esymmOn_eq_zero_of_card_lt _ (by omega), mul_zero, zero_mul]),
      sum_range_eq_of_eq_zero _ (show c + 1 ≤ a + 1 + (c + 1) by omega) (fun j hj _ => by
        rw [ite_eq_right (by omega), mul_zero])]

/-- The second trace as a map `R^{L(μ) ∩ L(ν)} → R^{L(μ)}`. -/
noncomputable def tr' (x : Bim k ν μ) : Rinv k m (L μ) := Rinv.mk (trP' hs (val x)) (trP'_mem hs _)

@[simp] lemma coe_tr' (x : Bim k ν μ) : Rinv.toPoly (tr' hs x) = trP' hs (val x) := rfl

/-- The bilinear map `(c, c') ↦ tr' (c c')`. -/
noncomputable def cap2Bilin : Bim k ν μ →ₗ[k] Bim k μ ν →ₗ[k] Rinv k m (L μ) :=
  LinearMap.mk₂ k (fun x y => Rinv.mk (trP' hs (val x * val y)) (trP'_mem hs _))
    (fun x x' y => Rinv.ext (by
      simp only [val_add, add_mul, Rinv.coe_mk, Rinv.coe_add]
      exact trP'_add hs (val_mul_mem' x y) (val_mul_mem' x' y)))
    (fun c x y => Rinv.ext (by
      simp only [val_smul, smul_mul_assoc, Rinv.coe_mk, Rinv.coe_smul]
      exact trP'_smul hs c (val_mul_mem' x y)))
    (fun x y y' => Rinv.ext (by
      simp only [val_add, mul_add, Rinv.coe_mk, Rinv.coe_add]
      exact trP'_add hs (val_mul_mem' x y) (val_mul_mem' x y')))
    (fun c x y => Rinv.ext (by
      simp only [val_smul, mul_smul_comm, Rinv.coe_mk, Rinv.coe_smul]
      exact trP'_smul hs c (val_mul_mem' x y)))

@[simp] lemma coe_cap2Bilin (x : Bim k ν μ) (y : Bim k μ ν) :
    Rinv.toPoly (cap2Bilin hs x y) = trP' hs (val x * val y) := rfl

/-- The second counit as a `k`-linear map `F_i(ν) ⊗_{R^{L(ν)}} E_i(μ) → R^{L(μ)}`. -/
noncomputable def cap2Lin : GrBimod.tensor (Bim k ν μ) (Bim k μ ν) →ₗ[k] Rinv k m (L μ) :=
  GrBimod.lift (cap2Bilin hs) fun b x y => Rinv.ext (by
    simp only [coe_cap2Bilin, val_ract, val_lact, mul_assoc])

@[simp] lemma cap2Lin_tmul (x : Bim k ν μ) (y : Bim k μ ν) :
    cap2Lin hs (GrBimod.tmul x y) = cap2Bilin hs x y := rfl

lemma cap2Lin_isBimodMap :
    GrBimod.IsBimodMap (GrBimod.tensor (Bim k ν μ) (Bim k μ ν)) (GrBimod.regular' _)
      (cap2Lin hs) := by
  constructor
  · intro a t
    induction t using GrBimod.tensor_induction with
    | tmul x y =>
      rw [GrBimod.tensor_lact_tmul, cap2Lin_tmul, cap2Lin_tmul, GrBimod.regular'_lact]
      apply Rinv.ext
      simp only [coe_cap2Bilin, val_lact, Rinv.coe_mul, mul_assoc]
      exact trP'_mul_left hs (Rinv.coe_mem a) (val_mul_mem' x y)
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', ← map_add, ← map_add]
    | zero => rw [map_zero, map_zero, map_zero]
  · intro b t
    induction t using GrBimod.tensor_induction with
    | tmul x y =>
      rw [GrBimod.tensor_ract_tmul, cap2Lin_tmul, cap2Lin_tmul, GrBimod.regular'_ract]
      apply Rinv.ext
      simp only [coe_cap2Bilin, val_ract, Rinv.coe_mul]
      rw [← mul_assoc, mul_comm _ (Rinv.toPoly b)]
      exact trP'_mul_left hs (Rinv.coe_mem b) (val_mul_mem' x y)
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', ← map_add, ← map_add]
    | zero => rw [map_zero, map_zero, map_zero]

lemma cap2Lin_isHomogeneous :
    GrBimod.IsHomogeneousOfDegree (GrBimod.tensor (Bim k ν μ) (Bim k μ ν)) (GrBimod.regular' _)
      (cap2Lin hs) (-(2 * (ν.1 i.succ : ℤ))) := by
  refine GrBimod.isHomogeneousOfDegree_of_tmul _ _ fun d e x y hx hy => ?_
  rw [cap2Lin_tmul]
  show Rinv.toPoly (cap2Bilin hs x y) ∈ polyDeg k m _
  rw [coe_cap2Bilin]
  have := trP'_mem_polyDeg hs (val_mul_mem' x y) (d := d + e)
    (IsWeightedHomogeneous.mul (ringBimod.mem_deg.1 hx) (ringBimod.mem_deg.1 hy))
  convert this using 2
  ring

/-- **The second counit** `F_i(ν) ⊗_{R^{L(ν)}} E_i(μ) → R^{L(μ)}`, `c ⊗ c' ↦ tr' (c c')`,
homogeneous of degree `-2 ν_{i+1} = -2(μ_{i+1} - 1)` (for the unshifted bimodules). -/
noncomputable def cap2Local : Bim k ν μ ≫ Bim k μ ν ⟶ 𝟙 (Rinv k m (L μ)) :=
  GrBimod.Hom.ofHomogeneous (cap2Lin hs) _ (cap2Lin_isBimodMap hs) (cap2Lin_isHomogeneous hs)

lemma cap2Local_isHomogeneous :
    (cap2Local (k := k) hs).IsHomogeneous (-(2 * (ν.1 i.succ : ℤ))) :=
  cap2Lin_isHomogeneous hs

lemma coe_cap2Local_tmul (x : Bim k ν μ) (y : Bim k μ ν) :
    Rinv.toPoly ((cap2Local hs).toLin (GrBimod.tmul x y)) = trP' hs (val x * val y) := rfl

/-- The formula for the second counit: `ξ^p ⊗ ξ^{p'} ↦ h_{p+p'-a'}(Y)` (`a' = μ_{i+1} - 1`). -/
theorem cap2Local_zF_zE (p p' : ℕ) :
    Rinv.toPoly ((cap2Local (k := k) hs).toLin (GrBimod.tmul (zF hs p) (zE hs p'))) =
      if ν.1 i.succ ≤ p + p' then hsymmOn hs.Yb (p + p' - ν.1 i.succ) else 0 := by
  rw [coe_cap2Local_tmul, zE, zF, val_mk, val_mk, ← pow_add, trP'_X_pow]

end Cap2

/-! ### The second unit -/

section Cup2

open GrBimod

/-- The element `e_j(Y')` of `F_i(ν) = Bim k ν μ`, `Y'` the `(i+1)`-st block of `ν`. -/
noncomputable def eY'F (j : ℕ) : Bim k ν μ :=
  ringBimod.mk _ _ (esymmOn hs.Yb' j) (StepRel.mem_F_of_nu (hs.esymmOn_Yb'_mem j))

/-- The element `e_j(Y')` of `E_i(μ) = Bim k μ ν`. -/
noncomputable def eY'E (j : ℕ) : Bim k μ ν :=
  ringBimod.mk _ _ (esymmOn hs.Yb' j) (StepRel.mem_E_of_nu (hs.esymmOn_Yb'_mem j))

/-- The element `e_j(Y)` of `F_i(ν)`, `Y` the `(i+1)`-st block of `μ`. -/
noncomputable def eYF (j : ℕ) : Bim k ν μ :=
  ringBimod.mk _ _ (esymmOn hs.Yb j) (StepRel.mem_F_of_mu (hs.esymmOn_Yb_mem j))

/-- The element `Δ' = ∑_{f=0}^{a'} (-1)^{a'-f} ξ^f ⊗ e_{a'-f}(Y') ∈ E_i(μ) ⊗_{R^{L(μ)}} F_i(ν)`
(`a' = ν_{i+1}`; this is `∏_{y ∈ Y'} (ξ ⊗ 1 - 1 ⊗ y)`). -/
noncomputable def Δ' : tensor (Bim k μ ν) (Bim k ν μ) :=
  ∑ f ∈ Finset.range (ν.1 i.succ + 1),
    ((-1 : k) ^ (ν.1 i.succ - f)) • tmul (zE hs f) (eY'F hs (ν.1 i.succ - f))

lemma vieta_Yb : (X hs.q ^ (ν.1 i.succ + 1) : MvPolynomial (Fin m) k) =
    ∑ f ∈ Finset.range (ν.1 i.succ + 1),
      (-1) ^ (ν.1 i.succ - f) * (X hs.q ^ f * esymmOn hs.Yb (ν.1 i.succ + 1 - f)) := by
  have h := X_pow_add_card (k := k) hs.q_mem_Yb 0
  rw [hs.card_Yb_succ, zero_add] at h
  rw [h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show ν.1 i.succ + 1 - 1 - j = ν.1 i.succ - j by omega]
  rw [show ν.1 i.succ + 1 - 1 - (ν.1 i.succ - j) = j by omega,
    show ν.1 i.succ - j + 1 = ν.1 i.succ + 1 - j by omega]
  ring

/-- `ξ_L Δ' = ξ_R Δ'`. -/
theorem mulL_X_Δ' : mulL ν μ (X hs.q) hs.X_mem_E (Δ' (k := k) hs) =
    mulR ν μ (X hs.q) hs.X_mem_F (Δ' hs) := by
  set a := ν.1 i.succ with ha
  have hYcard := hs.card_Yb'
  have hzE : ∀ p, ringBimod.mulLin (X hs.q) hs.X_mem_E (zE (k := k) hs p) = zE hs (p + 1) :=
    fun p => ringBimod.ext (by simp [zE, pow_succ, mul_comm])
  have heY : ∀ j, ringBimod.mulLin (X hs.q) hs.X_mem_F (eY'F (k := k) hs j) =
      eYF hs (j + 1) - eY'F hs (j + 1) := fun j => ringBimod.ext (by
    simp only [ringBimod.val_mulLin, eY'F, eYF, ringBimod.val_sub, ringBimod.val_mk]
    rw [← hs.insert_Yb', esymmOn_insert hs.q_notMem_Yb']; ring)
  have hY : ∀ f j, tmul (zE (k := k) hs f) (eYF hs j) =
      tmul (ringBimod.mk _ _ (X hs.q ^ f * esymmOn hs.Yb j)
        (mul_mem (pow_mem hs.X_mem_E f) (StepRel.mem_E_of_mu (hs.esymmOn_Yb_mem j))))
        (eY'F hs 0) := by
    intro f j
    have h1 := tmul_ract (M := Bim k μ ν) (N := Bim k ν μ) (Rinv.mk _ (hs.esymmOn_Yb_mem j))
      (zE hs f) (eY'F hs 0)
    convert h1.symm using 2 <;> exact ringBimod.ext (by simp [zE, eYF, eY'F])
  have hv : zE (k := k) hs (a + 1) = ∑ f ∈ Finset.range (a + 1), ((-1 : k) ^ (a - f)) •
      ringBimod.mk _ _ (X hs.q ^ f * esymmOn hs.Yb (a + 1 - f))
        (mul_mem (pow_mem hs.X_mem_E f) (StepRel.mem_E_of_mu (hs.esymmOn_Yb_mem _))) :=
    ringBimod.ext (by
      simp only [zE, ringBimod.val_mk, ringBimod.val_sum, ringBimod.val_smul]
      rw [vieta_Yb]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [smul_eq_C_mul]; simp [ha])
  let G : ℕ → tensor (Bim k μ ν) (Bim k ν μ) := fun f =>
    ((-1 : k) ^ (a + 1 - f)) • tmul (zE hs f) (eY'F hs (a + 1 - f))
  have hL : mulL ν μ (X hs.q) hs.X_mem_E (Δ' hs) = ∑ f ∈ Finset.range (a + 1), G (f + 1) := by
    simp only [Δ', map_sum, map_smul, mulL_tmul, hzE, G]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mem_range] at hf
    rw [show a + 1 - (f + 1) = a - f by omega]
  have hR : mulR ν μ (X hs.q) hs.X_mem_F (Δ' hs) = G (a + 1) + ∑ f ∈ Finset.range (a + 1), G f := by
    simp only [Δ', map_sum, map_smul, mulR_tmul, heY, tmul_sub_right, smul_sub,
      Finset.sum_sub_distrib, G, hY]
    rw [← ha, show a + 1 - (a + 1) = 0 by omega, pow_zero, one_smul, hv, tmul_sum_left,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.mem_range] at hf
      rw [tmul_smul_left, show a - f + 1 = a + 1 - f by omega]
    · refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.mem_range] at hf
      rw [show a - f + 1 = a + 1 - f by omega, show a + 1 - f = (a - f) + 1 by omega, pow_succ,
        mul_neg_one, neg_smul]
  have h0 : G 0 = 0 := by
    simp only [G]
    rw [show eY'F (k := k) hs (a + 1 - 0) = 0 from ringBimod.ext (by
      simp only [eY'F, val_mk, val_zero]
      exact esymmOn_eq_zero_of_card_lt _ (by omega)),
      tmul_zero_right, smul_zero]
  rw [hL, hR, add_comm (G (a + 1)), ← Finset.sum_range_succ, Finset.sum_range_succ' G (a + 1), h0,
    add_zero]

variable [IsDomain k]

/-- The subalgebra of `c ∈ R^{L(ν) ∩ L(μ)}` with `c_L Δ' = c_R Δ'`. -/
noncomputable def centralizer' : Subalgebra k (MvPolynomial (Fin m) k) where
  carrier := {c | c ∈ invariants k m (L ν ∩ L μ) ∧
    ∀ hc hc', mulL ν μ c hc (Δ' (k := k) hs) = mulR ν μ c hc' (Δ' hs)}
  mul_mem' := by
    rintro c d ⟨hc, hc'⟩ ⟨hd, hd'⟩
    refine ⟨mul_mem hc hd, fun h1 h2 => ?_⟩
    rw [mulL_mul c d hc hd, hd' hd (StepRel.mem_F_iff.2 hd), mulL_mulR,
      hc' hc (StepRel.mem_F_iff.2 hc), ← mulR_mul, mulR_congr (mul_comm d c)]
  add_mem' := by
    rintro c d ⟨hc, hc'⟩ ⟨hd, hd'⟩
    refine ⟨add_mem hc hd, fun h1 h2 => ?_⟩
    rw [mulL_add c d hc hd, mulR_add c d (StepRel.mem_F_iff.2 hc) (StepRel.mem_F_iff.2 hd),
      hc' hc, hd' hd]
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, fun h1 h2 =>
    (mulL_C r h1 _).trans (mulR_C r h2 _).symm⟩

/-- **`Δ'` is central**: `c_L Δ' = c_R Δ'` for every `c ∈ R^{L(ν) ∩ L(μ)}` (via the right basis
`1, ξ, …, ξ^{a'}` of `C` over the middle ring `R^{L(μ)}`). -/
theorem mulL_Δ' {c : MvPolynomial (Fin m) k} (hc : c ∈ invariants k m (L ν ∩ L μ)) (hc') :
    mulL ν μ c hc (Δ' (k := k) hs) = mulR ν μ c hc' (Δ' hs) := by
  suffices h : c ∈ centralizer' (k := k) hs from h.2 hc hc'
  have hμ : ∀ s ∈ invariants k m (L μ), s ∈ centralizer' (k := k) hs := fun s hsμ =>
    ⟨StepRel.mem_E_of_mu hsμ, fun h1 h2 => mulL_eq_mulR hsμ h1 h2 _⟩
  have hX : X hs.q ∈ centralizer' (k := k) hs := ⟨hs.X_mem_E, fun _ _ => mulL_X_Δ' hs⟩
  rw [sum_coeffs hs.singlesOut_mu hs.card_Yb hc]
  exact Subalgebra.sum_mem _ fun r _ => mul_mem (hμ _ (coeffs_mem _ _)) (pow_mem hX _)

/-- **`Δ'` is central**: `p Δ' = Δ' p` for every `p ∈ R^{L(ν)}`. -/
theorem lact_Δ' (p : Rinv k m (L ν)) :
    (tensor (Bim k μ ν) (Bim k ν μ)).lact p (Δ' hs) =
      (tensor (Bim k μ ν) (Bim k ν μ)).ract p (Δ' hs) := by
  rw [lact_eq_mulL, ract_eq_mulR, mulL_Δ']

omit [IsDomain k] in
lemma Δ'_mem_deg : Δ' (k := k) hs ∈ (tensor (Bim k μ ν) (Bim k ν μ)).deg
    (2 * (ν.1 i.succ : ℤ)) := by
  refine Submodule.sum_mem _ fun f hf => Submodule.smul_mem _ _ (tmul_mem_deg' (i := 2 * f)
    (j := 2 * ((ν.1 i.succ - f : ℕ) : ℤ)) ?_ ?_ ?_)
  · exact ringBimod.mem_deg.2 (by
      simp only [zE, ringBimod.val_mk]
      exact mem_polyDeg_two_mul.2 (isHomogeneous_X_pow _ _))
  · exact ringBimod.mem_deg.2 (by
      simp only [eY'F, ringBimod.val_mk]
      exact mem_polyDeg_two_mul.2 (esymmOn_isHomogeneous _ _))
  · rw [Finset.mem_range] at hf
    push_cast [show f ≤ ν.1 i.succ by omega]
    ring

/-- The second unit as a `k`-linear map `p ↦ p Δ'`. -/
noncomputable def cup2Lin : Rinv k m (L ν) →ₗ[k] tensor (Bim k μ ν) (Bim k ν μ) :=
  (LinearMap.applyₗ (Δ' hs)).comp (tensor (Bim k μ ν) (Bim k ν μ)).lact.toLinearMap

omit [IsDomain k] in
@[simp] lemma cup2Lin_apply (p : Rinv k m (L ν)) :
    cup2Lin hs p = (tensor (Bim k μ ν) (Bim k ν μ)).lact p (Δ' hs) := rfl

/-- **The second unit** `R^{L(ν)} → E_i(μ) ⊗_{R^{L(μ)}} F_i(ν)`,
`1 ↦ ∑_{f=0}^{a'} (-1)^{a'-f} ξ^f ⊗ e_{a'-f}(Y')`, homogeneous of degree `2 ν_{i+1}`. -/
noncomputable def cup2Local : 𝟙 (Rinv k m (L ν)) ⟶ Bim k μ ν ≫ Bim k ν μ :=
  GrBimod.Hom.ofHomogeneous (M := GrBimod.regular' _) (N := tensor (Bim k μ ν) (Bim k ν μ))
    (cup2Lin hs) (2 * (ν.1 i.succ : ℤ))
    ⟨fun a p => by
      show (tensor (Bim k μ ν) (Bim k ν μ)).lact (a * p) (Δ' hs) =
        (tensor (Bim k μ ν) (Bim k ν μ)).lact a ((tensor (Bim k μ ν) (Bim k ν μ)).lact p (Δ' hs))
      rw [map_mul]; rfl,
     fun b p => by
      show (tensor (Bim k μ ν) (Bim k ν μ)).lact (b * p) (Δ' hs) =
        (tensor (Bim k μ ν) (Bim k ν μ)).ract b ((tensor (Bim k μ ν) (Bim k ν μ)).lact p (Δ' hs))
      rw [← GrBimod.lact_ract, ← lact_Δ', mul_comm, map_mul]; rfl⟩
    (fun _d p hp => by
      simp only [cup2Lin_apply]
      exact (tensor (Bim k μ ν) (Bim k ν μ)).lact_mem hp (Δ'_mem_deg hs))

lemma cup2Local_isHomogeneous :
    (cup2Local (k := k) hs).IsHomogeneous (2 * (ν.1 i.succ : ℤ)) :=
  fun _ _ hp => (tensor (Bim k μ ν) (Bim k ν μ)).lact_mem hp (Δ'_mem_deg hs)

@[simp] lemma cup2Local_apply (p : Rinv k m (L ν)) :
    (cup2Local hs).toLin p = (tensor (Bim k μ ν) (Bim k ν μ)).lact p (Δ' hs) := rfl

/-- The formula for the second unit: `1 ↦ ∑_{f=0}^{a'} (-1)^{a'-f} ξ^f ⊗ e_{a'-f}(Y')`. -/
theorem cup2Local_one : (cup2Local (k := k) hs).toLin (1 : Rinv k m (L ν)) =
    ∑ f ∈ Finset.range (ν.1 i.succ + 1),
      ((-1 : k) ^ (ν.1 i.succ - f)) • tmul (zE hs f) (eY'F hs (ν.1 i.succ - f)) := by
  rw [cup2Local_apply, map_one, one_apply_eq_self]; rfl

end Cup2

/-! ### Dual bases for the second trace form -/

section DualBases2

variable [IsDomain k]

/-- `∑_{f ≤ a'} (-1)^{a'-f} tr'(ξ^{r+f}) e_{a'-f}(Y') = ξ^r` (for every `r`). -/
lemma key_dual' (r : ℕ) :
    ∑ f ∈ Finset.range (ν.1 i.succ + 1), (-1) ^ (ν.1 i.succ - f) *
      trP' hs (X hs.q ^ (r + f) : MvPolynomial (Fin m) k) * esymmOn hs.Yb' (ν.1 i.succ - f) =
      X hs.q ^ r := by
  set a := ν.1 i.succ with ha
  have hXc := hs.card_Yb'
  rw [← Finset.sum_range_reflect]
  have e1 : ∀ j ∈ Finset.range (a + 1), (-1) ^ (a - (a + 1 - 1 - j)) *
      trP' hs (X hs.q ^ (r + (a + 1 - 1 - j)) : MvPolynomial (Fin m) k) *
        esymmOn hs.Yb' (a - (a + 1 - 1 - j)) =
      (-1) ^ j * esymmOn hs.Yb' j * (if j ≤ r then hsymmOn hs.Yb (r - j) else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show a - (a + 1 - 1 - j) = j by omega, trP'_X_pow, ← ha]
    by_cases hjr : j ≤ r
    · rw [ite_eq_left (by omega), ite_eq_left hjr, show r + (a + 1 - 1 - j) - a = r - j by omega]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right hjr]; ring
  rw [Finset.sum_congr rfl e1, ← sum_esymmOn_mul_hsymmOn_insert hs.q_notMem_Yb' r, hs.insert_Yb']
  have e2 : ∑ j ∈ Finset.range (r + 1), (-1) ^ j * esymmOn hs.Yb' j * hsymmOn hs.Yb (r - j) =
      ∑ j ∈ Finset.range (r + 1), (-1) ^ j * esymmOn hs.Yb' j *
        (if j ≤ r then hsymmOn hs.Yb (r - j) else (0 : MvPolynomial (Fin m) k)) :=
    Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [ite_eq_left (by omega)]
  rw [e2, sum_range_eq_of_eq_zero _ (show a + 1 ≤ a + 1 + r + 1 by omega) (fun j hj _ => by
      rw [esymmOn_eq_zero_of_card_lt _ (by omega), mul_zero, zero_mul]),
    sum_range_eq_of_eq_zero _ (show r + 1 ≤ a + 1 + r + 1 by omega) (fun j hj _ => by
      rw [ite_eq_right (by omega), mul_zero])]

/-- **First dual-basis identity for `tr'`**:
`c = ∑_{f=0}^{a'} (-1)^{a'-f} tr'(c ξ^f) e_{a'-f}(Y')` for all `c ∈ R^{L(μ) ∩ L(ν)}`. -/
theorem dual_basis_left' {c : MvPolynomial (Fin m) k} (hc : c ∈ invariants k m (L μ ∩ L ν)) :
    ∑ f ∈ Finset.range (ν.1 i.succ + 1), (-1) ^ (ν.1 i.succ - f) *
      trP' hs (c * X hs.q ^ f) * esymmOn hs.Yb' (ν.1 i.succ - f) = c := by
  set a := ν.1 i.succ with ha
  have hcs := sum_coeffs hs.singlesOut_mu' hs.card_blockOf_mu hc
  set co := coeffs (L μ) (L μ ∩ L ν) hs.q (ν.1 i.succ + 1) c
  have hco : ∀ r, co r ∈ invariants k m (L μ) := fun r => coeffs_mem _ _
  have e1 : ∀ f, trP' hs (c * X hs.q ^ f) =
      ∑ r : Fin (a + 1), co r * trP' hs (X hs.q ^ ((r : ℕ) + f)) := by
    intro f
    conv_lhs => rw [hcs]
    rw [Finset.sum_mul, trP'_sum hs _ _ fun r _ => mul_mem (mul_mem (StepRel.mem_F_of_mu (hco r))
      (pow_mem hs.X_mem_F _)) (pow_mem hs.X_mem_F _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, ← pow_add, trP'_mul_left hs (hco r) (pow_mem hs.X_mem_F _)]
  simp_rw [e1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [hcs]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← key_dual' hs r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-- **Second dual-basis identity for `tr'`**:
`c = ∑_{f=0}^{a'} (-1)^{a'-f} ξ^f tr'(e_{a'-f}(Y') c)` for all `c ∈ R^{L(μ) ∩ L(ν)}`. -/
theorem dual_basis_right' {c : MvPolynomial (Fin m) k} (hc : c ∈ invariants k m (L μ ∩ L ν)) :
    ∑ f ∈ Finset.range (ν.1 i.succ + 1), (-1) ^ (ν.1 i.succ - f) *
      X hs.q ^ f * trP' hs (esymmOn hs.Yb' (ν.1 i.succ - f) * c) = c := by
  set a := ν.1 i.succ with ha
  have hm1 : ∀ j : ℕ, ((-1) ^ j : MvPolynomial (Fin m) k) ∈ invariants k m (L μ) :=
    fun j => pow_mem (neg_mem (one_mem _)) j
  have heY : ∀ j, esymmOn hs.Yb' j ∈ invariants k m (L μ ∩ L ν) :=
    fun j => StepRel.mem_F_of_nu (hs.esymmOn_Yb'_mem j)
  set S := ∑ f ∈ Finset.range (a + 1), (-1) ^ (a - f) *
      X hs.q ^ f * trP' hs (esymmOn hs.Yb' (a - f) * c) with hS
  have hSmem : S ∈ invariants k m (L μ ∩ L ν) := Subalgebra.sum_mem _ fun f _ =>
    mul_mem (mul_mem (StepRel.mem_F_of_mu (hm1 _)) (pow_mem hs.X_mem_F _))
      (StepRel.mem_F_of_mu (trP'_mem hs _))
  have htr : ∀ g, trP' hs ((S - c) * X hs.q ^ g) = 0 := by
    intro g
    have h1 : trP' hs (S * X hs.q ^ g) = ∑ f ∈ Finset.range (a + 1), (-1) ^ (a - f) *
        trP' hs (esymmOn hs.Yb' (a - f) * c) * trP' hs (X hs.q ^ g * X hs.q ^ f) := by
      rw [hS, Finset.sum_mul, trP'_sum hs _ _ fun f _ => mul_mem (mul_mem (mul_mem
        (StepRel.mem_F_of_mu (hm1 _)) (pow_mem hs.X_mem_F _)) (StepRel.mem_F_of_mu (trP'_mem hs _)))
        (pow_mem hs.X_mem_F _)]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [show (-1) ^ (a - f) * X hs.q ^ f * trP' hs (esymmOn hs.Yb' (a - f) * c) * X hs.q ^ g =
        ((-1) ^ (a - f) * trP' hs (esymmOn hs.Yb' (a - f) * c)) * (X hs.q ^ g * X hs.q ^ f) by ring,
        trP'_mul_left hs (mul_mem (hm1 _) (trP'_mem hs _)) (mul_mem (pow_mem hs.X_mem_F _)
          (pow_mem hs.X_mem_F _))]
    have h2 : trP' hs (c * X hs.q ^ g) = ∑ f ∈ Finset.range (a + 1), (-1) ^ (a - f) *
        trP' hs (esymmOn hs.Yb' (a - f) * c) * trP' hs (X hs.q ^ g * X hs.q ^ f) := by
      conv_lhs => rw [← dual_basis_left' hs (pow_mem hs.X_mem_F g)]
      rw [Finset.mul_sum, trP'_sum hs _ _ fun f _ => mul_mem hc (mul_mem (mul_mem
        (StepRel.mem_F_of_mu (hm1 _)) (StepRel.mem_F_of_mu (trP'_mem hs _))) (heY _))]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [show c * ((-1) ^ (a - f) * trP' hs (X hs.q ^ g * X hs.q ^ f) * esymmOn hs.Yb' (a - f)) =
        ((-1) ^ (a - f) * trP' hs (X hs.q ^ g * X hs.q ^ f)) * (esymmOn hs.Yb' (a - f) * c) by ring,
        trP'_mul_left hs (mul_mem (hm1 _) (trP'_mem hs _)) (mul_mem (heY _) hc)]
      ring
    rw [sub_mul, sub_eq_add_neg, ← neg_one_mul (c * _)]
    rw [trP'_add hs (mul_mem hSmem (pow_mem hs.X_mem_F _))
      (mul_mem (StepRel.mem_F_of_mu (neg_mem (one_mem _))) (mul_mem hc (pow_mem hs.X_mem_F _))),
      trP'_mul_left hs (neg_mem (one_mem _)) (mul_mem hc (pow_mem hs.X_mem_F _)), h1, h2]
    ring
  have := dual_basis_left' hs (sub_mem hSmem hc)
  rw [Finset.sum_eq_zero fun f _ => by rw [htr, mul_zero, zero_mul]] at this
  exact (sub_eq_zero.1 this.symm)

end DualBases2

/-! ### The zigzag identities and the second adjunction -/

section Zigzag2

variable [IsDomain k]

open GrBimod

/-- **Zigzag** for `F_i(ν) = Bim k ν μ` (the right adjoint of the second adjunction):
on elements `c ↦ ∑_f (-1)^{a'-f} tr'(c ξ^f) e_{a'-f}(Y') = c` (`dual_basis_left'`). -/
theorem zigzagF2 : (ρ_ (Bim k ν μ)).inv ≫ Bim k ν μ ◁ cup2Local hs ≫
    (α_ (Bim k ν μ) (Bim k μ ν) (Bim k ν μ)).inv ≫ cap2Local hs ▷ Bim k ν μ ≫
      (λ_ (Bim k ν μ)).hom = 𝟙 (Bim k ν μ) := by
  apply GrBimod.hom_ext_apply
  intro x
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.rightUnitor_inv_toLin,
    GrAlg.whiskerLeft_toLin_tmul, cup2Local_one, tmul_sum_right, tmul_smul_right, map_sum,
    map_smul, GrAlg.associator_inv_toLin_tmul, GrAlg.whiskerRight_toLin_tmul,
    GrAlg.leftUnitor_hom_toLin_tmul, GrAlg.id₂_toLin, LinearMap.id_apply]
  apply ringBimod.ext
  simp only [ringBimod.val_sum, ringBimod.val_smul, ringBimod.val_lact, coe_cap2Local_tmul, zE,
    eY'F, ringBimod.val_mk]
  conv_rhs => rw [← dual_basis_left' hs (ringBimod.val_mem x)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_eq_C_mul, map_pow, map_neg, map_one]
  ring

/-- **Zigzag** for `E_i(μ) = Bim k μ ν` (the left adjoint of the second adjunction):
on elements `c ↦ ∑_f (-1)^{a'-f} ξ^f tr'(e_{a'-f}(Y') c) = c` (`dual_basis_right'`). -/
theorem zigzagE2 : (λ_ (Bim k μ ν)).inv ≫ cup2Local hs ▷ Bim k μ ν ≫
    (α_ (Bim k μ ν) (Bim k ν μ) (Bim k μ ν)).hom ≫ Bim k μ ν ◁ cap2Local hs ≫
      (ρ_ (Bim k μ ν)).hom = 𝟙 (Bim k μ ν) := by
  apply GrBimod.hom_ext_apply
  intro y
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.leftUnitor_inv_toLin,
    GrAlg.whiskerRight_toLin_tmul, cup2Local_one, tmul_sum_left, tmul_smul_left, map_sum,
    map_smul, GrAlg.associator_hom_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul,
    GrAlg.rightUnitor_hom_toLin_tmul, GrAlg.id₂_toLin, LinearMap.id_apply]
  apply ringBimod.ext
  simp only [ringBimod.val_sum, ringBimod.val_smul, ringBimod.val_ract, coe_cap2Local_tmul, zE,
    eY'F, ringBimod.val_mk]
  conv_rhs => rw [← dual_basis_right' hs (StepRel.mem_F_iff.2 (ringBimod.val_mem y))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_eq_C_mul, map_pow, map_neg, map_one]
  ring

lemma leftZigzag2_eq : leftZigzag (cup2Local (k := k) hs) (cap2Local hs) =
    (cup2Local hs ▷ Bim k μ ν ≫ (α_ _ _ _).hom ≫ Bim k μ ν ◁ cap2Local hs) := by
  simp [bicategoricalComp]

lemma rightZigzag2_eq : rightZigzag (cup2Local (k := k) hs) (cap2Local hs) =
    (Bim k ν μ ◁ cup2Local hs ≫ (α_ _ _ _).inv ≫ cap2Local hs ▷ Bim k ν μ) := by
  simp [bicategoricalComp]

/-- **The second adjunction** `E_i(μ) ⊣ F_i(ν)` in the bicategory `GrAlg k` (i.e. `F_i ⊣ E_i`
in the paper's right-to-left composition convention), with unit `cup2Local` and counit
`cap2Local`.  Grading shifts are ignored (the unit and counit have degrees `2 ν_{i+1}` and
`-2 ν_{i+1}`, `ν_{i+1} = μ_{i+1} - 1`). -/
noncomputable def adjunction2 : Bicategory.Adjunction (Bim k μ ν) (Bim k ν μ) where
  unit := cup2Local hs
  counit := cap2Local hs
  left_triangle := by
    rw [leftZigzag2_eq]
    calc _ = (λ_ _).hom ≫ ((λ_ (Bim k μ ν)).inv ≫ cup2Local hs ▷ Bim k μ ν ≫
          (α_ (Bim k μ ν) (Bim k ν μ) (Bim k μ ν)).hom ≫ Bim k μ ν ◁ cap2Local hs ≫
          (ρ_ (Bim k μ ν)).hom) ≫ (ρ_ _).inv := by simp
      _ = _ := by rw [zigzagE2, Category.id_comp]
  right_triangle := by
    rw [rightZigzag2_eq]
    calc _ = (ρ_ _).hom ≫ ((ρ_ (Bim k ν μ)).inv ≫ Bim k ν μ ◁ cup2Local hs ≫
          (α_ (Bim k ν μ) (Bim k μ ν) (Bim k ν μ)).inv ≫ cap2Local hs ▷ Bim k ν μ ≫
          (λ_ (Bim k ν μ)).hom) ≫ (λ_ _).inv := by simp
      _ = _ := by rw [zigzagF2, Category.id_comp]

@[simp] lemma adjunction2_unit : (adjunction2 (k := k) hs).unit = cup2Local hs := rfl

@[simp] lemma adjunction2_counit : (adjunction2 (k := k) hs).counit = cap2Local hs := rfl

end Zigzag2

end KLLocal

end CatSW

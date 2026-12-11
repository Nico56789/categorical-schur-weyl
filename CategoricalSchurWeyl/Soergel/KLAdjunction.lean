/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLLocal

/-!
# The unit of the local Khovanov–Lauda adjunction and the zigzag identities (paper, §5.2)

Continuation of `CatSW.Soergel.KLLocal`: for a step `ν = μ + α_i`,

* `CatSW.KLLocal.Δ` : `∑_{f=0}^{a} (-1)^{a-f} ξ^f ⊗ e_{a-f}(X) ∈ F_i(ν) ⊗ E_i(μ)`, which is central
  (`CatSW.KLLocal.mulL_Δ`, `CatSW.KLLocal.lact_Δ`);
* `CatSW.KLLocal.cupLocal : 𝟙 _ ⟶ Bim k ν μ ≫ Bim k μ ν`, the image of the unit `η_i 1_μ`
  (degree `2 μ_i`);
* the dual-basis identities and the zigzag identities, and the adjunction
  `Bim k ν μ ⊣ Bim k μ ν` with unit `cupLocal` and counit `capLocal`.
-/

@[expose] public section

open MvPolynomial CategoryTheory Bicategory

namespace CatSW

universe u

open WeakComp

namespace KLLocal

variable {k : Type u} [CommRing k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}
  (hs : StepRel i μ ν)

open ringBimod

/-! ### The unit -/

section Cup

open GrBimod

variable (μ ν) in
/-- Left multiplication by `c ∈ R^{L(μ) ∩ L(ν)}` on the first factor of `F_i(ν) ⊗ E_i(μ)`. -/
noncomputable def mulL (c : MvPolynomial (Fin m) k) (hc : c ∈ invariants k m (L μ ∩ L ν)) :
    tensor (Bim k ν μ) (Bim k μ ν) →ₗ[k] tensor (Bim k ν μ) (Bim k μ ν) :=
  tensorMap (ringBimod.mulLin c hc) LinearMap.id (fun b x => ringBimod.mulLin_ract c hc b x)
    (fun _ _ => rfl)

variable (μ ν) in
/-- Multiplication by `c ∈ R^{L(ν) ∩ L(μ)}` on the second factor of `F_i(ν) ⊗ E_i(μ)`. -/
noncomputable def mulR (c : MvPolynomial (Fin m) k) (hc : c ∈ invariants k m (L ν ∩ L μ)) :
    tensor (Bim k ν μ) (Bim k μ ν) →ₗ[k] tensor (Bim k ν μ) (Bim k μ ν) :=
  tensorMap LinearMap.id (ringBimod.mulLin c hc) (fun _ _ => rfl)
    (fun b y => ringBimod.mulLin_lact c hc b y)

@[simp] lemma mulL_tmul (c : MvPolynomial (Fin m) k) (hc) (x : Bim k ν μ) (y : Bim k μ ν) :
    mulL μ ν c hc (tmul x y) = tmul (ringBimod.mulLin c hc x) y := rfl

@[simp] lemma mulR_tmul (c : MvPolynomial (Fin m) k) (hc) (x : Bim k ν μ) (y : Bim k μ ν) :
    mulR μ ν c hc (tmul x y) = tmul x (ringBimod.mulLin c hc y) := rfl

lemma mulL_mulR (c d : MvPolynomial (Fin m) k) (hc hd) (t : tensor (Bim k ν μ) (Bim k μ ν)) :
    mulL μ ν c hc (mulR μ ν d hd t) = mulR μ ν d hd (mulL μ ν c hc t) := by
  have : mulL μ ν c hc ∘ₗ mulR μ ν d hd = mulR μ ν d hd ∘ₗ mulL μ ν c hc :=
    tensor_ext fun x y => rfl
  exact LinearMap.congr_fun this t

lemma mulL_mul (c d : MvPolynomial (Fin m) k) (hc hd) (t : tensor (Bim k ν μ) (Bim k μ ν)) :
    mulL μ ν (c * d) (mul_mem hc hd) t = mulL μ ν c hc (mulL μ ν d hd t) := by
  have : mulL μ ν (c * d) (mul_mem hc hd) = mulL μ ν c hc ∘ₗ mulL μ ν d hd :=
    tensor_ext fun x y => by
      simp only [mulL_tmul, LinearMap.comp_apply]
      congr 1
      exact ringBimod.ext (by simp [mul_assoc])
  exact LinearMap.congr_fun this t

lemma mulR_mul (c d : MvPolynomial (Fin m) k) (hc hd) (t : tensor (Bim k ν μ) (Bim k μ ν)) :
    mulR μ ν (c * d) (mul_mem hc hd) t = mulR μ ν c hc (mulR μ ν d hd t) := by
  have : mulR μ ν (c * d) (mul_mem hc hd) = mulR μ ν c hc ∘ₗ mulR μ ν d hd :=
    tensor_ext fun x y => by
      simp only [mulR_tmul, LinearMap.comp_apply]
      congr 1
      exact ringBimod.ext (by simp [mul_assoc])
  exact LinearMap.congr_fun this t

lemma mulL_add (c d : MvPolynomial (Fin m) k) (hc hd) (t : tensor (Bim k ν μ) (Bim k μ ν)) :
    mulL μ ν (c + d) (add_mem hc hd) t = mulL μ ν c hc t + mulL μ ν d hd t := by
  have : mulL μ ν (c + d) (add_mem hc hd) = mulL μ ν c hc + mulL μ ν d hd :=
    tensor_ext fun x y => by
      simp only [mulL_tmul, LinearMap.add_apply, ← tmul_add_left]
      congr 1
      exact ringBimod.ext (by simp [add_mul])
  exact LinearMap.congr_fun this t

lemma mulR_add (c d : MvPolynomial (Fin m) k) (hc hd) (t : tensor (Bim k ν μ) (Bim k μ ν)) :
    mulR μ ν (c + d) (add_mem hc hd) t = mulR μ ν c hc t + mulR μ ν d hd t := by
  have : mulR μ ν (c + d) (add_mem hc hd) = mulR μ ν c hc + mulR μ ν d hd :=
    tensor_ext fun x y => by
      simp only [mulR_tmul, LinearMap.add_apply, ← tmul_add_right]
      congr 1
      exact ringBimod.ext (by simp [add_mul])
  exact LinearMap.congr_fun this t

lemma mulL_congr {c d : MvPolynomial (Fin m) k} (h : c = d) (hc hd) :
    mulL μ ν c hc = mulL μ ν d hd := by subst h; rfl

lemma mulR_congr {c d : MvPolynomial (Fin m) k} (h : c = d) (hc hd) :
    mulR μ ν c hc = mulR μ ν d hd := by subst h; rfl

lemma mulL_C (r : k) (hc) (t : tensor (Bim k ν μ) (Bim k μ ν)) :
    mulL μ ν (C r) hc t = r • t := by
  have : mulL μ ν (C r) hc = r • LinearMap.id :=
    tensor_ext fun x y => by
      simp only [mulL_tmul, LinearMap.smul_apply, LinearMap.id_apply, ← tmul_smul_left]
      congr 1
      exact ringBimod.ext (by simp [smul_eq_C_mul])
  exact LinearMap.congr_fun this t

lemma mulR_C (r : k) (hc) (t : tensor (Bim k ν μ) (Bim k μ ν)) :
    mulR μ ν (C r) hc t = r • t := by
  have : mulR μ ν (C r) hc = r • LinearMap.id :=
    tensor_ext fun x y => by
      simp only [mulR_tmul, LinearMap.smul_apply, LinearMap.id_apply, ← tmul_smul_right]
      congr 1
      exact ringBimod.ext (by simp [smul_eq_C_mul])
  exact LinearMap.congr_fun this t

/-- Elements of the middle ring `R^{L(ν)}` can be moved across the tensor product. -/
lemma mulL_eq_mulR {s : MvPolynomial (Fin m) k} (hsν : s ∈ invariants k m (L ν)) (hc hd)
    (t : tensor (Bim k ν μ) (Bim k μ ν)) : mulL μ ν s hc t = mulR μ ν s hd t := by
  have : mulL μ ν s hc = mulR μ ν s hd :=
    tensor_ext fun x y => by
      simp only [mulL_tmul, mulR_tmul]
      have h1 := tmul_ract (M := Bim k ν μ) (N := Bim k μ ν) (Rinv.mk s hsν) x y
      convert h1 using 2 <;> exact ringBimod.ext (by simp [mul_comm])
  exact LinearMap.congr_fun this t

lemma lact_eq_mulL (p : Rinv k m (L μ)) (t : tensor (Bim k ν μ) (Bim k μ ν)) :
    (tensor (Bim k ν μ) (Bim k μ ν)).lact p t =
      mulL μ ν (Rinv.toPoly p) (StepRel.mem_F_of_mu (Rinv.coe_mem p)) t := by
  induction t using tensor_induction with
  | tmul x y => rfl
  | add t t' ht ht' => rw [map_add, map_add, ht, ht']
  | zero => rw [map_zero, map_zero]

lemma ract_eq_mulR (p : Rinv k m (L μ)) (t : tensor (Bim k ν μ) (Bim k μ ν)) :
    (tensor (Bim k ν μ) (Bim k μ ν)).ract p t =
      mulR μ ν (Rinv.toPoly p) (StepRel.mem_E_of_mu (Rinv.coe_mem p)) t := by
  induction t using tensor_induction with
  | tmul x y =>
    rw [tensor_ract_tmul, mulR_tmul]
    congr 1
  | add t t' ht ht' => rw [map_add, map_add, ht, ht']
  | zero => rw [map_zero, map_zero]

/-- The element `e_j(Z)` of `E_i(μ)`, `Z` the `i`-th block of `ν`. -/
noncomputable def eZE (j : ℕ) : Bim k μ ν :=
  ringBimod.mk _ _ (esymmOn hs.Zb j) (StepRel.mem_E_of_nu (hs.esymmOn_Zb_mem j))

/-- The element `Δ = ∑_{f=0}^{a} (-1)^{a-f} ξ^f ⊗ e_{a-f}(X) ∈ F_i(ν) ⊗_{R^{L(ν)}} E_i(μ)`. -/
noncomputable def Δ : tensor (Bim k ν μ) (Bim k μ ν) :=
  ∑ f ∈ Finset.range (μ.1 i.castSucc + 1),
    ((-1 : k) ^ (μ.1 i.castSucc - f)) • tmul (zF hs f) (eXE hs (μ.1 i.castSucc - f))

lemma vieta_Zb : (X hs.q ^ (μ.1 i.castSucc + 1) : MvPolynomial (Fin m) k) =
    ∑ f ∈ Finset.range (μ.1 i.castSucc + 1),
      (-1) ^ (μ.1 i.castSucc - f) * (X hs.q ^ f * esymmOn hs.Zb (μ.1 i.castSucc + 1 - f)) := by
  have h := X_pow_add_card (k := k) hs.q_mem_Zb 0
  rw [hs.card_Zb, zero_add] at h
  rw [h, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show μ.1 i.castSucc + 1 - 1 - j = μ.1 i.castSucc - j by omega]
  rw [show μ.1 i.castSucc + 1 - 1 - (μ.1 i.castSucc - j) = j by omega,
    show μ.1 i.castSucc - j + 1 = μ.1 i.castSucc + 1 - j by omega]
  ring

/-- `ξ_L Δ = ξ_R Δ`. -/
theorem mulL_X_Δ : mulL μ ν (X hs.q) hs.X_mem_F (Δ (k := k) hs) =
    mulR μ ν (X hs.q) hs.X_mem_E (Δ hs) := by
  set a := μ.1 i.castSucc with ha
  have hXcard := hs.card_Xb
  -- multiplication of the factors by `ξ`
  have hzF : ∀ p, ringBimod.mulLin (X hs.q) hs.X_mem_F (zF (k := k) hs p) = zF hs (p + 1) :=
    fun p => ringBimod.ext (by simp [zF, pow_succ, mul_comm])
  have heX : ∀ j, ringBimod.mulLin (X hs.q) hs.X_mem_E (eXE (k := k) hs j) =
      eZE hs (j + 1) - eXE hs (j + 1) := fun j => ringBimod.ext (by
    simp only [ringBimod.val_mulLin, eXE, eZE, ringBimod.val_sub, ringBimod.val_mk]
    rw [← hs.insert_Xb, esymmOn_insert hs.q_notMem_Xb]; ring)
  -- moving `e_j(Z)` across
  have hZ : ∀ f j, tmul (zF (k := k) hs f) (eZE hs j) =
      tmul (ringBimod.mk _ _ (X hs.q ^ f * esymmOn hs.Zb j)
        (mul_mem (pow_mem hs.X_mem_F f) (StepRel.mem_F_of_nu (hs.esymmOn_Zb_mem j))))
        (eXE hs 0) := by
    intro f j
    have h1 := tmul_ract (M := Bim k ν μ) (N := Bim k μ ν) (Rinv.mk _ (hs.esymmOn_Zb_mem j))
      (zF hs f) (eXE hs 0)
    convert h1.symm using 2 <;> exact ringBimod.ext (by simp [zF, eZE, eXE])
  have hv : zF (k := k) hs (a + 1) = ∑ f ∈ Finset.range (a + 1), ((-1 : k) ^ (a - f)) •
      ringBimod.mk _ _ (X hs.q ^ f * esymmOn hs.Zb (a + 1 - f))
        (mul_mem (pow_mem hs.X_mem_F f) (StepRel.mem_F_of_nu (hs.esymmOn_Zb_mem _))) :=
    ringBimod.ext (by
      simp only [zF, ringBimod.val_mk, ringBimod.val_sum, ringBimod.val_smul]
      rw [vieta_Zb]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [smul_eq_C_mul]; simp [ha])
  -- the telescoping sum
  let G : ℕ → tensor (Bim k ν μ) (Bim k μ ν) := fun f =>
    ((-1 : k) ^ (a + 1 - f)) • tmul (zF hs f) (eXE hs (a + 1 - f))
  have hL : mulL μ ν (X hs.q) hs.X_mem_F (Δ hs) = ∑ f ∈ Finset.range (a + 1), G (f + 1) := by
    simp only [Δ, map_sum, map_smul, mulL_tmul, hzF, G]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mem_range] at hf
    rw [show a + 1 - (f + 1) = a - f by omega]
  have hR : mulR μ ν (X hs.q) hs.X_mem_E (Δ hs) = G (a + 1) + ∑ f ∈ Finset.range (a + 1), G f := by
    simp only [Δ, map_sum, map_smul, mulR_tmul, heX, tmul_sub_right, smul_sub,
      Finset.sum_sub_distrib, G, hZ]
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
    rw [show eXE (k := k) hs (a + 1 - 0) = 0 from ringBimod.ext (by
      simp only [eXE, val_mk, val_zero]
      exact esymmOn_eq_zero_of_card_lt _ (by omega)),
      tmul_zero_right, smul_zero]
  rw [hL, hR, add_comm (G (a + 1)), ← Finset.sum_range_succ, Finset.sum_range_succ' G (a + 1), h0,
    add_zero]

variable [IsDomain k]

/-- The subalgebra of `c ∈ R^{L(μ) ∩ L(ν)}` with `c_L Δ = c_R Δ`. -/
noncomputable def centralizer : Subalgebra k (MvPolynomial (Fin m) k) where
  carrier := {c | c ∈ invariants k m (L μ ∩ L ν) ∧
    ∀ hc hc', mulL μ ν c hc (Δ (k := k) hs) = mulR μ ν c hc' (Δ hs)}
  mul_mem' := by
    rintro c d ⟨hc, hc'⟩ ⟨hd, hd'⟩
    refine ⟨mul_mem hc hd, fun h1 h2 => ?_⟩
    rw [mulL_mul c d hc hd, hd' hd (StepRel.mem_F_iff.1 hd), mulL_mulR,
      hc' hc (StepRel.mem_F_iff.1 hc), ← mulR_mul, mulR_congr (mul_comm d c)]
  add_mem' := by
    rintro c d ⟨hc, hc'⟩ ⟨hd, hd'⟩
    refine ⟨add_mem hc hd, fun h1 h2 => ?_⟩
    rw [mulL_add c d hc hd, mulR_add c d (StepRel.mem_F_iff.1 hc) (StepRel.mem_F_iff.1 hd),
      hc' hc, hd' hd]
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, fun h1 h2 =>
    (mulL_C r h1 _).trans (mulR_C r h2 _).symm⟩

/-- **`Δ` is central**: `c_L Δ = c_R Δ` for every `c ∈ R^{L(μ) ∩ L(ν)}`. -/
theorem mulL_Δ {c : MvPolynomial (Fin m) k} (hc : c ∈ invariants k m (L μ ∩ L ν)) (hc') :
    mulL μ ν c hc (Δ (k := k) hs) = mulR μ ν c hc' (Δ hs) := by
  suffices h : c ∈ centralizer (k := k) hs from h.2 hc hc'
  have hν : ∀ s ∈ invariants k m (L ν), s ∈ centralizer (k := k) hs := fun s hsν =>
    ⟨StepRel.mem_F_of_nu hsν, fun h1 h2 => mulL_eq_mulR hsν h1 h2 _⟩
  have hX : X hs.q ∈ centralizer (k := k) hs := ⟨hs.X_mem_F, fun _ _ => mulL_X_Δ hs⟩
  rw [sum_coeffs hs.singlesOut_nu hs.card_Zb hc]
  exact Subalgebra.sum_mem _ fun r _ => mul_mem (hν _ (coeffs_mem _ _)) (pow_mem hX _)

/-- **`Δ` is central**: `p Δ = Δ p` for every `p ∈ R^{L(μ)}`. -/
theorem lact_Δ (p : Rinv k m (L μ)) :
    (tensor (Bim k ν μ) (Bim k μ ν)).lact p (Δ hs) =
      (tensor (Bim k ν μ) (Bim k μ ν)).ract p (Δ hs) := by
  rw [lact_eq_mulL, ract_eq_mulR, mulL_Δ]

omit [IsDomain k] in
lemma Δ_mem_deg : Δ (k := k) hs ∈ (tensor (Bim k ν μ) (Bim k μ ν)).deg
    (2 * (μ.1 i.castSucc : ℤ)) := by
  refine Submodule.sum_mem _ fun f hf => Submodule.smul_mem _ _ (tmul_mem_deg' (i := 2 * f)
    (j := 2 * ((μ.1 i.castSucc - f : ℕ) : ℤ)) ?_ ?_ ?_)
  · exact ringBimod.mem_deg.2 (by
      simp only [zF, ringBimod.val_mk]
      exact mem_polyDeg_two_mul.2 (isHomogeneous_X_pow _ _))
  · exact ringBimod.mem_deg.2 (by
      simp only [eXE, ringBimod.val_mk]
      exact mem_polyDeg_two_mul.2 (esymmOn_isHomogeneous _ _))
  · rw [Finset.mem_range] at hf
    push_cast [show f ≤ μ.1 i.castSucc by omega]
    ring

/-- The unit as a `k`-linear map `p ↦ p Δ`. -/
noncomputable def cupLin : Rinv k m (L μ) →ₗ[k] tensor (Bim k ν μ) (Bim k μ ν) :=
  (LinearMap.applyₗ (Δ hs)).comp (tensor (Bim k ν μ) (Bim k μ ν)).lact.toLinearMap

omit [IsDomain k] in
@[simp] lemma cupLin_apply (p : Rinv k m (L μ)) :
    cupLin hs p = (tensor (Bim k ν μ) (Bim k μ ν)).lact p (Δ hs) := rfl

/-- **The unit** `𝕍(η_i 1_μ) : R^{L(μ)} → F_i(ν) ⊗_{R^{L(ν)}} E_i(μ)`,
`1 ↦ ∑_{f=0}^{a} (-1)^{a-f} ξ'^f ⊗ e_{a-f}(X)`, homogeneous of degree `2 μ_i`. -/
noncomputable def cupLocal : 𝟙 (Rinv k m (L μ)) ⟶ Bim k ν μ ≫ Bim k μ ν :=
  GrBimod.Hom.ofHomogeneous (M := GrBimod.regular' _) (N := tensor (Bim k ν μ) (Bim k μ ν))
    (cupLin hs) (2 * (μ.1 i.castSucc : ℤ))
    ⟨fun a p => by
      show (tensor (Bim k ν μ) (Bim k μ ν)).lact (a * p) (Δ hs) =
        (tensor (Bim k ν μ) (Bim k μ ν)).lact a ((tensor (Bim k ν μ) (Bim k μ ν)).lact p (Δ hs))
      rw [map_mul]; rfl,
     fun b p => by
      show (tensor (Bim k ν μ) (Bim k μ ν)).lact (b * p) (Δ hs) =
        (tensor (Bim k ν μ) (Bim k μ ν)).ract b ((tensor (Bim k ν μ) (Bim k μ ν)).lact p (Δ hs))
      rw [← GrBimod.lact_ract, ← lact_Δ, mul_comm, map_mul]; rfl⟩
    (fun _d p hp => by
      simp only [cupLin_apply]
      exact (tensor (Bim k ν μ) (Bim k μ ν)).lact_mem hp (Δ_mem_deg hs))

lemma cupLocal_isHomogeneous :
    (cupLocal (k := k) hs).IsHomogeneous (2 * (μ.1 i.castSucc : ℤ)) :=
  fun _ _ hp => (tensor (Bim k ν μ) (Bim k μ ν)).lact_mem hp (Δ_mem_deg hs)

@[simp] lemma cupLocal_apply (p : Rinv k m (L μ)) :
    (cupLocal hs).toLin p = (tensor (Bim k ν μ) (Bim k μ ν)).lact p (Δ hs) := rfl

/-- The paper's formula for the unit: `1 ↦ ∑_{f=0}^{a} (-1)^{a-f} ξ'^f ⊗ e_{a-f}(X)`. -/
theorem cupLocal_one : (cupLocal (k := k) hs).toLin (1 : Rinv k m (L μ)) =
    ∑ f ∈ Finset.range (μ.1 i.castSucc + 1),
      ((-1 : k) ^ (μ.1 i.castSucc - f)) • tmul (zF hs f) (eXE hs (μ.1 i.castSucc - f)) := by
  rw [cupLocal_apply, map_one, one_apply_eq_self]; rfl

end Cup


/-! ### Dual bases for the trace form -/

section DualBases

variable [IsDomain k]

/-- `∑_{f ≤ a} (-1)^{a-f} tr(ξ^{r+f}) e_{a-f}(X) = ξ^r` (for every `r`). -/
lemma key_dual (r : ℕ) :
    ∑ f ∈ Finset.range (μ.1 i.castSucc + 1), (-1) ^ (μ.1 i.castSucc - f) *
      trP hs (X hs.q ^ (r + f) : MvPolynomial (Fin m) k) * esymmOn hs.Xb (μ.1 i.castSucc - f) =
      X hs.q ^ r := by
  set a := μ.1 i.castSucc with ha
  have hXc := hs.card_Xb
  rw [← Finset.sum_range_reflect]
  have e1 : ∀ j ∈ Finset.range (a + 1), (-1) ^ (a - (a + 1 - 1 - j)) *
      trP hs (X hs.q ^ (r + (a + 1 - 1 - j)) : MvPolynomial (Fin m) k) *
        esymmOn hs.Xb (a - (a + 1 - 1 - j)) =
      (-1) ^ j * esymmOn hs.Xb j * (if j ≤ r then hsymmOn hs.Zb (r - j) else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show a - (a + 1 - 1 - j) = j by omega, trP_X_pow, ← ha]
    by_cases hjr : j ≤ r
    · rw [ite_eq_left (by omega), ite_eq_left hjr, show r + (a + 1 - 1 - j) - a = r - j by omega]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right hjr]; ring
  rw [Finset.sum_congr rfl e1, ← sum_esymmOn_mul_hsymmOn_insert hs.q_notMem_Xb r, hs.insert_Xb]
  have e2 : ∑ j ∈ Finset.range (r + 1), (-1) ^ j * esymmOn hs.Xb j * hsymmOn hs.Zb (r - j) =
      ∑ j ∈ Finset.range (r + 1), (-1) ^ j * esymmOn hs.Xb j *
        (if j ≤ r then hsymmOn hs.Zb (r - j) else (0 : MvPolynomial (Fin m) k)) :=
    Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [ite_eq_left (by omega)]
  rw [e2, sum_range_eq_of_eq_zero _ (show a + 1 ≤ a + 1 + r + 1 by omega) (fun j hj _ => by
      rw [esymmOn_eq_zero_of_card_lt _ (by omega), mul_zero, zero_mul]),
    sum_range_eq_of_eq_zero _ (show r + 1 ≤ a + 1 + r + 1 by omega) (fun j hj _ => by
      rw [ite_eq_right (by omega), mul_zero])]

/-- **First dual-basis identity** (zigzag (Z1) on elements):
`c = ∑_{f=0}^{a} (-1)^{a-f} tr(c ξ^f) e_{a-f}(X)` for all `c ∈ R^{L(ν) ∩ L(μ)}`. -/
theorem dual_basis_left {c : MvPolynomial (Fin m) k} (hc : c ∈ invariants k m (L ν ∩ L μ)) :
    ∑ f ∈ Finset.range (μ.1 i.castSucc + 1), (-1) ^ (μ.1 i.castSucc - f) *
      trP hs (c * X hs.q ^ f) * esymmOn hs.Xb (μ.1 i.castSucc - f) = c := by
  set a := μ.1 i.castSucc with ha
  have hcs := sum_coeffs hs.singlesOut_nu' hs.card_Zb hc
  set co := coeffs (L ν) (L ν ∩ L μ) hs.q (μ.1 i.castSucc + 1) c
  have hco : ∀ r, co r ∈ invariants k m (L ν) := fun r => coeffs_mem _ _
  have e1 : ∀ f, trP hs (c * X hs.q ^ f) = ∑ r : Fin (a + 1), co r * trP hs (X hs.q ^ ((r : ℕ) + f)) := by
    intro f
    conv_lhs => rw [hcs]
    rw [Finset.sum_mul, trP_sum hs _ _ fun r _ => mul_mem (mul_mem (StepRel.mem_E_of_nu (hco r))
      (pow_mem hs.X_mem_E _)) (pow_mem hs.X_mem_E _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, ← pow_add, trP_mul_left hs (hco r) (pow_mem hs.X_mem_E _)]
  simp_rw [e1, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [hcs]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← key_dual hs r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-- **Second dual-basis identity** (zigzag (Z2) on elements):
`c = ∑_{f=0}^{a} (-1)^{a-f} ξ^f tr(e_{a-f}(X) c)` for all `c ∈ R^{L(ν) ∩ L(μ)}`. -/
theorem dual_basis_right {c : MvPolynomial (Fin m) k} (hc : c ∈ invariants k m (L ν ∩ L μ)) :
    ∑ f ∈ Finset.range (μ.1 i.castSucc + 1), (-1) ^ (μ.1 i.castSucc - f) *
      X hs.q ^ f * trP hs (esymmOn hs.Xb (μ.1 i.castSucc - f) * c) = c := by
  set a := μ.1 i.castSucc with ha
  have hm1 : ∀ j : ℕ, ((-1) ^ j : MvPolynomial (Fin m) k) ∈ invariants k m (L ν) :=
    fun j => pow_mem (neg_mem (one_mem _)) j
  have heX : ∀ j, esymmOn hs.Xb j ∈ invariants k m (L ν ∩ L μ) :=
    fun j => StepRel.mem_E_of_mu (hs.esymmOn_Xb_mem j)
  set S := ∑ f ∈ Finset.range (a + 1), (-1) ^ (a - f) *
      X hs.q ^ f * trP hs (esymmOn hs.Xb (a - f) * c) with hS
  have hSmem : S ∈ invariants k m (L ν ∩ L μ) := Subalgebra.sum_mem _ fun f _ =>
    mul_mem (mul_mem (StepRel.mem_E_of_nu (hm1 _)) (pow_mem hs.X_mem_E _))
      (StepRel.mem_E_of_nu (trP_mem hs _))
  -- `tr ((S - c) ξ^g) = 0` for all `g`
  have htr : ∀ g, trP hs ((S - c) * X hs.q ^ g) = 0 := by
    intro g
    have h1 : trP hs (S * X hs.q ^ g) = ∑ f ∈ Finset.range (a + 1), (-1) ^ (a - f) *
        trP hs (esymmOn hs.Xb (a - f) * c) * trP hs (X hs.q ^ g * X hs.q ^ f) := by
      rw [hS, Finset.sum_mul, trP_sum hs _ _ fun f _ => mul_mem (mul_mem (mul_mem
        (StepRel.mem_E_of_nu (hm1 _)) (pow_mem hs.X_mem_E _)) (StepRel.mem_E_of_nu (trP_mem hs _)))
        (pow_mem hs.X_mem_E _)]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [show (-1) ^ (a - f) * X hs.q ^ f * trP hs (esymmOn hs.Xb (a - f) * c) * X hs.q ^ g =
        ((-1) ^ (a - f) * trP hs (esymmOn hs.Xb (a - f) * c)) * (X hs.q ^ g * X hs.q ^ f) by ring,
        trP_mul_left hs (mul_mem (hm1 _) (trP_mem hs _)) (mul_mem (pow_mem hs.X_mem_E _)
          (pow_mem hs.X_mem_E _))]
    have h2 : trP hs (c * X hs.q ^ g) = ∑ f ∈ Finset.range (a + 1), (-1) ^ (a - f) *
        trP hs (esymmOn hs.Xb (a - f) * c) * trP hs (X hs.q ^ g * X hs.q ^ f) := by
      conv_lhs => rw [← dual_basis_left hs (pow_mem hs.X_mem_E g)]
      rw [Finset.mul_sum, trP_sum hs _ _ fun f _ => mul_mem hc (mul_mem (mul_mem
        (StepRel.mem_E_of_nu (hm1 _)) (StepRel.mem_E_of_nu (trP_mem hs _))) (heX _))]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [show c * ((-1) ^ (a - f) * trP hs (X hs.q ^ g * X hs.q ^ f) * esymmOn hs.Xb (a - f)) =
        ((-1) ^ (a - f) * trP hs (X hs.q ^ g * X hs.q ^ f)) * (esymmOn hs.Xb (a - f) * c) by ring,
        trP_mul_left hs (mul_mem (hm1 _) (trP_mem hs _)) (mul_mem (heX _) hc)]
      ring
    rw [sub_mul, sub_eq_add_neg, ← neg_one_mul (c * _)]
    rw [trP_add hs (mul_mem hSmem (pow_mem hs.X_mem_E _))
      (mul_mem (StepRel.mem_E_of_nu (neg_mem (one_mem _))) (mul_mem hc (pow_mem hs.X_mem_E _))),
      trP_mul_left hs (neg_mem (one_mem _)) (mul_mem hc (pow_mem hs.X_mem_E _)), h1, h2]
    ring
  have := dual_basis_left hs (sub_mem hSmem hc)
  rw [Finset.sum_eq_zero fun f _ => by rw [htr, mul_zero, zero_mul]] at this
  exact (sub_eq_zero.1 this.symm)

end DualBases

/-! ### The zigzag identities -/

section Zigzag

variable [IsDomain k]

open GrBimod

/-- **Zigzag (Z1)** for `E_i(μ) = Bim k μ ν`: on elements `c ↦ ∑_f (-1)^{a-f} tr(c ξ^f) e_{a-f}(X) = c`
(`dual_basis_left`). -/
theorem zigzagE : (ρ_ (Bim k μ ν)).inv ≫ Bim k μ ν ◁ cupLocal hs ≫
    (α_ (Bim k μ ν) (Bim k ν μ) (Bim k μ ν)).inv ≫ capLocal hs ▷ Bim k μ ν ≫ (λ_ (Bim k μ ν)).hom =
    𝟙 (Bim k μ ν) := by
  apply GrBimod.hom_ext_apply
  intro x
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.rightUnitor_inv_toLin,
    GrAlg.whiskerLeft_toLin_tmul, cupLocal_one, tmul_sum_right, tmul_smul_right, map_sum,
    map_smul, GrAlg.associator_inv_toLin_tmul, GrAlg.whiskerRight_toLin_tmul,
    GrAlg.leftUnitor_hom_toLin_tmul, GrAlg.id₂_toLin, LinearMap.id_apply]
  apply ringBimod.ext
  simp only [ringBimod.val_sum, ringBimod.val_smul, ringBimod.val_lact, coe_capLocal_tmul, zF,
    eXE, ringBimod.val_mk]
  conv_rhs => rw [← dual_basis_left hs (ringBimod.val_mem x)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_eq_C_mul, map_pow, map_neg, map_one]
  ring

/-- **Zigzag (Z2)** for `F_i(ν) = Bim k ν μ`: on elements `c ↦ ∑_f (-1)^{a-f} ξ^f tr(e_{a-f}(X) c) = c`
(`dual_basis_right`). -/
theorem zigzagF : (λ_ (Bim k ν μ)).inv ≫ cupLocal hs ▷ Bim k ν μ ≫
    (α_ (Bim k ν μ) (Bim k μ ν) (Bim k ν μ)).hom ≫ Bim k ν μ ◁ capLocal hs ≫ (ρ_ (Bim k ν μ)).hom =
    𝟙 (Bim k ν μ) := by
  apply GrBimod.hom_ext_apply
  intro y
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.leftUnitor_inv_toLin,
    GrAlg.whiskerRight_toLin_tmul, cupLocal_one, tmul_sum_left, tmul_smul_left, map_sum,
    map_smul, GrAlg.associator_hom_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul,
    GrAlg.rightUnitor_hom_toLin_tmul, GrAlg.id₂_toLin, LinearMap.id_apply]
  apply ringBimod.ext
  simp only [ringBimod.val_sum, ringBimod.val_smul, ringBimod.val_ract, coe_capLocal_tmul, zF,
    eXE, ringBimod.val_mk]
  conv_rhs => rw [← dual_basis_right hs (StepRel.mem_F_iff.1 (ringBimod.val_mem y))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_eq_C_mul, map_pow, map_neg, map_one]
  ring

lemma leftZigzag_eq : leftZigzag (cupLocal (k := k) hs) (capLocal hs) =
    (cupLocal hs ▷ Bim k ν μ ≫ (α_ _ _ _).hom ≫ Bim k ν μ ◁ capLocal hs) := by
  simp [bicategoricalComp]

lemma rightZigzag_eq : rightZigzag (cupLocal (k := k) hs) (capLocal hs) =
    (Bim k μ ν ◁ cupLocal hs ≫ (α_ _ _ _).inv ≫ capLocal hs ▷ Bim k μ ν) := by
  simp [bicategoricalComp]

/-- **The adjunction** `F_i(ν) ⊣ E_i(μ)` in the bicategory `GrAlg k` (i.e. `E_i ⊣ F_i` in the
paper's right-to-left composition convention), with unit `cupLocal` (the image of `η_i 1_μ`)
and counit `capLocal` (the image of `ε_i 1_ν`).  Grading shifts are ignored (the unit and counit
have degrees `2 μ_i` and `-2 μ_i`). -/
noncomputable def adjunction : Bicategory.Adjunction (Bim k ν μ) (Bim k μ ν) where
  unit := cupLocal hs
  counit := capLocal hs
  left_triangle := by
    rw [leftZigzag_eq]
    calc _ = (λ_ _).hom ≫ ((λ_ (Bim k ν μ)).inv ≫ cupLocal hs ▷ Bim k ν μ ≫
          (α_ (Bim k ν μ) (Bim k μ ν) (Bim k ν μ)).hom ≫ Bim k ν μ ◁ capLocal hs ≫
          (ρ_ (Bim k ν μ)).hom) ≫ (ρ_ _).inv := by simp
      _ = _ := by rw [zigzagF, Category.id_comp]
  right_triangle := by
    rw [rightZigzag_eq]
    calc _ = (ρ_ _).hom ≫ ((ρ_ (Bim k μ ν)).inv ≫ Bim k μ ν ◁ cupLocal hs ≫
          (α_ (Bim k μ ν) (Bim k ν μ) (Bim k μ ν)).inv ≫ capLocal hs ▷ Bim k μ ν ≫
          (λ_ (Bim k μ ν)).hom) ≫ (λ_ _).inv := by simp
      _ = _ := by rw [zigzagE, Category.id_comp]

@[simp] lemma adjunction_unit : (adjunction (k := k) hs).unit = cupLocal hs := rfl

@[simp] lemma adjunction_counit : (adjunction (k := k) hs).counit = capLocal hs := rfl

end Zigzag

end KLLocal

end CatSW

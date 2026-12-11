/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.Thm73
public import CategoricalSchurWeyl.Decat.KSSoergel
public import CategoricalSchurWeyl.SchurWeyl.ParabolicPoincare

/-!
# Eq. (7.1) (`eq:factA`) from Abe's categorification theorem

The external hypothesis `AbeFull k m` (`Decat/Thm73.lean`) has three fields: the character
isomorphism `ch : [𝓑_m] ≃ₐ[𝒜] H`, `ch [B_s{1}] = \underline H_s` (Abe's categorification
theorem, [AbeBim, Remark 2.3, Proposition 4.2, Theorem 4.3], paper/main.tex §7.2, ll. 3432–3445),
and eq. (7.1) `eq:factA` (paper/main.tex ll. 3446–3460, quoted from [AbeOneSided]):
`ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J`.

This file isolates the categorification theorem (`AbeCatData`, `AbeCat`; `AbeCat k m` is
equivalent to `AbeHyp k m` of `Decat/External.lean`, `abeCat_iff_abeHyp`) and proves that it
implies eq. (7.1), modulo one statement about singular Soergel bimodules which does not involve
`ch`: the split Grothendieck group `[^J𝓑^∅]` contains `|W_J \ S_m|` classes which are linearly
independent over `𝒜` (`hInd`).

## The argument

Fix `J`, `C_J = R ⊗_{R^J} R`, `X = ch [C_J]`, `E = \underline H_J H`, `P_J = ∑_{w ∈ W_J}
v^{-2ℓ(w)}` (`poincareJ J`).

1. `[C_J] · y = [ext_J] [res_J] y` in `[𝓑]` (`mkGr_RJR_mul`: `C_J ⊗_R B = R ⊗_{R^J} (R ⊗_R B)`).
2. `R ≅ R^s ⊕ R^s{-2}` as `(R^J, R^s)`-bimodules for `s ∈ J` gives
   `[C_J][B_s] = (1 + v^{-2}) [C_J]` (`mkGr_RJR_mul_Bs`), hence `X H_s = v^{-1} X`
   (`ch_RJR_mul_gen`) and `X \underline H_J = π(J) X` (`SW.mul_HJ_of_mul_gen`).
3. `[C_J] [ext_J] x = [ext_J][res_J][ext_J] x = P_J [ext_J] x` (`mkGr_RJR_mul_extK`), so
   `X c = P_J c` for `c = ch [ext_J] x`.
4. `x ↦ ch [ext_J] x` is injective (`k` a field: Krull–Schmidt) with values in `E`.
5. With `hInd`, the elements `ch [ext_J] f_d` are `|W_J\S_m| = rk E` linearly independent elements
   of the free module `E`, hence `X y = P_J y` for every `y ∈ E` (`eq_zero_of_linearIndependent`).
6. For `y = \underline H_J`: `π(J) X = P_J \underline H_J`, and `π(J) = v^{ℓ(w_J)} P_J`, `P_J ≠ 0`,
   `H` free over the domain `𝒜`: `X = v^{-ℓ(w_J)} \underline H_J`.

## Main results

* `AbeCatData`, `AbeCat`, `abeCat_iff_abeHyp`, `AbeFull.abeCat`.
* `abe_ch_RJR_of_indep`: eq. (7.1) from `AbeCatData` and `hInd`.
* `abeFull_of_abeCat_of_indep`: `AbeCat k m → AbeFull k m`, given `hInd` for all `J`.
-/

@[expose] public section

open CategoryTheory LaurentPolynomial

namespace CatSW

/-! ### Linear algebra -/

/-- Over a domain, a linear map on a free module of rank `r` (basis `b` indexed by `ι`) which
vanishes on `r` linearly independent vectors vanishes identically, provided its target is
torsion-free. -/
theorem eq_zero_of_linearIndependent {R M N ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Fintype ι]
    (b : Module.Basis ι R M) (hN : ∀ (r : R) (n : N), r • n = 0 → r = 0 ∨ n = 0)
    (g : ι → M) (hg : LinearIndependent R g) (φ : M →ₗ[R] N) (hφ : ∀ i, φ (g i) = 0) (y : M) :
    φ y = 0 := by
  classical
  have : Module.Finite R M := Module.Finite.of_basis b
  have hnot : ¬ LinearIndependent R (fun o : Option ι => Option.elim o y g) := by
    intro h
    have h1 := h.fintype_card_le_finrank
    rw [Module.finrank_eq_card_basis b, Fintype.card_option] at h1
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  rw [Fintype.sum_option] at hc
  simp only [Option.elim] at hc
  have hnone : c none ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hc
    have := Fintype.linearIndependent_iff.1 hg (fun i => c (some i)) hc
    cases i with
    | none => exact hi h0
    | some i => exact hi (this i)
  have := congrArg φ hc
  rw [map_add, map_sum, map_zero] at this
  simp only [map_smul, hφ, smul_zero, Finset.sum_const_zero, add_zero] at this
  exact ((hN _ _ this).resolve_left hnone)

/-- `eq_zero_of_linearIndependent` for a submodule `E` (stated separately: unifying the instances
of a submodule of the Hecke algebra with those of a general module is slow). -/
theorem eq_zero_of_linearIndependent_submodule {R N' N ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup N'] [Module R N'] {E : Submodule R N'} [AddCommGroup N] [Module R N] [Fintype ι]
    (b : Module.Basis ι R E) (hN : ∀ (r : R) (n : N), r • n = 0 → r = 0 ∨ n = 0)
    (g : ι → E) (hg : LinearIndependent R g) (φ : E →ₗ[R] N) (hφ : ∀ i, φ (g i) = 0) (y : E) :
    φ y = 0 :=
  eq_zero_of_linearIndependent b hN g hg φ hφ y

/-! ### Hecke algebra: right-handed eigenvectors -/

namespace SW

variable {A : Type*} [CommRing A] (v : Aˣ) {m : ℕ} {J : Set (Fin (m - 1))}

/-- If `c H_s = v⁻¹ c` for all `s ∈ J`, then `c H_y = v^{-ℓ(y)} c` for `y ∈ W_J`. -/
theorem mul_Hw_of_mul_gen {c : Hecke A v m} (hc : ∀ j ∈ J, c * Hecke.gen j = vpow v (-1) • c)
    {y : Equiv.Perm (Fin m)} (hy : y ∈ parabolic J) :
    c * Hw v y = vpow v (-(len y : ℤ)) • c := by
  refine parabolic_induction (by simp) (fun y j hj hasc _ ih => ?_) hy
  rw [← Hw_mul_gen_of_lt v hasc, ← mul_assoc, ih, smul_mul_assoc, hc j hj, smul_smul,
    ← vpow_add, len_mul_simpleSwap_of_lt hasc]
  congr 1; push_cast; ring_nf

/-- **If `c H_s = v⁻¹ c` for all `s ∈ J`, then `c \underline H_J = π(J) c`.** -/
theorem mul_HJ_of_mul_gen {c : Hecke A v m} (hc : ∀ j ∈ J, c * Hecke.gen j = vpow v (-1) • c) :
    c * HJ v J = piJ v J • c := by
  rw [HJ_def v J, Finset.mul_sum, piJ, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mul_smul_comm, mul_Hw_of_mul_gen v hc hw, smul_smul, ← vpow_add]
  congr 1; ring_nf

end SW

namespace Vmn

universe u

/-! ### The two Poincaré polynomials agree -/

open Classical in
lemma blockRank_eq_posInBlock {m : ℕ} (J : Set (Fin (m - 1))) (a : Fin m) :
    SW.blockRank J a = posInBlock J a := by
  rw [SW.blockRank, posInBlock]
  congr 1
  ext c
  simp [Finset.mem_filter, mem_blockOf]

/-- `poincareJ J` (the product formula of `Decat/SingPoincare.lean`) is
`∑_{w ∈ W_J} v^{-2ℓ(w)}` (`SW.poincare`). -/
theorem poincareJ_eq_poincare {m : ℕ} (J : Set (Fin (m - 1))) :
    poincareJ J = SW.poincare SW.vT J := by
  classical
  rw [SW.poincare_eq_prod, poincareJ]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [blockRank_eq_posInBlock, qint, SW.qIntInv]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [vpow_vT]
  congr 1

/-- `π(J) = v^{ℓ(w_J)} P_J`. -/
theorem piJ_eq_T_mul_poincareJ {m : ℕ} (J : Set (Fin (m - 1))) :
    SW.piJ SW.vT J = (T (lenJ J) : LA) * poincareJ J := by
  rw [SW.piJ_eq_poincare, poincareJ_eq_poincare, vpow_vT]

/-! ### Abe's categorification theorem alone -/

variable (k : Type u) [CommRing k] (m : ℕ)

/-- **EXTERNAL** — Abe's categorification theorem for Soergel bimodules
([AbeBim, Remark 2.3, Proposition 4.2 and Theorem 4.3]; paper/main.tex §7.2, ll. 3432–3445):
an isomorphism of `𝒜`-algebras `ch : [𝓑_m] ≃ H` with `ch [R ⊗_{R^s} R {1}] = \underline H_s =
H_s + v` for every simple reflection `s`.  (`AbeData` without its third field, eq. (7.1).) -/
structure AbeCatData where
  /-- the character map `ch : [𝓑_m] ≃ H` -/
  ch : KB k m ≃ₐ[LA] HA m
  ch_Bs : ∀ j : Fin (m - 1),
    ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)

/-- **EXTERNAL** — Abe's categorification theorem, as a proposition. -/
def AbeCat : Prop := Nonempty (AbeCatData k m)

variable {k m}

/-- `AbeCat` is literally `AbeHyp` of `Decat/External.lean`. -/
theorem abeCat_iff_abeHyp : AbeCat k m ↔ AbeHyp k m :=
  ⟨fun ⟨d⟩ => ⟨⟨d.ch, d.ch_Bs⟩⟩, fun ⟨⟨ch, h⟩⟩ => ⟨⟨ch, h⟩⟩⟩

/-- The categorification-theorem part of `AbeData`. -/
def AbeData.toAbeCatData (d : AbeData k m) : AbeCatData k m := ⟨d.ch, d.ch_Bs⟩

/-- `AbeFull k m → AbeCat k m` (forgetting eq. (7.1)). -/
theorem AbeFull.abeCat (h : AbeFull k m) : AbeCat k m :=
  let ⟨d⟩ := h
  ⟨d.toAbeCatData⟩

/-! ### Products with `[R ⊗_{R^J} R]` in `[𝓑]` -/

/-- **`[R ⊗_{R^J} R] · y = [ext_J]([res_J] y)`** in `[𝓑]`
(`(R ⊗_{R^J} R) ⊗_R B = R ⊗_{R^J} (R ⊗_R B)`). -/
lemma mkGr_RJR_mul (J : Set (Fin (m - 1))) (y : KB k m) :
    K0.mkGr (RJR k m J) * y = extK k m J (resK k m J y) := by
  rw [K0.mkGr_mul_eq_leftK]
  have hc : K0.leftK (J := ∅) (J' := ∅) (RJR k m J).obj (RJR k m J).property =
      (stepK k m ∅ J).comp (stepK k m J ∅) := K0.leftK_comp _ _
  rw [hc]
  rfl

section Domain

variable [IsDomain k]

/-- **`[res_J] [B_s] = (1 + v⁻²) [R]`** in `[^J𝓑^∅]` for `s ∈ J`: `R ⊗_{R^s} R ≅
R ⊗_{R^s} R^s ⊕ (R ⊗_{R^s} R^s){-2}` as `(R^J, R)`-bimodules, from `R ≅ R^s ⊕ R^s{-2}` as
`(R^J, R^s)`-bimodules. -/
lemma resK_mkGr_Bs {J : Set (Fin (m - 1))} {s : Fin (m - 1)} (hs : s ∈ J) :
    resK k m J (K0.mkGr (Bs k m s)) = (1 + T (-2) : LA) • classRsing J := by
  have hB := hasHomBasis_Rs (k := k) hs
  rw [Set.inter_comm] at hB
  have h2 := congrArg (fun f => f (classRsing {s}))
    (stepK_comp_eq_sum (k := k) (I := ∅) (J := J) (K := {s}) (Set.empty_subset _)
      (Set.empty_subset _) hB)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Fin.sum_univ_two] at h2
  rw [← extK_classRsing]
  refine h2.trans ?_
  rw [stepK_classRsing (Set.singleton_subset_iff.2 hs)]
  simp

/-- **`[R ⊗_{R^J} R] [B_s] = (1 + v⁻²) [R ⊗_{R^J} R]`** for `s ∈ J`. -/
lemma mkGr_RJR_mul_Bs {J : Set (Fin (m - 1))} {s : Fin (m - 1)} (hs : s ∈ J) :
    K0.mkGr (RJR k m J) * K0.mkGr (Bs k m s) = (1 + T (-2) : LA) • K0.mkGr (RJR k m J) := by
  rw [mkGr_RJR_mul, resK_mkGr_Bs hs, map_smul, extK_classRsing]

/-- **`[R ⊗_{R^J} R] [ext_J] x = P_J [ext_J] x`** (`res_J ∘ ext_J = P_J`). -/
lemma mkGr_RJR_mul_extK (J : Set (Fin (m - 1))) (x : KSing k m J) :
    K0.mkGr (RJR k m J) * extK k m J x = poincareJ J • extK k m J x := by
  rw [mkGr_RJR_mul, resK_extK, map_smul]

variable (ch : KB k m ≃ₐ[LA] HA m)
  (hBs : ∀ j : Fin (m - 1),
    ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m))
include hBs

/-- **`X H_s = v⁻¹ X`** for `X = ch [R ⊗_{R^J} R]` and `s ∈ J`. -/
lemma ch_RJR_mul_gen {J : Set (Fin (m - 1))} {j : Fin (m - 1)} (hj : j ∈ J) :
    ch (K0.mkGr (RJR k m J)) * SW.Hecke.gen j = (T (-1) : LA) • ch (K0.mkGr (RJR k m J)) := by
  have h := congrArg ch (mkGr_RJR_mul_Bs (k := k) hj)
  have hB : ch (K0.mkGr (Bs k m j)) = (T (-1) : LA) • (SW.Hecke.Hbar j : HA m) :=
    AbeHyp.ch_Bs hBs j
  set X := ch (K0.mkGr (RJR k m J))
  set Y := X * SW.Hecke.gen j
  have hv : ((SW.vT : LA ˣ) : LA) = T 1 := rfl
  rw [map_mul, map_smul, hB, mul_smul_comm, SW.Hecke.Hbar, mul_add, ← Algebra.commutes,
    ← Algebra.smul_def, hv, smul_add, smul_smul, ← T_add, add_smul, one_smul] at h
  norm_num at h
  have h' : (T (-1) : LA) • Y = (T (-2) : LA) • X := by
    rw [add_comm] at h
    exact add_left_cancel h
  have := congrArg (fun z => (T 1 : LA) • z) h'
  simp only [smul_smul, ← T_add] at this
  norm_num at this
  exact this

/-- `ch [ext_J] x ∈ \underline H_J H`. -/
lemma ch_extK_mem (J : Set (Fin (m - 1))) (x : KSing k m J) :
    ch (extK k m J x) ∈ SW.rightIdeal SW.vT J := by
  have h := chJ_mem_rightIdeal ch hBs J x
  have e : ch (extK k m J x) = (T (-lenJ J) : LA) • chJ ch J x := by
    rw [chJ_apply, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ h

end Domain

/-! ### Eq. (7.1) -/

section Field

variable {k : Type u} [Field k] {m : ℕ}

/-- `[ext_J] : [^J𝓑^∅] → [𝓑]` is injective (`k` a field; Krull–Schmidt). -/
lemma extK_injective (J : Set (Fin (m - 1))) : Function.Injective (extK k m J) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply (ksHyp k m).torsionFree J (poincareJ_ne_zero J)
  rw [← resK_extK, hx, map_zero]

/-- `X · ch [ext_J] x = P_J ch [ext_J] x` for `X = ch [R ⊗_{R^J} R]`. -/
lemma ch_RJR_mul_ch_extK (ch : KB k m ≃ₐ[LA] HA m) (J : Set (Fin (m - 1))) (x : KSing k m J) :
    ch (K0.mkGr (RJR k m J)) * ch (extK k m J x) = poincareJ J • ch (extK k m J x) := by
  rw [← map_mul, mkGr_RJR_mul_extK, map_smul]

/-- Torsion-freeness of `H` over `𝒜`. -/
lemma HA_smul_eq_zero {r : LA} {h : HA m} (hr : r • h = 0) : r = 0 ∨ h = 0 :=
  (SW.TBasis SW.vT m).smul_eq_zero.1 hr

/-- The linear map `E → H`, `y ↦ X y - P_J y`. -/
noncomputable def defectMap (X : HA m) (J : Set (Fin (m - 1))) :
    SW.rightIdeal SW.vT J →ₗ[LA] HA m :=
  (LinearMap.mulLeft LA X - poincareJ J • LinearMap.id) ∘ₗ (SW.rightIdeal SW.vT J).subtype

lemma defectMap_apply (X : HA m) (J : Set (Fin (m - 1))) (y : SW.rightIdeal SW.vT J) :
    defectMap X J y = X * (y : HA m) - poincareJ J • (y : HA m) := rfl

/-- **Step (5)**: with `hInd`, `X y = P_J y` for all `y ∈ \underline H_J H`. -/
lemma ch_RJR_mul_of_mem (d : AbeCatData k m) (J : Set (Fin (m - 1)))
    (hInd : ∃ f : ↥(SW.minReps J) → KSing k m J, LinearIndependent (LaurentPolynomial ℤ) f)
    (y : HA m) (hy : y ∈ SW.rightIdeal SW.vT J) :
    d.ch (K0.mkGr (RJR k m J)) * y = poincareJ J • y := by
  obtain ⟨f, hf⟩ := hInd
  let g : ↥(SW.minReps J) → SW.rightIdeal SW.vT J :=
    fun i => ⟨d.ch (extK k m J (f i)), ch_extK_mem d.ch d.ch_Bs J (f i)⟩
  have hg : LinearIndependent LA g := by
    apply LinearIndependent.of_comp (SW.rightIdeal SW.vT J).subtype
    have h0 := hf.map' (extK k m J) (LinearMap.ker_eq_bot.2 (extK_injective J))
    have h1 := h0.map' d.ch.toLinearMap (LinearMap.ker_eq_bot.2 d.ch.injective)
    have e : (SW.rightIdeal SW.vT J).subtype ∘ g = d.ch.toLinearMap ∘ (extK k m J ∘ f) := by
      funext i
      rfl
    rw [e]
    exact h1
  have hφ : ∀ i, defectMap (d.ch (K0.mkGr (RJR k m J))) J (g i) = 0 := by
    intro i
    rw [defectMap_apply]
    exact sub_eq_zero.2 (ch_RJR_mul_ch_extK d.ch J (f i))
  have h := eq_zero_of_linearIndependent_submodule (SW.rightIdealBasis SW.vT J)
    (fun r n hr => HA_smul_eq_zero hr) g hg _ hφ ⟨y, hy⟩
  rw [defectMap_apply] at h
  exact sub_eq_zero.1 h

/-- **Eq. (7.1) (`eq:factA`) from Abe's categorification theorem**, given that `[^J𝓑^∅]`
contains `|W_J \ S_m|` classes linearly independent over `𝒜`:
`ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J` (same shape as `AbeData.ch_RJR`). -/
theorem abe_ch_RJR_of_indep (d : AbeCatData k m) (J : Set (Fin (m - 1)))
    (hInd : ∃ f : ↥(SW.minReps J) → KSing k m J, LinearIndependent (LaurentPolynomial ℤ) f) :
    d.ch (K0.mkGr (RJR k m J)) = (T (-lenJ J) : LA) • (SW.HJ SW.vT J : HA m) := by
  have h1 := ch_RJR_mul_of_mem d J hInd (SW.HJ SW.vT J)
    ((SW.mem_rightIdeal SW.vT).2 ⟨1, mul_one _⟩)
  have h2 : d.ch (K0.mkGr (RJR k m J)) * SW.HJ SW.vT J =
      SW.piJ SW.vT J • d.ch (K0.mkGr (RJR k m J)) :=
    SW.mul_HJ_of_mul_gen SW.vT (fun j hj => by
      rw [ch_RJR_mul_gen d.ch d.ch_Bs hj, vpow_vT])
  rw [h2, piJ_eq_T_mul_poincareJ, mul_comm, ← smul_smul] at h1
  have h3 : poincareJ J • ((T (lenJ J) : LA) • d.ch (K0.mkGr (RJR k m J)) - SW.HJ SW.vT J) =
      0 := by
    rw [smul_sub, h1, sub_self]
  have h4 := (HA_smul_eq_zero h3).resolve_left (poincareJ_ne_zero J)
  rw [sub_eq_zero] at h4
  rw [← h4, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]

/-- `AbeCatData` together with `hInd` for all `J` gives `AbeData` (with the same `ch`). -/
noncomputable def AbeCatData.toAbeData (d : AbeCatData k m)
    (hInd : ∀ J : Set (Fin (m - 1)),
      ∃ f : ↥(SW.minReps J) → KSing k m J, LinearIndependent (LaurentPolynomial ℤ) f) :
    AbeData k m :=
  ⟨d.ch, d.ch_Bs, fun J => abe_ch_RJR_of_indep d J (hInd J)⟩

/-- **`AbeCat k m → AbeFull k m`**, given that each `[^J𝓑^∅]` contains `|W_J \ S_m|` linearly
independent classes. -/
theorem abeFull_of_abeCat_of_indep (h : AbeCat k m)
    (hInd : ∀ J : Set (Fin (m - 1)),
      ∃ f : ↥(SW.minReps J) → KSing k m J, LinearIndependent (LaurentPolynomial ℤ) f) :
    AbeFull k m :=
  let ⟨d⟩ := h
  ⟨d.toAbeData hInd⟩

end Field

end Vmn

end CatSW

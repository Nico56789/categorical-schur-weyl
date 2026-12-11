/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.SingBase

/-!
# `[E_i]` and `[F_i]` on the weight components of `[𝒱_{m,n}]` (proof of Theorem 7.5)

Through `[𝒱_{m,n}] = ⨁_μ [^{L(μ)}𝓑^∅]` (`K0.wtDecomp`), the classes `[E_i]`, `[F_i]` are changes
of rings between singular categories, followed by a shift.  For `ν = μ + α_i`
(`StepRel i μ ν`), `J = L(μ)`, `K = L(ν)`, `I = K ∩ J` (`= J_i^+(μ)`), `b = μ_{i+1}`:

  `e_ν [E_i] = v^{b-1} · [res^I_K] ∘ [R^I ⊗_{R^J} -] ∘ e_μ`        (`wtProj_Ecls'`)

where `e_μ = wtProj μ`, `[R^I ⊗_{R^J} -] = stepK I J` (extension of scalars from `R^J` to `R^I`)
and `[res^I_K] = stepK K I` (restriction of the left action from `R^I` to `R^K`); and
`e_ν [E_i] = 0` if `ν_i = 0` (no `μ` with `μ + α_i = ν`, `wtProj_Ecls_of_eq_zero`).
Symmetrically for `F_i`, from weight `ν` to weight `μ = ν - α_i`, with the shift `a - 1`,
`a = ν_i` (`wtProj_Fcls'`, `wtProj_Fcls_of_eq_zero`).  On classes supported in one weight:
`Ecls_wtIncl`, `Fcls_wtIncl`.

The shift: `E_i` is `⨁ R^{L(ν) ∩ L(μ)}{μ_{i+1} - 1}` (`Ebimod`), and `[M{t}] = v^t [M]`
(`K0.v_smul_mkGr`), so the factor is `v^{b-1}`.  These statements hold for any crossings `τ`
(`[E_i]`, `[F_i]` only depend on `E_i`, `F_i`).  `k` is assumed to be a domain only because the
datum `D τ` is defined under that assumption.
-/

@[expose] public section

open CategoryTheory Limits

namespace CatSW

namespace Vmn

universe u

open GrBimod HomGrading WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
  (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- **`e_ν [E_i] = v^{μ_{i+1} - 1} [R^{L(ν) ∩ L(μ)} ⊗_{R^{L(μ)}} -] e_μ`** for `ν = μ + α_i`. -/
theorem wtProj_Ecls {i : Fin n} {μ ν : WeakComp n m} (hs : Vmn.StepRel i μ ν) (x : KV k n m) :
    K0.wtProj ν (K0.Ecls (D_isGradedDatum τ) i x) =
      (LaurentPolynomial.T ((μ.1 i.succ : ℤ) - 1) : LaurentPolynomial ℤ) •
        stepK k m (L ν) (L μ) (K0.wtProj μ x) := by
  induction x using K0.induction_on_gr with
  | zero => simp
  | neg x h => simp only [map_neg, h, smul_neg]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | mk M =>
    rw [K0.Ecls_mkGr, K0.wtProj_mkGr, K0.wtProj_mkGr, stepK, ← LinearMap.smul_apply,
      ← K0.leftK_shift, K0.leftK_mkGr]
    exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (EpieceIso hs M.obj))
      (EpieceIso_hom_isHomogeneous hs M.obj)

/-- `e_ν [E_i] = 0` if `ν_i = 0` (`ν` is not of the form `μ + α_i`). -/
theorem wtProj_Ecls_of_eq_zero {i : Fin n} {ν : WeakComp n m} (hν : ν.1 i.castSucc = 0)
    (x : KV k n m) : K0.wtProj ν (K0.Ecls (D_isGradedDatum τ) i x) = 0 := by
  induction x using K0.induction_on_gr with
  | zero => simp
  | neg x h => simp only [map_neg, h, neg_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | mk M =>
    rw [K0.Ecls_mkGr, K0.wtProj_mkGr]
    exact K0.mkGr_of_isZero (K0.isZero_of_isZero_obj (isZero_piece_E M.obj hν))

/-- **`e_ν [E_i] = v^{b-1} [res^I_{L(ν)}] ∘ [R^I ⊗_{R^{L(μ)}} -] ∘ e_μ`**, `I = L(ν) ∩ L(μ)`,
`b = μ_{i+1}`: extension from `R^{L(μ)}` to `R^I`, restriction to `R^{L(ν)}`, shift by `b - 1`. -/
theorem wtProj_Ecls' {i : Fin n} {μ ν : WeakComp n m} (hs : Vmn.StepRel i μ ν) (x : KV k n m) :
    K0.wtProj ν (K0.Ecls (D_isGradedDatum τ) i x) =
      (LaurentPolynomial.T ((μ.1 i.succ : ℤ) - 1) : LaurentPolynomial ℤ) •
        stepK k m (L ν) (L ν ∩ L μ) (stepK k m (L ν ∩ L μ) (L μ) (K0.wtProj μ x)) := by
  rw [wtProj_Ecls τ hs]
  congr 1
  exact (congrArg (fun f => f (K0.wtProj μ x)) (stepK_comp_left (k := k) (I := L ν ∩ L μ)
    (J := L ν) (K := L μ) Set.inter_subset_left
    (by rw [Set.inter_assoc, Set.inter_self]))).symm

/-- **`e_μ [F_i] = v^{ν_i - 1} [R^{L(μ) ∩ L(ν)} ⊗_{R^{L(ν)}} -] e_ν`** for `ν = μ + α_i`. -/
theorem wtProj_Fcls {i : Fin n} {μ ν : WeakComp n m} (hs : Vmn.StepRel i μ ν) (x : KV k n m) :
    K0.wtProj μ (K0.Fcls (D_isGradedDatum τ) i x) =
      (LaurentPolynomial.T ((ν.1 i.castSucc : ℤ) - 1) : LaurentPolynomial ℤ) •
        stepK k m (L μ) (L ν) (K0.wtProj ν x) := by
  induction x using K0.induction_on_gr with
  | zero => simp
  | neg x h => simp only [map_neg, h, smul_neg]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | mk M =>
    rw [K0.Fcls_mkGr, K0.wtProj_mkGr, K0.wtProj_mkGr, stepK, ← LinearMap.smul_apply,
      ← K0.leftK_shift, K0.leftK_mkGr]
    exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (FpieceIso hs M.obj))
      (FpieceIso_hom_isHomogeneous hs M.obj)

/-- `e_μ [F_i] = 0` if `μ_{i+1} = 0` (`μ` is not of the form `ν - α_i`). -/
theorem wtProj_Fcls_of_eq_zero {i : Fin n} {μ : WeakComp n m} (hμ : μ.1 i.succ = 0)
    (x : KV k n m) : K0.wtProj μ (K0.Fcls (D_isGradedDatum τ) i x) = 0 := by
  induction x using K0.induction_on_gr with
  | zero => simp
  | neg x h => simp only [map_neg, h, neg_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | mk M =>
    rw [K0.Fcls_mkGr, K0.wtProj_mkGr]
    exact K0.mkGr_of_isZero (K0.isZero_of_isZero_obj (isZero_piece_F M.obj hμ))

/-- **`e_μ [F_i] = v^{a-1} [res^I_{L(μ)}] ∘ [R^I ⊗_{R^{L(ν)}} -] ∘ e_ν`**, `I = L(μ) ∩ L(ν)`,
`a = ν_i`, for `μ = ν - α_i`. -/
theorem wtProj_Fcls' {i : Fin n} {μ ν : WeakComp n m} (hs : Vmn.StepRel i μ ν) (x : KV k n m) :
    K0.wtProj μ (K0.Fcls (D_isGradedDatum τ) i x) =
      (LaurentPolynomial.T ((ν.1 i.castSucc : ℤ) - 1) : LaurentPolynomial ℤ) •
        stepK k m (L μ) (L μ ∩ L ν) (stepK k m (L μ ∩ L ν) (L ν) (K0.wtProj ν x)) := by
  rw [wtProj_Fcls τ hs]
  congr 1
  exact (congrArg (fun f => f (K0.wtProj ν x)) (stepK_comp_left (k := k) (I := L μ ∩ L ν)
    (J := L μ) (K := L ν) Set.inter_subset_left
    (by rw [Set.inter_assoc, Set.inter_self]))).symm

/-- **`[E_i]` on a class of weight `μ`**: if `b = μ_{i+1} > 0`,
`[E_i](ι_μ y) = ι_{μ+α_i}(v^{b-1} [R^{L(μ+α_i) ∩ L(μ)} ⊗_{R^{L(μ)}} y])`, and `[E_i](ι_μ y) = 0` if
`b = 0`. -/
theorem Ecls_wtIncl (i : Fin n) (μ : WeakComp n m) (y : KSing k m (L μ)) :
    K0.Ecls (D_isGradedDatum τ) i (K0.wtIncl μ y) =
      if h : 0 < μ.1 i.succ then
        K0.wtIncl (addAlpha μ i h) ((LaurentPolynomial.T ((μ.1 i.succ : ℤ) - 1) :
          LaurentPolynomial ℤ) • stepK k m (L (addAlpha μ i h)) (L μ) y)
      else 0 := by
  apply K0.wtDecomp.injective
  funext ν
  show K0.wtProj ν _ = K0.wtProj ν _
  by_cases hν : ν.1 i.castSucc = 0
  · rw [wtProj_Ecls_of_eq_zero τ hν]
    split_ifs with h
    · refine (K0.wtProj_wtIncl_ne (fun e => ?_) _).symm
      have := (Vmn.StepRel.of_addAlpha h).pos'
      rw [← e, hν] at this
      exact Nat.lt_irrefl 0 this
    · rw [map_zero]
  · obtain ⟨μ', hs⟩ := (Vmn.exists_stepRel_left_iff (i := i) (ν := ν)).2 (Nat.pos_of_ne_zero hν)
    rw [wtProj_Ecls τ hs]
    by_cases hμ : μ' = μ
    · subst hμ
      have hpos := hs.pos
      have e : ν = addAlpha μ' i hpos := hs.eq_addAlpha
      subst e
      split_ifs
      rw [K0.wtProj_wtIncl_self, K0.wtProj_wtIncl_self]
    · rw [K0.wtProj_wtIncl_ne hμ, map_zero, smul_zero]
      split_ifs with h
      · refine (K0.wtProj_wtIncl_ne (fun e => hμ ?_) _).symm
        exact hs.left_unique (e ▸ Vmn.StepRel.of_addAlpha h)
      · rw [map_zero]

/-- **`[F_i]` on a class of weight `ν`**: if `a = ν_i > 0`,
`[F_i](ι_ν y) = ι_{ν-α_i}(v^{a-1} [R^{L(ν-α_i) ∩ L(ν)} ⊗_{R^{L(ν)}} y])`, and `[F_i](ι_ν y) = 0` if
`a = 0`. -/
theorem Fcls_wtIncl (i : Fin n) (ν : WeakComp n m) (y : KSing k m (L ν)) :
    K0.Fcls (D_isGradedDatum τ) i (K0.wtIncl ν y) =
      if h : 0 < ν.1 i.castSucc then
        K0.wtIncl (subAlpha ν i h) ((LaurentPolynomial.T ((ν.1 i.castSucc : ℤ) - 1) :
          LaurentPolynomial ℤ) • stepK k m (L (subAlpha ν i h)) (L ν) y)
      else 0 := by
  apply K0.wtDecomp.injective
  funext μ
  show K0.wtProj μ _ = K0.wtProj μ _
  by_cases hμ0 : μ.1 i.succ = 0
  · rw [wtProj_Fcls_of_eq_zero τ hμ0]
    split_ifs with h
    · refine (K0.wtProj_wtIncl_ne (fun e => ?_) _).symm
      have := (Vmn.stepRel_iff_subAlpha.2 ⟨h, rfl⟩ : Vmn.StepRel i (subAlpha ν i h) ν).pos
      rw [← e, hμ0] at this
      exact Nat.lt_irrefl 0 this
    · rw [map_zero]
  · obtain ⟨ν', hs⟩ := (Vmn.exists_stepRel_right_iff (i := i) (μ := μ)).2 (Nat.pos_of_ne_zero hμ0)
    rw [wtProj_Fcls τ hs]
    by_cases hν : ν' = ν
    · subst hν
      have hpos := hs.pos'
      have e : μ = subAlpha ν' i hpos := hs.eq_subAlpha
      subst e
      split_ifs
      rw [K0.wtProj_wtIncl_self, K0.wtProj_wtIncl_self]
    · rw [K0.wtProj_wtIncl_ne hν, map_zero, smul_zero]
      split_ifs with h
      · refine (K0.wtProj_wtIncl_ne (fun e => hν ?_) _).symm
        exact hs.right_unique (e ▸ (Vmn.stepRel_iff_subAlpha.2 ⟨h, rfl⟩))
      · rw [map_zero]

end Vmn

end CatSW

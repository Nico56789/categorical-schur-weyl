/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.InversionCoords

/-!
# The diagonal mixed crossing `σ_ii` on the right bases

Closed formula for `σ_ii (ξ^p ⊗ ξ^q ⊗ y)` (by sliding dots, `sigmaD_dot_left/right`), its value on
the modified basis (using relation (6.1)), and the expansion of `σ_ii` and of the caps on the
parametrisation `PsiS`.
-/

@[expose] public section

open CategoryTheory Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp KLLocal GrBimod

section SigmaD

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n} {ν μ π : WeakComp n m}
  {C : GrAlg k} (t1 : CatSW.StepRel i ν μ) (t2 : CatSW.StepRel i μ π) (P : Rinv k m (L μ) ⟶ C)

theorem sigmaD_eS0 (q : ℕ) (hq : q < μ.1 i.castSucc) (y : P.carrier) :
    (sigmaD t1 t2 P).toLin (eS t1 P 0 q y) = eT t2 P q 0 y := by
  induction q with
  | zero => exact sigmaD_base t1 t2 P y
  | succ q ih =>
    have ha : μ.1 i.castSucc = ν.1 i.castSucc + 1 := t1.1
    have h := congrArg (fun φ => GrBimod.Hom.toLin φ (eS t1 P 0 q y)) (sigmaD_dot_right t1 t2 P)
    rw [GrAlg.comp₂_toLin_apply, GrAlg.whiskerLeft_toLin_tmul, fdot_whiskerRight_tmul] at h
    refine h.trans ?_
    erw [GrBimod.sub_toLin', LinearMap.sub_apply]
    rw [GrAlg.comp₂_toLin_apply, GrAlg.comp₂_toLin_apply, ih (by omega),
      capP_of_lt t1 P (by omega), map_zero, sub_zero]
    exact fdot_whiskerRight_tmul t2 (Ep k i μ π ≫ P) q _

theorem sigmaD_eS (p q : ℕ) (hq : q < μ.1 i.castSucc) (y : P.carrier) :
    (sigmaD t1 t2 P).toLin (eS t1 P p q y) = eT t2 P q p y -
      ∑ s ∈ Finset.range p, (cupLoc t2 P (p - 1 - s)).toLin ((capP t1 P).toLin (eS t1 P s q y)) := by
  induction p with
  | zero => rw [Finset.range_zero, Finset.sum_empty, sub_zero]; exact sigmaD_eS0 t1 t2 P q hq y
  | succ p ih =>
    have h := congrArg (fun φ => GrBimod.Hom.toLin φ (eS t1 P p q y)) (sigmaD_dot_left t1 t2 P)
    rw [GrAlg.comp₂_toLin_apply, dotShift_whiskerRight_tmul] at h
    refine h.trans ?_
    erw [GrBimod.sub_toLin', LinearMap.sub_apply]
    rw [GrAlg.comp₂_toLin_apply, GrAlg.comp₂_toLin_apply, ih, map_sub, map_sum]
    rw [Finset.sum_range_succ, show p + 1 - 1 - p = 0 by omega, sub_sub]
    congr 1
    · rw [GrAlg.whiskerLeft_toLin_tmul, dotShift_whiskerRight_tmul]
    · congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      rw [show p + 1 - 1 - s = p - 1 - s + 1 by omega]
      rfl

/-- The correction coefficients of `σ_ii (ξ^p ⊗ ξ^q ⊗ y)` along the cups. -/
noncomputable def Wf (p q d : ℕ) (y : P.carrier) : P.carrier :=
  if d < p then -(capP t1 P).toLin (eS t1 P (p - 1 - d) q y) else 0

lemma Wf_zero (p q d : ℕ) : Wf t1 P p q d 0 = 0 := by
  unfold Wf; split_ifs <;> simp only [eS_zero, map_zero, neg_zero]

theorem sigmaD_eS' (p q : ℕ) (hp : p ≤ μ.1 i.succ) (hq : q < μ.1 i.castSucc) (y : P.carrier) :
    (sigmaD t1 t2 P).toLin (eS t1 P p q y) = eT t2 P q p y +
      ∑ d ∈ Finset.range (μ.1 i.succ), (cupLoc t2 P d).toLin (Wf t1 P p q d y) := by
  rw [sigmaD_eS t1 t2 P p q hq, sub_eq_add_neg]
  congr 1
  have e : ∑ s ∈ Finset.range p, (cupLoc t2 P (p - 1 - s)).toLin ((capP t1 P).toLin (eS t1 P s q y)) =
      ∑ d ∈ Finset.range (μ.1 i.succ), if d < p then (cupLoc t2 P d).toLin
        ((capP t1 P).toLin (eS t1 P (p - 1 - d) q y)) else 0 :=
    (Finset.sum_congr rfl fun s hs => by
      rw [Finset.mem_range] at hs
      simp only [show p - 1 - (p - 1 - s) = s by omega]).trans
      (sum_reflect_extend (fun d => (cupLoc t2 P d).toLin
        ((capP t1 P).toLin (eS t1 P (p - 1 - d) q y))) hp)
  rw [e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold Wf
  split_ifs
  · rw [map_neg]
  · rw [map_zero, neg_zero]

/-- The cup coefficients of `σ_ii` on the modified basis. -/
noncomputable def Vf (coef : ℕ → Rinv k m (L μ)) (q d : ℕ) (y : P.carrier) : P.carrier :=
  -∑ g ∈ Finset.range (μ.1 i.succ + 1), ((-1 : k) ^ (μ.1 i.succ - g)) •
    (if d < g then (capP t1 P).toLin (eS t1 P (g - 1 - d) q (P.lact (coef (μ.1 i.succ - g)) y))
      else 0)

lemma Vf_zero (coef : ℕ → Rinv k m (L μ)) (q d : ℕ) : Vf t1 P coef q d 0 = 0 := by
  unfold Vf
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun g _ => ?_
  split_ifs <;> simp only [map_zero, eS_zero, smul_zero]

lemma Vf_low (coef : ℕ → Rinv k m (L μ)) (q d : ℕ) (y : P.carrier)
    (h : q + μ.1 i.succ < μ.1 i.castSucc + d) : Vf t1 P coef q d y = 0 := by
  have ha : μ.1 i.castSucc = ν.1 i.castSucc + 1 := t1.1
  unfold Vf
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun g hg => ?_
  rw [Finset.mem_range] at hg
  split_ifs with hdg
  · rw [capP_of_lt t1 P (by omega), smul_zero]
  · rw [smul_zero]

lemma Vf_diag (coef : ℕ → Rinv k m (L μ)) (hcoef : coef 0 = 1) (q d : ℕ) (y : P.carrier)
    (hd : d < μ.1 i.succ) (h : q + μ.1 i.succ = μ.1 i.castSucc + d) : Vf t1 P coef q d y = -y := by
  have ha : μ.1 i.castSucc = ν.1 i.castSucc + 1 := t1.1
  unfold Vf
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [if_pos (by omega), capP_of_eq t1 P (by omega), Nat.sub_self, pow_zero, one_smul, hcoef,
      map_one, Module.End.one_apply]
  · intro g hg
    rw [Finset.mem_range] at hg
    split_ifs with hdg
    · rw [capP_of_lt t1 P (by omega), smul_zero]
    · rw [smul_zero]

lemma esymm_zero_eq_one : Rinv.esymm (L μ) t2.q 0 = (1 : Rinv k m (L μ)) := Rinv.ext (by simp)

theorem sigmaD_sB (q : ℕ) (hq : q < μ.1 i.castSucc) (y : P.carrier) :
    (sigmaD t1 t2 P).toLin (sB t1 P (Rinv.esymm (L μ) t2.q) q y) =
      ∑ d ∈ Finset.range (μ.1 i.succ),
        (cupLoc t2 P d).toLin (Vf t1 P (Rinv.esymm (L μ) t2.q) q d y) := by
  rw [sB, map_sum]
  have e : ∀ g ∈ Finset.range (μ.1 i.succ + 1),
      (sigmaD t1 t2 P).toLin (((-1 : k) ^ (μ.1 i.succ - g)) •
        eS t1 P g q (P.lact (Rinv.esymm (L μ) t2.q (μ.1 i.succ - g)) y)) =
      ((-1 : k) ^ (μ.1 i.succ - g)) • eT t2 P q g (P.lact (Rinv.esymm (L μ) t2.q (μ.1 i.succ - g)) y) -
      ∑ d ∈ Finset.range (μ.1 i.succ), (cupLoc t2 P d).toLin (((-1 : k) ^ (μ.1 i.succ - g)) •
        (if d < g then (capP t1 P).toLin (eS t1 P (g - 1 - d) q
          (P.lact (Rinv.esymm (L μ) t2.q (μ.1 i.succ - g)) y)) else 0)) := by
    intro g hg
    rw [Finset.mem_range] at hg
    rw [map_smul, sigmaD_eS t1 t2 P g q hq, smul_sub]
    congr 1
    have e2 : ∑ s ∈ Finset.range g, (cupLoc t2 P (g - 1 - s)).toLin ((capP t1 P).toLin
        (eS t1 P s q (P.lact (Rinv.esymm (L μ) t2.q (μ.1 i.succ - g)) y))) =
        ∑ d ∈ Finset.range (μ.1 i.succ), if d < g then (cupLoc t2 P d).toLin ((capP t1 P).toLin
          (eS t1 P (g - 1 - d) q (P.lact (Rinv.esymm (L μ) t2.q (μ.1 i.succ - g)) y))) else 0 :=
      (Finset.sum_congr rfl fun s hs => by
        rw [Finset.mem_range] at hs
        simp only [show g - 1 - (g - 1 - s) = s by omega]).trans
        (sum_reflect_extend (fun d => (cupLoc t2 P d).toLin ((capP t1 P).toLin
          (eS t1 P (g - 1 - d) q (P.lact (Rinv.esymm (L μ) t2.q (μ.1 i.succ - g)) y))))
          (by omega : g ≤ μ.1 i.succ))
    rw [e2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul]
    split_ifs
    · rfl
    · rw [map_zero]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
  have h1 : ∑ g ∈ Finset.range (μ.1 i.succ + 1), ((-1 : k) ^ (μ.1 i.succ - g)) •
      eT t2 P q g (P.lact (Rinv.esymm (L μ) t2.q (μ.1 i.succ - g)) y) = 0 := by
    have := congrArg (tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P) (zFs t2 q))
      (E_relation' t2 P y)
    rw [tmul_zero_right, GrBimod.tmul_sum_right] at this
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [tmul_smul_right]
  rw [h1, zero_sub, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← map_sum, ← map_neg]
  rfl

/-- `σ_ii` on the parametrisation. -/
theorem sigmaD_PsiS (Y : ℕ → ℕ → P.carrier) (Z : ℕ → P.carrier) :
    (sigmaD t1 t2 P).toLin (PsiS t1 P (Rinv.esymm (L μ) t2.q) Y Z) =
      ∑ q ∈ Finset.range (μ.1 i.castSucc), ∑ p ∈ Finset.range (μ.1 i.succ), eT t2 P q p (Y p q) +
      ∑ d ∈ Finset.range (μ.1 i.succ), (cupLoc t2 P d).toLin
        (∑ p ∈ Finset.range (μ.1 i.succ), ∑ q ∈ Finset.range (μ.1 i.castSucc), Wf t1 P p q d (Y p q) +
          ∑ q ∈ Finset.range (μ.1 i.castSucc), Vf t1 P (Rinv.esymm (L μ) t2.q) q d (Z q)) := by
  unfold PsiS
  rw [map_add, map_sum]
  have A : ∀ p ∈ Finset.range (μ.1 i.succ), (sigmaD t1 t2 P).toLin
      (∑ q ∈ Finset.range (μ.1 i.castSucc), eS t1 P p q (Y p q)) =
      ∑ q ∈ Finset.range (μ.1 i.castSucc), eT t2 P q p (Y p q) +
      ∑ d ∈ Finset.range (μ.1 i.succ), (cupLoc t2 P d).toLin
        (∑ q ∈ Finset.range (μ.1 i.castSucc), Wf t1 P p q d (Y p q)) := by
    intro p hp
    rw [map_sum, Finset.sum_congr rfl fun q hq => sigmaD_eS' t1 t2 P p q
      (Finset.mem_range.1 hp).le (Finset.mem_range.1 hq) (Y p q), Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => (map_sum (cupLoc t2 P d).toLin _ _).symm
  have B : (sigmaD t1 t2 P).toLin (∑ q ∈ Finset.range (μ.1 i.castSucc),
      sB t1 P (Rinv.esymm (L μ) t2.q) q (Z q)) =
      ∑ d ∈ Finset.range (μ.1 i.succ), (cupLoc t2 P d).toLin
        (∑ q ∈ Finset.range (μ.1 i.castSucc), Vf t1 P (Rinv.esymm (L μ) t2.q) q d (Z q)) := by
    rw [map_sum, Finset.sum_congr rfl fun q hq => sigmaD_sB t1 t2 P q (Finset.mem_range.1 hq) (Z q),
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => (map_sum (cupLoc t2 P d).toLin _ _).symm
  rw [Finset.sum_congr rfl A, B, Finset.sum_add_distrib,
    Finset.sum_comm (s := Finset.range (μ.1 i.succ)) (t := Finset.range (μ.1 i.castSucc)), add_assoc]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← map_sum, ← map_add]

end SigmaD

end Vmn

end CatSW

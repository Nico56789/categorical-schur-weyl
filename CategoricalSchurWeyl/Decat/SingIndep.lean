/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.SingIndepComb
public import CategoricalSchurWeyl.Decat.KSSoergel
public import CategoricalSchurWeyl.Decat.SingBase

/-!
# `[^J𝓑^∅]` has rank at least `|W : W_J|`

For `k` a field, the classes `x_d = res_J [BS(d̲)] ∈ [^J𝓑^∅]` (`xCls J d`), where `d` runs over
the minimal length representatives of the cosets `W_J \ S_m` (`SW.minReps J`) and `d̲` is a
reduced word of `d` (`redWord d`), are linearly independent over `𝒜 = ℤ[v, v⁻¹]`
(**`ksing_indep`**).  Here `BS(d̲) = R ⊗_{R^{s_1}} R ⊗ ⋯ ⊗_{R^{s_r}} R` is the classical
Bott–Samelson bimodule (`classicalBSList`, paper §3.2, Remark 3.1) and `res_J` restricts the
left action to `R^J` (`resK`, realized as `R^{J ∩ ∅} ⊗_R -`; `xCls_eq_resK`).

This is an input (together with Abe's theorem) for eq. (7.1) of the paper
(`\label{eq:factA}`, paper/main.tex l. 3443, §7.2 "The weight spaces", used in Lemma 7.4
`thm:Abe`): the `𝒜`-module `[^J𝓑^∅]` has rank at least the rank `|W : W_J|` of
`\underline{H}_J H` (basis `\underline H_J T_d`, `d ∈ W_J \ S_m` minimal, paper l. 3562).

## Proof

* The ungraded generic-fibre invariant `n_d = nInv (aJ J) (cOf J d) : [^J𝓑^∅] → ℤ`
  (`Decat/SingIndepInv.lean`): the dimension over `Q = Frac(R)` of the space of functionals
  `f : M → Q` with `f(x r) = f(x) r` and `f(a_J x) = d⁻¹(a_J) f(x)`, where `a_J ∈ R^J` separates
  the cosets (`Decat/SingIndepComb.lean`).  It satisfies `n_d(p • x) = p(1) n_d(x)`.
* Triangularity (`n_diag`, `n_off`): `n_d(x_d) ≥ 1`, and `n_{d'}(x_d) = 0` if `d ≠ d'` and
  `ℓ(d) ≤ ℓ(d')` (`Decat/SingIndepBS.lean`, `eq_of_mem_subProds`).
* Hence a relation `∑ g_d x_d = 0` forces `g_d(1) = 0` for all `d`; dividing by `v - 1` (which
  is allowed since `[^J𝓑^∅]` is torsion-free, `ksHyp`) and iterating, every `g_d` is divisible
  by all powers of `v - 1`, so `g_d = 0`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory GrBimod

universe u

namespace Vmn

variable {k : Type u} [Field k] {m : ℕ}

/-- A chosen reduced word of `w ∈ S_m`. -/
noncomputable def redWord (w : Equiv.Perm (Fin m)) : List (Fin (m - 1)) :=
  (exists_reduced_word w).choose

lemma redWord_prod (w : Equiv.Perm (Fin m)) : ((redWord w).map (simpleSwap m)).prod = w :=
  (exists_reduced_word w).choose_spec.1

lemma redWord_length (w : Equiv.Perm (Fin m)) : (redWord w).length = SW.len w :=
  (exists_reduced_word w).choose_spec.2

variable (k) in
/-- The classical Bott–Samelson bimodule `BS(l)` as an object of `𝓑 = ^∅𝓑^∅`. -/
noncomputable def bsObj (l : List (Fin (m - 1))) : Bcat k m :=
  ⟨classicalBSList k m l, isSingSoergel_classicalBSList l⟩

variable (k) in
/-- `res_J BS(l) = R^{J ∩ ∅} ⊗_R BS(l) ∈ ^J𝓑^∅`. -/
noncomputable def resBS (J : Set (Fin (m - 1))) (l : List (Fin (m - 1))) : SBim k m J ∅ :=
  ⟨stepBimod k m J ∅ ≫ classicalBSList k m l, isSingSoergel_res J (bsObj k l)⟩

variable (k) in
/-- **The candidates** `x_d = res_J [BS(d̲)] ∈ [^J𝓑^∅]`. -/
noncomputable def xCls (J : Set (Fin (m - 1))) (d : Equiv.Perm (Fin m)) : KSing k m J :=
  K0.mkGr (resBS k J (redWord d))

/-- `x_d` is `[res_J] [BS(d̲)]`. -/
lemma xCls_eq_resK (J : Set (Fin (m - 1))) (d : Equiv.Perm (Fin m)) :
    xCls k J d = resK k m J (K0.mkGr (bsObj k (redWord d))) :=
  (stepK_mkGr J ∅ (bsObj k (redWord d))).symm

variable (k) in
/-- The eigenvalue `d⁻¹(a_J) ∈ Q` attached to the coset `W_J d`. -/
noncomputable def cOf (J : Set (Fin (m - 1))) (d : Equiv.Perm (Fin m)) : QF k m :=
  ισ k m d⁻¹ (Rinv.incl (Set.empty_subset J) (aJ k J))

lemma ισ_aJ (J : Set (Fin (m - 1))) (σ : Equiv.Perm (Fin m)) :
    ισ k m σ (Rinv.incl (Set.empty_subset J) (aJ k J)) =
      algebraMap (MvPolynomial (Fin m) k) (QF k m) (MvPolynomial.rename σ (aPoly k J)) :=
  rfl

/-- **Diagonal**: `n_d(x_d) ≥ 1`. -/
lemma n_diag (J : Set (Fin (m - 1))) (d : Equiv.Perm (Fin m)) :
    1 ≤ nInv (aJ k J) (cOf k J d) (xCls k J d) := by
  rw [xCls, nInv_mkGr]
  obtain ⟨f, hf, hne⟩ := exists_eig_res (k := k) (redWord d) (aJ k J)
  have hc : ισ k m (twist (redWord d)) (Rinv.incl (Set.empty_subset J) (aJ k J)) = cOf k J d := by
    rw [cOf, twist_eq, redWord_prod]
  have hf' : f ∈ eigDual (ιQ k m) (resBS k J (redWord d)).obj (aJ k J) (cOf k J d) := hc ▸ hf
  have := finiteDimensional_eigDual (ιQ k m)
    (IsSingSoergel.rightFG (resBS k J (redWord d)).property) (aJ k J) (cOf k J d)
  have hpos : 0 < Module.finrank (QF k m)
      (eigDual (ιQ k m) (resBS k J (redWord d)).obj (aJ k J) (cOf k J d)) :=
    Module.finrank_pos_iff_exists_ne_zero.2
      ⟨(⟨f, hf'⟩ : ↥(eigDual (ιQ k m) (resBS k J (redWord d)).obj (aJ k J) (cOf k J d))),
        fun h => hne (congrArg Subtype.val h)⟩
  omega

/-- **Off-diagonal**: `n_{d'}(x_d) = 0` if `d ≠ d'`, `ℓ(d) ≤ ℓ(d')`, `d'` minimal. -/
lemma n_off (J : Set (Fin (m - 1))) {d d' : Equiv.Perm (Fin m)} (hd' : d' ∈ SW.minReps J)
    (hle : SW.len d ≤ SW.len d') (hne : d ≠ d') :
    nInv (aJ k J) (cOf k J d') (xCls k J d) = 0 := by
  rw [xCls, nInv_mkGr, Nat.cast_eq_zero]
  suffices h : ∀ f : eigDual (ιQ k m) (resBS k J (redWord d)).obj (aJ k J) (cOf k J d'), f = 0 by
    have : Subsingleton (eigDual (ιQ k m) (resBS k J (redWord d)).obj (aJ k J) (cOf k J d')) :=
      ⟨fun f g => by rw [h f, h g]⟩
    exact Module.finrank_zero_of_subsingleton
  intro f
  by_contra hf
  obtain ⟨σ, hσ, hc⟩ := eig_res_root (k := k) (redWord d) (aJ k J) (cOf k J d') f.1 f.2
    (fun h => hf (Subtype.ext h))
  rw [cOf, ισ_aJ, ισ_aJ] at hc
  have hren := IsFractionRing.injective (MvPolynomial (Fin m) k) (QF k m) hc
  have hpar := mem_parabolic_of_rename_eq J hren.symm
  exact hne (eq_of_mem_subProds hd' (redWord_prod d) (redWord_length d) hle hσ hpar)

lemma T_one_sub_one_ne_zero : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)) h
  simp [LaurentPolynomial.eval₂_T] at this

/-- **Linear independence of the `x_d`** over `𝒜`: `[^J𝓑^∅]` has rank at least
`|W_J \ S_m| = |S_m : W_J|` (`k` a field). -/
theorem ksing_indep (J : Set (Fin (m - 1))) :
    ∃ f : ↥(SW.minReps J) → KSing k m J, LinearIndependent (LaurentPolynomial ℤ) f := by
  refine ⟨fun d => xCls k J d.1, ?_⟩
  rw [Fintype.linearIndependent_iff]
  -- Step A: the values at `v = 1` vanish.
  have stepA : ∀ g : ↥(SW.minReps J) → LaurentPolynomial ℤ,
      ∑ i, g i • xCls k J i.1 = 0 → ∀ i, evalOne (g i) = 0 := by
    intro g hg
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    obtain ⟨i₀, hi₀, hmax⟩ := (Finset.univ.filter fun j => evalOne (g j) ≠ 0).exists_max_image
      (fun j => SW.len j.1) ⟨i, by simp [hi]⟩
    have h0 := congrArg (nInv (aJ k J) (cOf k J i₀.1)) hg
    rw [map_sum, map_zero] at h0
    simp only [nInv_smul] at h0
    rw [Finset.sum_eq_single i₀] at h0
    · have h1 := n_diag (k := k) J i₀.1
      rcases mul_eq_zero.1 h0 with h | h
      · simp at hi₀
        exact hi₀ h
      · omega
    · intro j _ hj
      by_cases hgj : evalOne (g j) = 0
      · simp [hgj]
      · rw [n_off J i₀.2 (hmax j (by simp [hgj])) (fun h => hj (Subtype.ext h)), mul_zero]
    · simp
  -- Step B: divisibility by all powers of `v - 1`.
  have stepB : ∀ N : ℕ, ∀ g : ↥(SW.minReps J) → LaurentPolynomial ℤ,
      ∑ i, g i • xCls k J i.1 = 0 → ∀ i, (LaurentPolynomial.T 1 - 1) ^ N ∣ g i := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro g hg i
      have hA := stepA g hg
      choose h hh using fun i => dvd_of_evalOne_eq_zero (hA i)
      have hsum : ∑ i, h i • xCls k J i.1 = 0 := by
        apply (ksHyp k m).torsionFree J T_one_sub_one_ne_zero
        rw [Finset.smul_sum]
        simp_rw [smul_smul, ← hh]
        exact hg
      obtain ⟨q, hq⟩ := ih h hsum i
      exact ⟨q, by rw [hh i, hq, pow_succ]; ring⟩
  intro g hg i
  by_contra hne
  obtain ⟨N, hN⟩ := exists_not_dvd_pow hne
  exact hN (stepB N g hg i)

end Vmn

end CatSW

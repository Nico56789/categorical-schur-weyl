/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.AbeCatOrdinary
public import CategoricalSchurWeyl.Decat.SingIndep

/-!
# Lemma 7.4, Theorem 7.5, Theorem 7.7 with Abe's categorification theorem as only hypothesis

`Decat/AbeCat.lean` proves eq. (7.1) (`eq:factA`) from Abe's categorification theorem
(`AbeCatData`) and a lower bound for the rank of `[^J𝓑^∅]` (`hInd`); `Decat/SingIndep.lean`
proves that lower bound (`ksing_indep`).  Hence (for `k` a field):

* `abeFull_of_abeCat`, `abeFull_iff_abeCat`: `AbeFull k m ↔ AbeCat k m`;
* `eq_factA`: eq. (7.1) as a theorem;
* `lemma_7_4_abeCat`, `theorem_7_5_abeCat`, `theorem_7_7_abeCat`: Lemma 7.4 (`thm:Abe`),
  Theorem 7.5 (`thm:decatV`), Theorem 7.7 (`decategorification`) with `AbeCat k m` as their only
  external hypothesis (`abeFull_of_abeCatOrdinary` for the ordinary category of Soergel
  bimodules).
-/

@[expose] public section

open CategoryTheory LaurentPolynomial

namespace CatSW

namespace Vmn

universe u

variable (k : Type u) [Field k] (m : ℕ)

/-- **Abe's categorification theorem implies the full hypothesis (Abe)** (`k` a field):
eq. (7.1) is a consequence of `ch [B_s{1}] = \underline H_s`. -/
theorem abeFull_of_abeCat : AbeCat k m → AbeFull k m := fun h =>
  abeFull_of_abeCat_of_indep h (fun J => ksing_indep (k := k) (m := m) J)

/-- **`AbeFull k m ↔ AbeCat k m`** (`k` a field). -/
theorem abeFull_iff_abeCat : AbeFull k m ↔ AbeCat k m :=
  ⟨AbeFull.abeCat, abeFull_of_abeCat k m⟩

variable {k m} in
/-- **Eq. (7.1)** (`eq:factA`, paper/main.tex §7.2), proved from Abe's categorification theorem:
`ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J` for every `J ⊆ S`. -/
theorem eq_factA (d : AbeCatData k m) (J : Set (Fin (m - 1))) :
    d.ch (K0.mkGr (RJR k m J)) = (T (-lenJ J) : LA) • (SW.HJ SW.vT J : HA m) :=
  abe_ch_RJR_of_indep d J (ksing_indep (k := k) (m := m) J)

/-- `AbeCatOrdinary k m → AbeFull k m`. -/
theorem abeFull_of_abeCatOrdinary (h : AbeCatOrdinary k m) : AbeFull k m :=
  abeFull_of_abeCat k m (abeCatOrdinary_iff.1 h)

/-- **Lemma 7.4** (`thm:Abe`, paper/main.tex §7.2), with Abe's categorification theorem
`AbeCat k m` as only external hypothesis (same conclusion as `Vmn.lemma_7_4`). -/
theorem lemma_7_4_abeCat (hA : AbeCat k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ J : Set (Fin (m - 1)), ∃ chJ : KSing k m J ≃ₗ[LA] SW.rightIdeal SW.vT J,
        (∀ M : SBim k m J ∅, ∃ hM : IsSingSoergel k m ∅ ∅ (stepBimod k m ∅ J ≫ M.obj),
          (chJ (K0.mkGr M) : HA m) =
            (T (lenJ J) : LA) • ch (K0.mkGr (⟨_, hM⟩ : Bcat k m))) ∧
        (∀ (b : KB k m) (x : KSing k m J),
          (chJ (K0.rightActSing J b x) : HA m) = (chJ x : HA m) * ch b) ∧
        (chJ (classRsing J) : HA m) = SW.HJ SW.vT J :=
  lemma_7_4 k m (abeFull_of_abeCat k m hA)

/-- **Theorem 7.5** (`thm:decatV`, paper/main.tex §7.3), with `AbeCat k m` as only external
hypothesis (same conclusion as `Vmn.theorem_7_5`). -/
theorem theorem_7_5_abeCat (hA : AbeCat k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ (n : ℕ) (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i),
        ∃ Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m,
          IsPsi τ ch Ψ ∧
          (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp τ ch Ψ' → Ψ' = Ψ) ∧
          ∀ μ : WeakComp n m,
            ∃ e : KSing k m (WeakComp.L μ) ≃ₗ[LA] SW.weightSpace (A := LA) (m := m) μ.1,
              ∀ x, (e x : SW.Tensor LA n m) = Ψ (K0.wtIncl μ x) :=
  theorem_7_5 k m (abeFull_of_abeCat k m hA)

/-- **Theorem 7.7** (`decategorification`, paper/main.tex §7.4), with `AbeCat k m` as only
external hypothesis (same conclusion as `Vmn.theorem_7_7`). -/
theorem theorem_7_7_abeCat (n : ℕ) (hA : AbeCat k m) :
    ∃ (ch : KB k m ≃ₐ[LA] HA m) (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m)
      (hΨ : IsPsi (τKL k n m) ch Ψ),
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp (τKL k n m) ch Ψ' → Ψ' = Ψ) ∧
      (∀ B : Bcat k m, FH (τKL k n m) ch (MulOpposite.op (ch (K0.mkGr B))) =
        MulOpposite.op (K0.mk ((Φgr (τKL k n m)).obj ⟨B⟩))) ∧
      (∀ (a : EndGrK (τKL k n m)) (y : SW.Tensor LA n m),
        (alphaAlg hΨ a : Module.End LA (SW.Tensor LA n m)) y = Ψ (K0.act a.unop (Ψ.symm y))) ∧
      (alphaAlg hΨ).comp (FH (τKL k n m) ch) = SW.rhoU (n := n) SW.vT ∧
      (1 ≤ n → 1 ≤ m → m ≤ n + 1 →
        ∃ (eF : (HA m)ᵐᵒᵖ ≃ₐ[LA] EndGrK (τKL k n m))
          (eα : EndGrK (τKL k n m) ≃ₐ[LA] SW.udotCentralizer LA SW.vT n m)
          (eρ : (HA m)ᵐᵒᵖ ≃ₐ[LA] SW.udotCentralizer LA SW.vT n m),
          (eF : (HA m)ᵐᵒᵖ →ₐ[LA] EndGrK (τKL k n m)) = FH (τKL k n m) ch ∧
          (eα : EndGrK (τKL k n m) →ₐ[LA] SW.udotCentralizer LA SW.vT n m) = alphaAlg hΨ ∧
          (eρ : (HA m)ᵐᵒᵖ →ₐ[LA] SW.udotCentralizer LA SW.vT n m) = SW.rhoU SW.vT) :=
  theorem_7_7 k m n (abeFull_of_abeCat k m hA)

end Vmn

end CatSW

/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.Thm76
public import CategoricalSchurWeyl.Decat.KSSoergel

/-!
# Section 7.2–7.4 over a field: the only external input is Abe's theorem

**Numbering.** This file uses the final numbering of the paper (Lemma 7.4 `thm:Abe`, Theorem 7.5
`thm:decatV`, Proposition 7.6 `prop:SW`, Theorem 7.7 `decategorification`, Corollary 7.8 `cor:SW`).
The internal names (`lemma_7_3_field`, `theorem_7_4_field`, `theorem_7_6_field`) follow an earlier,
off-by-one numbering and are kept unchanged; the paper-numbered aliases are in
`CategoricalSchurWeyl/Main.lean`.

For `k` a field, the Krull–Schmidt hypothesis `KSHyp` is the theorem `Vmn.ksHyp`
(`Decat/KSSoergel.lean`).  Hence Lemma 7.4, Theorem 7.5 and Theorem 7.7 depend on exactly one
external input, `AbeFull k m`: Abe's categorification theorem `ch : [𝓑_m] ≅ H` with
`ch [B_s] = \underline H_s` ([AbeBim]) together with eq. (7.1)
`ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J` ([AbeOneSided]).
-/

@[expose] public section

open CategoryTheory LaurentPolynomial

namespace CatSW

namespace Vmn

universe u

variable (k : Type u) [Field k] (n m : ℕ)

/-- The weak Krull–Schmidt hypothesis holds over a field. -/
theorem ksWeak : KSWeak k m := (ksHyp k m).toWeak

/-- **Lemma 7.4** over a field, assuming only Abe's theorem.
(= Lemma 7.4 `thm:Abe` of the final numbering; the name follows an earlier, off-by-one numbering of
the paper.  Final form: `Vmn.lemma_7_4`.) -/
theorem lemma_7_3_field (hA : AbeFull k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ J : Set (Fin (m - 1)), Lemma73Statement ch J (SW.HJ SW.vT J) (lenJ J) :=
  lemma_7_3 hA (ksWeak k m)

/-- **Theorem 7.5** over a field, assuming only Abe's theorem.
(= Theorem 7.5 `thm:decatV` of the final numbering; the name follows an earlier, off-by-one
numbering of the paper.  Final form: `Vmn.theorem_7_5`.) -/
theorem theorem_7_4_field (hA : AbeFull k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ (n : ℕ) (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i),
        Thm74Statement τ ch :=
  theorem_7_4 hA (ksWeak k m)

/-- **Theorem 7.7** (decategorification) over a field, for the Khovanov–Lauda 2-representation,
assuming only Abe's theorem: `α` takes values in `End_{U̇_𝒜}(V_𝒜^{⊗ m})`, `α ∘ [F] ∘ ch⁻¹ = ρ`,
and for `n ≥ 1`, `1 ≤ m ≤ n + 1` the three maps `[F]`, `α`, `ρ` are bijective.
(= Theorem 7.7 `decategorification` of the final numbering; the name follows an earlier, off-by-one
numbering of the paper.  Bundled final form: `Vmn.theorem_7_7`.) -/
theorem theorem_7_6_field (hA : AbeFull k m) :
    ∃ (ch : KB k m ≃ₐ[LA] HA m) (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m),
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      IsPsi (τKL k n m) ch Ψ ∧
      (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp (τKL k n m) ch Ψ' → Ψ' = Ψ) ∧
      (∀ a : K0 (EndGr (DKL k n m)),
        alpha (τKL k n m) Ψ a ∈ SW.udotCentralizer LA SW.vT n m) ∧
      (∀ a b : K0 (EndGr (DKL k n m)),
        alpha (τKL k n m) Ψ (a * b) = alpha (τKL k n m) Ψ b * alpha (τKL k n m) Ψ a) ∧
      (∀ h : HA m, alpha (τKL k n m) Ψ (PhiKL k n m (ch.symm h)) =
        SW.rho SW.vT (MulOpposite.op h)) ∧
      (1 ≤ n → 1 ≤ m → m ≤ n + 1 →
        Function.Bijective (PhiKL k n m) ∧
        Function.Injective (alpha (τKL k n m) Ψ) ∧
        Set.range (alpha (τKL k n m) Ψ) = (SW.udotCentralizer LA SW.vT n m : Set _) ∧
        Function.Bijective (SW.rhoU (n := n) SW.vT :
          (HA m)ᵐᵒᵖ → SW.udotCentralizer LA SW.vT n m)) :=
  theorem_7_6 hA (ksWeak k m)

end Vmn

end CatSW

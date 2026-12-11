/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.External

/-!
# Target statements of Section 7 (Lemma 7.4, Theorems 7.5 and 7.7) — statements only

**Numbering.** This file uses the final numbering of the paper (Lemma 7.4 `thm:Abe`, Theorem 7.5
`thm:decatV`, Proposition 7.6 `prop:SW`, Theorem 7.7 `decategorification`, Corollary 7.8 `cor:SW`).
The internal names (`Lemma73Statement`, `Thm74Statement`, `Thm76Statement`) follow an earlier,
off-by-one numbering and are kept unchanged; the paper-numbered aliases are in
`CategoricalSchurWeyl/Main.lean`.

This file contains **no proofs and no hypotheses**: it only defines `Prop`s which state the
remaining results of Section 7 in terms of the split Grothendieck groups of `Decat/*.lean`, so
that they typecheck and can be proved later.  (Nothing here is assumed anywhere.)

* `Lemma73Statement ch J HJ ℓJ` — Lemma 7.4 (`thm:Abe`), with `HJ = \underline H_J`,
  `ℓJ = ℓ(w_J)` supplied as parameters.
* `PsiProp τ ch Ψ`, `Thm74Statement τ ch` — Theorem 7.5 (`thm:decatV`).
* `alpha Ψ`, `Thm76Statement τ ch Ψ` — Theorem 7.7 (`decategorification`).

Also proved here: `PhiRingHom_bijective` (the part of Theorem 7.7 about `[F]`, from
Theorem 7.2), `alpha_mul` (`α(ab) = α(b) α(a)`: with the reversed product of
`K0 (EndGr D)`, `α` is an algebra *anti*-homomorphism, i.e. a homomorphism from the paper's
`[End^gr]`), `alpha_one`.
-/

@[expose] public section

open CategoryTheory

namespace CatSW

namespace Vmn

universe u

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### Lemma 7.4 -/

/-- **TARGET: Lemma 7.4** (`thm:Abe`).  For `J ⊆ S`, with `HJ = \underline H_J` and `ℓJ = ℓ(w_J)`:
there is an `𝒜`-linear map `ch_J : [^J𝓑^∅] → H` with
`ch_J [M] = v^{ℓ(w_J)} ch [R ⊗_{R^J} M]` (in particular `R ⊗_{R^J} M` is a Soergel bimodule), which
is right `H`-linear (`ch_J([M][B]) = ch_J[M] ch[B]`), injective, with image the right ideal
`\underline H_J H`, and `ch_J [R] = \underline H_J`.
(= Lemma 7.4 of the final numbering; the name follows an earlier, off-by-one numbering of the
paper.) -/
def Lemma73Statement (ch : KB k m ≃ₐ[LA] HA m) (J : Set (Fin (m - 1))) (HJ : HA m) (ℓJ : ℤ) :
    Prop :=
  ∃ chJ : KSing k m J →ₗ[LA] HA m,
    (∀ M : SBim k m J ∅, ∃ hM : IsSingSoergel k m ∅ ∅ (stepBimod k m ∅ J ≫ M.obj),
      chJ (K0.mkGr M) = (LaurentPolynomial.T ℓJ : LA) • ch (K0.mkGr (⟨_, hM⟩ : Bcat k m))) ∧
    (∀ (b : KB k m) (x : KSing k m J), chJ (K0.rightActSing J b x) = chJ x * ch b) ∧
    Function.Injective chJ ∧
    Set.range chJ = Set.range (fun h : HA m => HJ * h) ∧
    chJ (classRsing J) = HJ

/-! ### Theorem 7.5 -/

variable [IsDomain k]
  (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- The right action of `[𝓑]` on `[𝒱_{m,n}]`, `[M]·[B] = [M ⊗_R B]` (it does not depend on `τ`,
see `K0.rightAct_mkGr_mkGr`). -/
noncomputable abbrev rightActV (x : KV k n m) (b : KB k m) : KV k n m :=
  K0.rightAct (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ) x b

/-- The defining properties of `Ψ` in Theorem 7.5: right `H`-linear (via `ch`) and
`Ψ [R_μ] = u_{t_μ}`. -/
def PsiProp (ch : KB k m ≃ₐ[LA] HA m) (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m) : Prop :=
  (∀ (x : KV k n m) (b : KB k m),
    Ψ (rightActV τ x b) = SW.rho SW.vT (MulOpposite.op (ch b)) (Ψ x)) ∧
  ∀ μ : WeakComp n m, Ψ (classR n μ) = SW.u (SW.tOf μ.1)

/-- **TARGET: Theorem 7.5** (`thm:decatV`).  There is a unique isomorphism of right `H`-modules
`Ψ : [𝒱_{m,n}] ≅ V_𝒜^{⊗ m}` with `Ψ [R_μ] = u_{t_μ}`; it identifies `[𝒱_μ]` with the weight
space of weight `μ`, and `Ψ [E_i M] = e_i Ψ [M]`, `Ψ [F_i M] = f_i Ψ [M]`.
(= Theorem 7.5 of the final numbering; the name follows an earlier, off-by-one numbering of the
paper.) -/
def Thm74Statement (ch : KB k m ≃ₐ[LA] HA m) : Prop :=
  ∃ Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m,
    PsiProp τ ch Ψ ∧
    (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp τ ch Ψ' → Ψ' = Ψ) ∧
    (∀ (μ : WeakComp n m) (x : KSing k m (WeakComp.L μ)),
      SW.proj μ.1 (Ψ (K0.wtIncl μ x)) = Ψ (K0.wtIncl μ x)) ∧
    (∀ (μ : WeakComp n m) (y : SW.Tensor LA n m), SW.proj μ.1 y = y →
      ∃ x : KSing k m (WeakComp.L μ), Ψ (K0.wtIncl μ x) = y) ∧
    (∀ (i : Fin n) (x : KV k n m), Ψ (K0.Ecls (D_isGradedDatum τ) i x) = SW.eOp SW.vT i (Ψ x)) ∧
    (∀ (i : Fin n) (x : KV k n m), Ψ (K0.Fcls (D_isGradedDatum τ) i x) = SW.fOp SW.vT i (Ψ x))

/-! ### Theorem 7.7 -/

/-- The map `α : [End^gr_𝒜(𝒱_{m,n})] → End_𝒜(V_𝒜^{⊗ m})`, `α(a) = Ψ ∘ [a] ∘ Ψ⁻¹`. -/
noncomputable def alpha (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m) (a : K0 (EndGr (D τ))) :
    Module.End LA (SW.Tensor LA n m) :=
  Ψ.toLinearMap ∘ₗ K0.actₗ a ∘ₗ Ψ.symm.toLinearMap

/-- `α(a b) = α(b) α(a)`: with the reversed product `[G][H] = [H ∘ G]` of `K0 (EndGr D)`, `α` is
an anti-homomorphism, i.e. an algebra homomorphism from the paper's `[End^gr]`. -/
lemma alpha_mul (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m) (a b : K0 (EndGr (D τ))) :
    alpha τ Ψ (a * b) = alpha τ Ψ b * alpha τ Ψ a := by
  ext y
  simp [alpha, K0.act_mul]

lemma alpha_one (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m) : alpha τ Ψ 1 = 1 := by
  ext y
  simp [alpha, K0.act_one]

/-- **TARGET: Theorem 7.7** (`decategorification`), for a `Ψ` as in Theorem 7.5:
`α` takes values in `End_{U̇_𝒜}(V_𝒜^{⊗ m})`; under `[𝓑_m] ≅ H` the composite
`H^op → [End^gr] → End_{U̇_𝒜}(V^{⊗ m})` is the right action `ρ`; and if `n ≥ 1`, `1 ≤ m ≤ n + 1`
(and under the external hypothesis `ExternalKL` of Theorem 7.2), `[F]` and `α` are bijective
onto `[End^gr]`, resp. `End_{U̇_𝒜}(V_𝒜^{⊗ m})`.
(= Theorem 7.7 of the final numbering; the name follows an earlier, off-by-one numbering of the
paper.) -/
def Thm76Statement (ch : KB k m ≃ₐ[LA] HA m) (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m) : Prop :=
  (∀ a : K0 (EndGr (D τ)), alpha τ Ψ a ∈ SW.udotCentralizer LA SW.vT n m) ∧
  (∀ h : HA m, alpha τ Ψ (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)
      (ch.symm h)) = SW.rho SW.vT (MulOpposite.op h)) ∧
  (ExternalKL τ (Zsys τ) → 1 ≤ m → 1 ≤ n → m ≤ n + 1 →
    Function.Bijective (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)) ∧
    Function.Injective (alpha τ Ψ) ∧
    Set.range (alpha τ Ψ) = (SW.udotCentralizer LA SW.vT n m : Set _))

/-- **Proved part of Theorem 7.7**: in the range of Theorem 7.2 (`1 ≤ m ≤ n + 1`, `n ≥ 1`, under
`ExternalKL`), `[F] : [𝓑_m] → [End^gr_𝒜(𝒱_{m,n})]` is bijective, since `F^gr` is an additive
equivalence. -/
theorem PhiRingHom_bijective (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) :
    Function.Bijective (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)) := by
  have := theoremA_graded_isEquivalence τ hext hm hmn hn
  let _ := Φgr_additive (Φ τ) (Φ_gradedFunctorHyp τ)
  exact K0.map_bijective_of_isEquivalence (Φgr τ)

end Vmn

end CatSW

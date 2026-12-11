/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.Thm74
public import CategoricalSchurWeyl.Soergel.MainTheorems

/-!
# Theorem 7.7 (`decategorification`)

**Numbering.** This file uses the final numbering of the paper (Lemma 7.4 `thm:Abe`, Theorem 7.5
`thm:decatV`, Proposition 7.6 `prop:SW`, Theorem 7.7 `decategorification`, Corollary 7.8 `cor:SW`).
The internal names (file `Thm76.lean`, `theorem_7_6`, `theorem_7_6'`, `thm76_of`) follow an earlier,
off-by-one numbering and are kept unchanged; the paper-numbered aliases are in
`CategoricalSchurWeyl/Main.lean`.

For a `Ψ : [𝒱_{m,n}] ≃ V_𝒜^{⊗ m}` as in Theorem 7.5 (`IsPsi τ ch Ψ`), the map
`α : [End^gr_𝒜(𝒱_{m,n})] → End_𝒜(V^{⊗ m})`, `α(a) = Ψ ∘ [a] ∘ Ψ⁻¹` (`alpha`):

* takes values in `End_{U̇_𝒜}(V_𝒜^{⊗ m})` (`alpha_mem_udotCentralizer`): `[G]` commutes with the
  weight idempotents (`act_wtIncl_wtProj`: `G` preserves weights) and with `[E_i]`, `[F_i]`
  (`K0.Ecls_act`, `K0.Fcls_act`), hence `α(a)` commutes with `1_λ`, `e_i`, `f_i`, and then with
  the divided powers by cancelling quantum factorials over `𝒜` (`commute_of_smul_eq`,
  `SW.qFact_smul_eDiv`, `SW.qFact_vT_ne_zero`: tensor space is torsion-free);
* satisfies `α([F](ch⁻¹ h)) = ρ(h)` (`alpha_PhiRingHom`);
* is bijective onto `End_{U̇_𝒜}(V^{⊗ m})` whenever `[F]` is bijective and `m ≤ n + 1`
  (`alpha_injective`, `range_alpha`), by Proposition 7.6 (`SW.rhoU_bijective`).

`thm76_of`: `Thm76Statement τ ch Ψ` for every `τ`.  `theorem_7_6`: the final statement for the
Khovanov–Lauda datum `τKL`, where Theorem 7.2 is unconditional (`Vmn.externalKL`), so that the
only hypotheses are (Abe) and (Krull–Schmidt).

## Product conventions

`K0 (EndGr D)` carries the product `[G][H] = [G ⊗ H] = [H ∘ G]` (the monoidal structure of
`End_𝒜(𝒱)` is `G ⊗ H = G ⋙ H`), i.e. it is the **opposite** of the paper's ring
`[End^gr_{𝒜_{n+1}}(𝒱_{m,n})]` (product = composition).  Accordingly:
* `K0.PhiRingHom : [𝓑_m] →+* K0 (EndGr D)` is a ring homomorphism; in the paper's conventions it
  is the algebra homomorphism `[F] : H^op → [End^gr]` (`F_{B ⊗ B'} ≅ F_{B'} ∘ F_B`);
* `α(a b) = α(b) α(a)` (`alpha_mul`): `α` is a ring homomorphism from the paper's `[End^gr]`;
* the composite `h ↦ α([F](ch⁻¹ h)) = ρ(h)` is the right action of `H` on tensor space, an
  algebra homomorphism `H^op → End_{U̇_𝒜}(V^{⊗ m})` (`ρ(h h') = ρ(h') ρ(h)`).
-/

@[expose] public section

open CategoryTheory LaurentPolynomial

namespace CatSW

namespace Vmn

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
  (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- Cancelling a nonzero scalar of `𝒜` (tensor space is torsion-free): if `c • X = Y` and `φ`
commutes with `Y`, then `φ` commutes with `X`. -/
lemma commute_of_smul_eq {c : LA} (hc : c ≠ 0)
    {φ X Y : Module.End LA (SW.Tensor LA n m)} (hX : c • X = Y) (h : Commute φ Y) :
    Commute φ X := by
  apply SW.End_smul_cancel_laurent hc
  rw [← mul_smul_comm, hX, ← smul_mul_assoc, hX]
  exact h.eq

section Alpha

variable {τ} {ch : KB k m ≃ₐ[LA] HA m} {Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m}

lemma alpha_apply (a : K0 (EndGr (D τ))) (y : SW.Tensor LA n m) :
    alpha τ Ψ a y = Ψ (K0.act a (Ψ.symm y)) := rfl

variable (hΨ : IsPsi τ ch Ψ)
include hΨ

/-- `1_λ Ψ(x) = ∑_{μ = λ} Ψ(ι_μ e_μ x)`. -/
lemma IsPsi.proj_apply (lam : Fin (n + 1) → ℕ) (x : KV k n m) :
    SW.proj lam (Ψ x) =
      ∑ μ : WeakComp n m, if lam = μ.1 then Ψ (K0.wtIncl μ (K0.wtProj μ x)) else 0 := by
  conv_lhs => rw [← K0.sum_wtIncl_wtProj x]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun μ _ => proj_of_proj_eq lam μ.1 (hΨ.wt μ _)

/-- `α(a)` commutes with the weight projections `1_λ`. -/
lemma alpha_commute_proj (a : K0 (EndGr (D τ))) (lam : Fin (n + 1) → ℕ) :
    Commute (alpha τ Ψ a) (SW.proj lam) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Ψ.surjective y
  simp only [mul_apply_eq_comp, alpha_apply, LinearEquiv.symm_apply_apply]
  rw [hΨ.proj_apply lam x, hΨ.proj_apply lam (K0.act a x)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs
  · rw [LinearEquiv.symm_apply_apply, act_wtIncl_wtProj]
  · simp

/-- `α(a)` commutes with `e_i`. -/
lemma alpha_commute_eOp (a : K0 (EndGr (D τ))) (i : Fin n) :
    Commute (alpha τ Ψ a) (SW.eOp SW.vT i) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Ψ.surjective y
  simp only [mul_apply_eq_comp, alpha_apply, LinearEquiv.symm_apply_apply]
  rw [← hΨ.E, LinearEquiv.symm_apply_apply, ← K0.Ecls_act, hΨ.E]

/-- `α(a)` commutes with `f_i`. -/
lemma alpha_commute_fOp (a : K0 (EndGr (D τ))) (i : Fin n) :
    Commute (alpha τ Ψ a) (SW.fOp SW.vT i) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Ψ.surjective y
  simp only [mul_apply_eq_comp, alpha_apply, LinearEquiv.symm_apply_apply]
  rw [← hΨ.F, LinearEquiv.symm_apply_apply, ← K0.Fcls_act, hΨ.F]

/-- **`α(a) ∈ End_{U̇_𝒜}(V^{⊗ m})`**: it commutes with the weight projections and with all
divided powers (by cancelling quantum factorials over `𝒜`). -/
theorem alpha_mem_udotCentralizer (a : K0 (EndGr (D τ))) :
    alpha τ Ψ a ∈ SW.udotCentralizer LA SW.vT n m := by
  rw [SW.mem_udotCentralizer_iff]
  refine ⟨fun lam => alpha_commute_proj hΨ a lam, fun i r => ?_, fun i r => ?_⟩
  · exact commute_of_smul_eq (SW.qFact_vT_ne_zero r) (SW.qFact_smul_eDiv SW.vT i r)
      ((alpha_commute_eOp hΨ a i).pow_right r)
  · exact commute_of_smul_eq (SW.qFact_vT_ne_zero r) (SW.qFact_smul_fDiv SW.vT i r)
      ((alpha_commute_fOp hΨ a i).pow_right r)

/-- **`α ∘ [F] ∘ ch⁻¹ = ρ`**: `α([F](ch⁻¹ h)) = ρ(h)`, the right action of `h` on tensor space
(by Theorem 7.5, `[M] ↦ [M ⊗_R B]` corresponds to right multiplication by `ch(B)`). -/
theorem alpha_PhiRingHom (h : HA m) :
    alpha τ Ψ (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ) (ch.symm h)) =
      SW.rho SW.vT (MulOpposite.op h) := by
  apply LinearMap.ext
  intro y
  rw [alpha_apply, ← K0.rightAct_eq_act]
  have := hΨ.rightAct (Ψ.symm y) (ch.symm h)
  rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  exact this

/-- If `[F]` is surjective and `m ≤ n + 1`, then `α` is injective. -/
theorem alpha_injective
    (hF : Function.Surjective
      (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)))
    (hmn : m ≤ n + 1) : Function.Injective (alpha τ Ψ) := by
  intro a a' haa
  obtain ⟨b, rfl⟩ := hF a
  obtain ⟨b', rfl⟩ := hF a'
  have e1 := alpha_PhiRingHom hΨ (ch b)
  have e2 := alpha_PhiRingHom hΨ (ch b')
  rw [AlgEquiv.symm_apply_apply] at e1 e2
  rw [e1, e2] at haa
  have h3 : SW.rhoU (n := n) SW.vT (MulOpposite.op (ch b)) =
      SW.rhoU (n := n) SW.vT (MulOpposite.op (ch b')) :=
    Subtype.ext (by simpa using haa)
  have h4 := (SW.rhoU_bijective SW.vT hmn).1 h3
  rw [MulOpposite.op_inj] at h4
  rw [ch.injective h4]

/-- If `m ≤ n + 1`, the image of `α` is all of `End_{U̇_𝒜}(V^{⊗ m})` (already the image of
`α ∘ [F]` is, by Proposition 7.6). -/
theorem range_alpha (hmn : m ≤ n + 1) :
    Set.range (alpha τ Ψ) = (SW.udotCentralizer LA SW.vT n m : Set _) := by
  ext φ
  constructor
  · rintro ⟨a, rfl⟩
    exact alpha_mem_udotCentralizer hΨ a
  · intro hφ
    obtain ⟨x, hx⟩ := (SW.rhoU_bijective (n := n) SW.vT hmn).2 ⟨φ, hφ⟩
    refine ⟨K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)
      (ch.symm x.unop), ?_⟩
    rw [alpha_PhiRingHom hΨ, MulOpposite.op_unop]
    exact congrArg Subtype.val hx

/-- **`Thm76Statement τ ch Ψ`** for every `Ψ` as in Theorem 7.5 and every `τ`.
(= Theorem 7.7 of the final numbering; the name follows an earlier, off-by-one numbering of the
paper.) -/
theorem thm76_of : Thm76Statement τ ch Ψ :=
  ⟨alpha_mem_udotCentralizer hΨ, alpha_PhiRingHom hΨ, fun hext hm hn hmn =>
    have hF := PhiRingHom_bijective τ hext hm hmn hn
    ⟨hF, alpha_injective hΨ hF.2 hmn, range_alpha hΨ hmn⟩⟩

end Alpha

variable (k n m) in
/-- `[F] : [𝓑_m] → [End^gr_𝒜(𝒱_{m,n})]` for the Khovanov–Lauda datum. -/
noncomputable abbrev PhiKL : KB k m →+* K0 (EndGr (DKL k n m)) :=
  K0.PhiRingHom (Φ (τKL k n m)) (Φ_gradedFunctorHyp _) (Φ_gradedMonoidalHyp _)

/-- **Theorem 7.7** (`decategorification`), for the Khovanov–Lauda 2-representation
`𝒱_{m,n}` (`τ = τKL`).  Let `ch : [𝓑_m] ≃ H` be Abe's character isomorphism
(`ch [R ⊗_{R^s} R{1}] = \underline H_s`) and `Ψ` the isomorphism of Theorem 7.5 (characterized
by `PsiProp`).  Then, with `α(a) = Ψ ∘ [a] ∘ Ψ⁻¹`:

1. `α` takes values in `End_{U̇_𝒜}(V_𝒜^{⊗ m})` (commutes with weight projections and all
   divided powers);
2. `α(a b) = α(b) α(a)`, where the product of `K0 (EndGr _)` is `[G][H] = [H ∘ G]` — i.e. `α`
   is multiplicative for the paper's composition product on `[End^gr]`;
   and `[F] = PhiKL : [𝓑_m] →+* K0 (EndGr _)` is a ring homomorphism, i.e.
   `[F] : H^op → [End^gr]` in the paper's conventions;
3. `α([F](ch⁻¹ h)) = ρ(h)` for all `h ∈ H`: the composite `H^op → [End^gr] → End_{U̇}(V^{⊗ m})`
   is the right action `ρ` of the Hecke algebra;
4. if `n ≥ 1` and `1 ≤ m ≤ n + 1`, all three maps are isomorphisms: `[F]` is bijective, `α` is
   injective with image `End_{U̇_𝒜}(V^{⊗ m})`, and `ρ : H^op → End_{U̇_𝒜}(V^{⊗ m})` is
   bijective.

External hypotheses used (exactly): **(Abe)** `AbeFull k m` and **(Krull–Schmidt, weak form)**
`KSWeak k m` (implied by `KSHyp k m`).  No `ExternalKL` hypothesis: Theorem 7.2 is
unconditional for the Khovanov–Lauda datum (`Vmn.externalKL`).  `k` is a commutative domain.
(= Theorem 7.7 `decategorification` of the final numbering; the name follows an earlier, off-by-one
numbering of the paper; bundled final form: `Vmn.theorem_7_7`, alias `CatSW.Main.theorem_7_7`.) -/
theorem theorem_7_6 (hA : AbeFull k m) (hKS : KSWeak k m) :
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
          (HA m)ᵐᵒᵖ → SW.udotCentralizer LA SW.vT n m)) := by
  obtain ⟨d⟩ := hA
  have hΨ := Psi_isPsi (τKL k n m) d hKS
  refine ⟨d.ch, Psi d hKS, d.ch_Bs, hΨ, fun Ψ' h => Psi_unique _ d hKS Ψ' h,
    alpha_mem_udotCentralizer hΨ, alpha_mul _ _, alpha_PhiRingHom hΨ, fun hn hm hmn => ?_⟩
  have hF := PhiRingHom_bijective (τKL k n m) (externalKL k n m) hm hmn hn
  exact ⟨hF, alpha_injective hΨ hF.2 hmn, range_alpha hΨ hmn, SW.rhoU_bijective SW.vT hmn⟩

/-- The `Thm76Statement` form of Theorem 7.7 for the Khovanov–Lauda datum (whose `ExternalKL`
premise is discharged by `Vmn.externalKL`). -/
theorem theorem_7_6' (hA : AbeFull k m) (hKS : KSWeak k m) :
    ∃ (ch : KB k m ≃ₐ[LA] HA m) (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m),
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      Thm74Statement (τKL k n m) ch ∧ PsiProp (τKL k n m) ch Ψ ∧
      Thm76Statement (τKL k n m) ch Ψ := by
  obtain ⟨d⟩ := hA
  exact ⟨d.ch, Psi d hKS, d.ch_Bs, thm74_of _ d hKS, (Psi_isPsi _ d hKS).psiProp,
    thm76_of (Psi_isPsi _ d hKS)⟩

end Vmn

end CatSW

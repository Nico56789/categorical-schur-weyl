/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.Thm77
public import CategoricalSchurWeyl.Decat.Thm7Final

/-!
# Section 7 (final numbering): Lemma 7.4, Theorem 7.5, Proposition 7.6, Theorem 7.7,
# Corollary 7.8, with bundled structures

Final restatements, with the paper's (final) numbering and LaTeX labels.  Older declaration and
file names (`lemma_7_3`, `theorem_7_4`, `theorem_7_6`, `Decat/Thm73.lean`, …) use an earlier,
off-by-one numbering 7.3–7.7 for 7.4–7.8; their docstrings use the final numbering.

* `lemma_7_4` (`thm:Abe`): `ch_J : [^J𝓑^∅] ≃ \underline H_J H` as an `𝒜`-linear isomorphism
  which is right `H`-linear and sends `[R]` to `\underline H_J`.
* `theorem_7_5` (`thm:decatV`): `Ψ : [𝒱_{m,n}] ≃ V_𝒜^{⊗ m}`, right `H`-linear, unique,
  `Ψ[R_μ] = u_{t_μ}`, identifying `[𝒱_μ]` with the weight space `V_μ` by an `𝒜`-linear
  isomorphism, and intertwining `[E_i]`, `[F_i]` with `e_i`, `f_i`.
* `proposition_7_6` (`prop:SW`): for every commutative `𝒜`-algebra `𝒜'`,
  `ρ_{𝒜'} : H_{𝒜'}^{op} ≃ₐ[𝒜'] End_{U̇_{𝒜'}}(V_{𝒜'}^{⊗ m})` when `m ≤ n + 1`.
* `theorem_7_7` (`decategorification`): `[F]`, `α`, `ρ` as `𝒜`-algebra homomorphisms,
  `α ∘ [F] ∘ ch⁻¹ = ρ`, and all three are `𝒜`-algebra isomorphisms for `n ≥ 1`, `1 ≤ m ≤ n + 1`.
* `corollary_7_8_1`, `corollary_7_8_2` (`cor:SW`).
* `abe_ch_unique`: the identification `ch : [𝓑_m] ≅ H` is determined by
  `ch [B_s{1}] = \underline H_s` (so "under the identification `[𝓑_m] ≅ H`" is unambiguous).

The only external hypothesis is **(Abe)** `AbeFull k m` (for 7.4, 7.5, 7.7); `k` is a field.
-/

@[expose] public section

open CategoryTheory MonoidalCategory LaurentPolynomial

namespace CatSW

namespace Vmn

universe u

/-! ### Uniqueness of the identification `[𝓑_m] ≅ H` -/

/-- An `𝒜`-algebra isomorphism `ch : [𝓑_m] ≃ H` with `ch [B_s{1}] = \underline H_s` for all
`s` is unique (since the `\underline H_s` generate `H`). -/
theorem abe_ch_unique {k : Type u} [CommRing k] {m : ℕ} (ch ch' : KB k m ≃ₐ[LA] HA m)
    (h : ∀ j : Fin (m - 1),
      ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m))
    (h' : ∀ j : Fin (m - 1),
      ch' (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) :
    ch = ch' := by
  have e : (ch.symm : HA m →ₐ[LA] KB k m) = ch'.symm := by
    apply SW.Hecke.algHom_ext
    intro j
    have hg : (SW.Hecke.gen j : HA m) = SW.Hecke.Hbar j - algebraMap LA _ (SW.vT : LA) := by
      rw [SW.Hecke.Hbar, add_sub_cancel_right]
    have a1 : ch.symm (SW.Hecke.Hbar j) = K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1) := by
      rw [← h j, AlgEquiv.symm_apply_apply]
    have a2 : ch'.symm (SW.Hecke.Hbar j) =
        K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1) := by
      rw [← h' j, AlgEquiv.symm_apply_apply]
    simp only [AlgEquiv.coe_toAlgHom, hg, map_sub, AlgEquiv.commutes, a1, a2]
  have e' : ch.symm = ch'.symm := AlgEquiv.coe_toAlgHom_injective e
  rw [← ch.symm_symm, e', ch'.symm_symm]

variable (k : Type u) [Field k] (m : ℕ)

/-! ### Lemma 7.4 (`thm:Abe`) -/

/-- **Lemma 7.4** (`thm:Abe`, paper/main.tex §7.2).  Let `ch : [𝓑_m] ≃ₐ[𝒜] H` be Abe's
character isomorphism (`ch [B_s{1}] = \underline H_s`; unique, `abe_ch_unique`).  For every
`J ⊆ S` there is an `𝒜`-linear isomorphism `ch_J : [^J𝓑^∅] ≃ \underline H_J H` with
`ch_J [M] = v^{ℓ(w_J)} ch [R ⊗_{R^J} M]` (`R ⊗_{R^J} M` being a Soergel bimodule), which is
**an isomorphism of right `H`-modules** (`ch_J([M] · [B]) = ch_J[M] ch[B]`, the right action on
`[^J𝓑^∅]` being `[M]·[B] = [M ⊗_R B]` transported along `ch`), and sends `[R]` to
`\underline H_J`.  Only external hypothesis: (Abe) `AbeFull k m`. -/
theorem lemma_7_4 (hA : AbeFull k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ J : Set (Fin (m - 1)), ∃ chJ : KSing k m J ≃ₗ[LA] SW.rightIdeal SW.vT J,
        (∀ M : SBim k m J ∅, ∃ hM : IsSingSoergel k m ∅ ∅ (stepBimod k m ∅ J ≫ M.obj),
          (chJ (K0.mkGr M) : HA m) =
            (T (lenJ J) : LA) • ch (K0.mkGr (⟨_, hM⟩ : Bcat k m))) ∧
        (∀ (b : KB k m) (x : KSing k m J),
          (chJ (K0.rightActSing J b x) : HA m) = (chJ x : HA m) * ch b) ∧
        (chJ (classRsing J) : HA m) = SW.HJ SW.vT J := by
  obtain ⟨d⟩ := hA
  refine ⟨d.ch, d.ch_Bs, fun J => ⟨chJEquiv d J (ksWeak k m J), fun M =>
    ⟨isSingSoergel_ext J M, chJ_mkGr d.ch J M⟩, chJ_rightAct d.ch J, ?_⟩⟩
  exact chJ_classRsing d.ch J (d.ch_RJR J)

/-! ### Theorem 7.5 (`thm:decatV`) -/

/-- `Ψ` restricted to `[𝒱_μ]` is an `𝒜`-linear isomorphism onto the weight space `V_μ`. -/
lemma IsPsi.weightSpaceEquiv {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
    {τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i}
    {ch : KB k m ≃ₐ[LA] HA m} {Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m} (hΨ : IsPsi τ ch Ψ)
    (μ : WeakComp n m) :
    ∃ e : KSing k m (WeakComp.L μ) ≃ₗ[LA] SW.weightSpace (A := LA) (m := m) μ.1,
      ∀ x, (e x : SW.Tensor LA n m) = Ψ (K0.wtIncl μ x) := by
  let f : KSing k m (WeakComp.L μ) →ₗ[LA] SW.weightSpace (A := LA) (m := m) μ.1 :=
    LinearMap.codRestrict _ (Ψ.toLinearMap ∘ₗ K0.wtIncl μ)
      (fun x => (SW.mem_weightSpace_iff _).2 (hΨ.wt μ x))
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y hxy => ?_, fun y => ?_⟩, fun _ => rfl⟩
  · have h1 : Ψ (K0.wtIncl μ x) = Ψ (K0.wtIncl μ y) := congrArg Subtype.val hxy
    have h2 := congrArg (K0.wtProj μ) (Ψ.injective h1)
    rwa [K0.wtProj_wtIncl_self, K0.wtProj_wtIncl_self] at h2
  · obtain ⟨x, hx⟩ := hΨ.wt_surj μ y ((SW.mem_weightSpace_iff _).1 y.2)
    exact ⟨x, Subtype.ext hx⟩

/-- **Theorem 7.5** (`thm:decatV`, paper/main.tex §7.3).  With `ch` Abe's character isomorphism
(`ch [B_s{1}] = \underline H_s`), for all `n` and every family of crossings `τ` (in particular
the Khovanov–Lauda datum) there is a **unique** `𝒜`-linear isomorphism
`Ψ : [𝒱_{m,n}] ≃ V_𝒜^{⊗ m}` which is right `H`-linear (`Ψ([M]·[B]) = Ψ[M] · ch[B]`) with
`Ψ [R_μ] = u_{t_μ}` for every `μ` (uniqueness among all such `Ψ'`: `PsiProp`); it identifies
`[𝒱_μ]` with the weight space `V_μ` (an `𝒜`-linear isomorphism `[𝒱_μ] ≃ V_μ` induced by `Ψ`),
and `Ψ [E_i M] = e_i Ψ [M]`, `Ψ [F_i M] = f_i Ψ [M]` (all contained in `IsPsi`).
Only external hypothesis: (Abe) `AbeFull k m`.  No hypothesis on `m` (the paper assumes
`m ≥ 1`). -/
theorem theorem_7_5 (hA : AbeFull k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ (n : ℕ) (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i),
        ∃ Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m,
          IsPsi τ ch Ψ ∧
          (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp τ ch Ψ' → Ψ' = Ψ) ∧
          ∀ μ : WeakComp n m,
            ∃ e : KSing k m (WeakComp.L μ) ≃ₗ[LA] SW.weightSpace (A := LA) (m := m) μ.1,
              ∀ x, (e x : SW.Tensor LA n m) = Ψ (K0.wtIncl μ x) := by
  obtain ⟨d⟩ := hA
  refine ⟨d.ch, d.ch_Bs, fun n τ => ⟨Psi d (ksWeak k m), Psi_isPsi τ d (ksWeak k m),
    fun Ψ' h => Psi_unique τ d (ksWeak k m) Ψ' h, fun μ => ?_⟩⟩
  exact (Psi_isPsi τ d (ksWeak k m)).weightSpaceEquiv μ

/-! ### Theorem 7.7 (`decategorification`) -/

/-- **Theorem 7.7** (`decategorification`, paper/main.tex §7.4), for the Khovanov–Lauda
2-representation `𝒱_{m,n}` over a field `k`.

Let `ch : [𝓑_m] ≃ₐ[𝒜] H` be Abe's character isomorphism (`ch [B_s{1}] = \underline H_s`, which
determines it: `abe_ch_unique`) and `Ψ` the isomorphism of Theorem 7.5 (`IsPsi`, unique).  Then,
in the paper's conventions:

* `[F] = FH (τKL k n m) ch : Hᵐᵒᵖ →ₐ[𝒜] [End^gr_{𝒜_{n+1}}(𝒱_{m,n})]` (`EndGrK`, product
  `[G][H] = [G ∘ H]`, `𝒜`-structure `v^t [G] = [G{t}]`), `ch [B] ↦ [F(B)] = [- ⊗_R B]`
  (stated as a clause below);
* `α = alphaAlg hΨ : [End^gr] →ₐ[𝒜] End_{U̇_𝒜}(V_𝒜^{⊗ m})`, `α([G]) = Ψ ∘ [G(-)] ∘ Ψ⁻¹`
  (stated as a clause below);
* `ρ = SW.rhoU : Hᵐᵒᵖ →ₐ[𝒜] End_{U̇_𝒜}(V_𝒜^{⊗ m})`, `ρ(h)(x) = x · h`;

are homomorphisms of `𝒜`-algebras (additive, `𝒜`-linear, unital, multiplicative: Mathlib's
`AlgHom`), `α ∘ [F] = ρ`, and if `n ≥ 1` and `1 ≤ m ≤ n + 1` all three are isomorphisms of
`𝒜`-algebras (`AlgEquiv`s whose underlying homomorphisms are `[F]`, `α`, `ρ`).

`End_{U̇_𝒜}(V_𝒜^{⊗ m})` is `SW.udotCentralizer`: the endomorphisms commuting with all weight
projections `1_λ` and all divided powers `e_i^{(r)}`, `f_i^{(r)}` (paper §2 and §7.4).

**External hypothesis (exactly one): (Abe) `AbeFull k m`** — Abe's theorem `[𝓑_m] ≅ H` with
`ch [B_s{1}] = \underline H_s` and `ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J` (eq. (7.1)). -/
theorem theorem_7_7 (n : ℕ) (hA : AbeFull k m) :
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
          (eρ : (HA m)ᵐᵒᵖ →ₐ[LA] SW.udotCentralizer LA SW.vT n m) = SW.rhoU SW.vT) := by
  obtain ⟨d⟩ := hA
  have hΨ := Psi_isPsi (τKL k n m) d (ksWeak k m)
  refine ⟨d.ch, Psi d (ksWeak k m), hΨ, d.ch_Bs,
    fun Ψ' h => Psi_unique _ d (ksWeak k m) Ψ' h, fun B => ?_, fun a y => alphaAlg_apply hΨ a y,
    alphaAlg_comp_FH hΨ, fun hn hm hmn => ?_⟩
  · rw [FH_apply, MulOpposite.unop_op, AlgEquiv.symm_apply_apply, K0.PhiRingHom_mkGr]
  have hF := PhiRingHom_bijective (τKL k n m) (externalKL k n m) hm hmn hn
  exact ⟨AlgEquiv.ofBijective _ (FH_bijective (externalKL k n m) hm hmn hn d.ch),
    AlgEquiv.ofBijective _ (alphaAlg_bijective hΨ hF.2 hmn),
    AlgEquiv.ofBijective _ (SW.rhoU_bijective SW.vT hmn), rfl, rfl, rfl⟩

end Vmn

/-! ### Proposition 7.6 (`prop:SW`) and Corollary 7.8 (`cor:SW`) -/

namespace SW

/-- The image of `v` in a commutative `𝒜`-algebra `𝒜'`. -/
noncomputable def vOf (A' : Type*) [CommRing A'] [Algebra (LaurentPolynomial ℤ) A'] : A'ˣ :=
  Units.map (algebraMap (LaurentPolynomial ℤ) A').toMonoidHom vT

/-- **Proposition 7.6** (`prop:SW`, paper/main.tex §7.4).  For every commutative `𝒜`-algebra
`𝒜'` and `m ≤ n + 1`, the right action of the Hecke algebra is an isomorphism of
`𝒜'`-algebras `ρ_{𝒜'} : H_{𝒜'}^{op} ≃ End_{U̇_{𝒜'}}(V_{𝒜'}^{⊗ m})`.  Here `H_{𝒜'}` is the Hecke
algebra over `𝒜'` with parameter the image of `v`, `V_{𝒜'}^{⊗ m}` the free `𝒜'`-module on the
`u_t`, and `End_{U̇_{𝒜'}}` the endomorphisms commuting with the weight projections and all
divided powers `e_i^{(r)}`, `f_i^{(r)}` over `𝒜'` (these are the base changes of those over
`𝒜`: `SW.bc_eDiv`, `SW.bc_fDiv`, `SW.bc_proj`).  (Proved for any commutative ring `A` and unit
`v`: `SW.rhoUEquiv`.) -/
theorem proposition_7_6 (A' : Type*) [CommRing A'] [Algebra (LaurentPolynomial ℤ) A'] {n m : ℕ}
    (h : m ≤ n + 1) :
    ∃ e : (Hecke A' (vOf A') m)ᵐᵒᵖ ≃ₐ[A'] udotCentralizer A' (vOf A') n m,
      (e : (Hecke A' (vOf A') m)ᵐᵒᵖ →ₐ[A'] udotCentralizer A' (vOf A') n m) = rhoU (vOf A') :=
  ⟨rhoUEquiv (vOf A') h, rfl⟩

/-- **Corollary 7.8 (1)** (`cor:SW`): over `ℂ(v)` and for `m ≤ n + 1`, the right action gives an
isomorphism of `ℂ(v)`-algebras `H_{ℂ(v)}^{op} ≃ End_U(V_{ℂ(v)}^{⊗ m})`, `U = U_v(𝔰𝔩_{n+1})`
(commuting with all `E_i`, `F_i`, `K_i`: `uCentralizer`). -/
theorem corollary_7_8_1 {n m : ℕ} (h : m ≤ n + 1) :
    ∃ e : (Hecke (RatFunc ℂ) (ratFuncV ℂ) m)ᵐᵒᵖ ≃ₐ[RatFunc ℂ]
        uCentralizer (RatFunc ℂ) (ratFuncV ℂ) n m,
      ∀ x, (e x : Module.End (RatFunc ℂ) (Tensor (RatFunc ℂ) n m)) = rho (ratFuncV ℂ) x :=
  ⟨rhoUqEquivComplex h, fun _ => rfl⟩

/-- **Corollary 7.8 (2)** (`cor:SW`): over any field `𝕜` and for `m ≤ n + 1`, place permutations
give an isomorphism of `𝕜`-algebras `𝕜[S_m]^{op} ≃ End_{U_𝕜}(V_𝕜^{⊗ m})`, `U_𝕜` the
specialization of Kostant's `ℤ`-form of `U(𝔰𝔩_{n+1})` (commuting with all `e_i^{(r)}`,
`f_i^{(r)}`, `binom(h_i, r)`: `kostantCentralizer`). -/
theorem corollary_7_8_2 (𝕜 : Type*) [Field 𝕜] {n m : ℕ} (h : m ≤ n + 1) :
    ∃ e : (MonoidAlgebra 𝕜 (Equiv.Perm (Fin m)))ᵐᵒᵖ ≃ₐ[𝕜] kostantCentralizer 𝕜 n m,
      ∀ x, (e (MulOpposite.op x) : Module.End 𝕜 (Tensor 𝕜 n m)) =
        (placeAction 𝕜 n m x).unop :=
  ⟨groupAlgEquiv 𝕜 m h, groupAlgEquiv_apply 𝕜 m h⟩

end SW

end CatSW

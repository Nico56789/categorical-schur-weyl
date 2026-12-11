/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.Thm77Shift

/-!
# Theorem 7.7 (`decategorification`) with bundled algebra homomorphisms

Paper, §7.4 (paper/main.tex, `\begin{thm}\label{decategorification}`):

> Under the identification `[𝓑_m] ≅ H`, the composite
> `H^op --[F]--> [End^gr_{𝒜_{n+1}}(𝒱_{m,n})] --α--> End_{U̇_𝒜}(V_𝒜^{⊗ m})`
> is the right action `ρ` of the Hecke algebra on tensor space.
> If `n ≥ 1` and `m ≤ n + 1`, all three maps are isomorphisms.

Here all maps are packaged as homomorphisms of `𝒜`-algebras (`𝒜 = ℤ[v, v⁻¹] = LA`):

* **The paper's ring `[End^gr_{𝒜_{n+1}}(𝒱_{m,n})]`** is `EndGrK τ := (K0 (EndGr (D τ)))ᵐᵒᵖ`.
  `K0 (EndGr (D τ))` has the product `[G][H] = [G ⊗ H] = [H ∘ G]` (the monoidal structure of
  `End_𝒜(𝒱)` in this project is `G ⊗ H = G ⋙ H`, i.e. the paper's `End^rev`); its opposite has
  the paper's product `[G][H] = [G ∘ H]` (`EndGrK_op_mk_mul`).  The `𝒜`-algebra structure is
  "shifting the values", `v^t [G] = [G{t}]` (`Decat/Thm77Shift.lean`, `T_smul_mk`).
* **`[F]`**: `FAlg τ : [𝓑_m]ᵐᵒᵖ →ₐ[𝒜] EndGrK τ`, `[B] ↦ [F(B)] = [- ⊗_R B]` (`FAlg_mk`); the
  opposite of the ring homomorphism `K0.PhiRingHom` (`F_{B ⊗ B'} ≅ F_{B'} ∘ F_B`).  Under the
  identification `ch : [𝓑_m] ≅ H` it is `FH τ ch := FAlg τ ∘ ch⁻¹ : Hᵐᵒᵖ →ₐ[𝒜] EndGrK τ`.
* **`α`**: `alphaAlg hΨ : EndGrK τ →ₐ[𝒜] End_{U̇_𝒜}(V_𝒜^{⊗ m})` (the subalgebra
  `SW.udotCentralizer`), `α([G]) = Ψ ∘ [G(-)] ∘ Ψ⁻¹` (`alphaAlg_apply`).
* **`ρ`**: `SW.rhoU : Hᵐᵒᵖ →ₐ[𝒜] End_{U̇_𝒜}(V_𝒜^{⊗ m})`, `ρ(h)(x) = x · h`.
* `alphaAlg_comp_FH`: `α ∘ [F] ∘ ch⁻¹ = ρ` as algebra homomorphisms.
* `FH_bijective`, `alphaAlg_bijective`: in the range `1 ≤ n`, `1 ≤ m ≤ n + 1` (with the
  external hypothesis `ExternalKL` of Theorem 7.2 for a general `τ`; for `τKL` it is proved).
-/

@[expose] public section

open CategoryTheory MonoidalCategory LaurentPolynomial

namespace CatSW

namespace Vmn

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
  (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- **The paper's `𝒜`-algebra `[End^gr_{𝒜_{n+1}}(𝒱_{m,n})]`** (product = composition of
functors): the opposite of `K0 (EndGr (D τ))`. -/
abbrev EndGrK := (K0 (EndGr (D τ)))ᵐᵒᵖ

/-- In `EndGrK τ`, `[G] [H] = [G ∘ H]`: the underlying functor of `H ⊗ G` is `H.G ⋙ G.G`,
i.e. `M ↦ G(H(M))`. -/
lemma EndGrK_op_mk_mul (G H : EndGr (D τ)) :
    MulOpposite.op (K0.mk G) * MulOpposite.op (K0.mk H) = MulOpposite.op (K0.mk (H ⊗ G)) := by
  rw [← MulOpposite.op_mul, K0.mk_mul_mk]

/-- The `𝒜`-structure of `EndGrK τ`: `v^t [G] = [G{t}]` (values shifted by `t`). -/
lemma EndGrK_T_smul (t : ℤ) (G : EndGr (D τ)) :
    (T t : LA) • (MulOpposite.op (K0.mk G) : EndGrK τ) =
      MulOpposite.op (K0.mk (G ⊗ SVgr τ t)) := by
  rw [← MulOpposite.op_smul, T_smul_mk]

/-! ### `[F]` -/

/-- `[F] : [𝓑_m] →ₐ[𝒜] K0 (EndGr (D τ))` in the reversed convention (a ring homomorphism by
Proposition 6.4, `𝒜`-linear since `F(R{t}) ≅ SV_t`). -/
noncomputable def PhiAlgHom : KB k m →ₐ[LA] K0 (EndGr (D τ)) :=
  { K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ) with
    commutes' := fun _ => rfl }

lemma PhiAlgHom_apply (b : KB k m) :
    PhiAlgHom τ b = K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ) b := rfl

/-- **`[F] : [𝓑_m]ᵐᵒᵖ →ₐ[𝒜] [End^gr_{𝒜_{n+1}}(𝒱_{m,n})]`** (paper's conventions). -/
noncomputable def FAlg : (KB k m)ᵐᵒᵖ →ₐ[LA] EndGrK τ := AlgHom.op (PhiAlgHom τ)

/-- `[F]([B]) = [F(B)] = [- ⊗_R B]`. -/
lemma FAlg_mk (B : Bcat k m) :
    FAlg τ (MulOpposite.op (K0.mkGr B)) = MulOpposite.op (K0.mk ((Φgr τ).obj ⟨B⟩)) := by
  simp only [FAlg, AlgHom.op_apply_apply, MulOpposite.unop_op, PhiAlgHom_apply,
    K0.PhiRingHom_mkGr]

/-- **`[F]` under the identification `ch : [𝓑_m] ≅ H`**: `Hᵐᵒᵖ →ₐ[𝒜] [End^gr]`,
`h ↦ [F](ch⁻¹ h)`. -/
noncomputable def FH (ch : KB k m ≃ₐ[LA] HA m) : (HA m)ᵐᵒᵖ →ₐ[LA] EndGrK τ :=
  (FAlg τ).comp (AlgEquiv.op ch.symm).toAlgHom

lemma FH_apply (ch : KB k m ≃ₐ[LA] HA m) (h : (HA m)ᵐᵒᵖ) :
    FH τ ch h = MulOpposite.op
      (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ) (ch.symm h.unop)) :=
  rfl

/-! ### `α` -/

section Alpha

variable {τ} {ch : KB k m ≃ₐ[LA] HA m} {Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m}

lemma alpha_add (a b : K0 (EndGr (D τ))) : alpha τ Ψ (a + b) = alpha τ Ψ a + alpha τ Ψ b := by
  ext y
  simp [alpha]

lemma alpha_zero : alpha τ Ψ 0 = 0 := by
  ext y
  simp [alpha]

/-- `α(r · 1) = r · 1`: `α([F(R{t})]) = v^t` (via `α ∘ [F] ∘ ch⁻¹ = ρ`). -/
lemma alpha_algebraMap (hΨ : IsPsi τ ch Ψ) (r : LA) :
    alpha τ Ψ (algebraMap LA (K0 (EndGr (D τ))) r) = algebraMap LA _ r := by
  have h := alpha_PhiRingHom hΨ (algebraMap LA (HA m) r)
  rw [AlgEquiv.commutes] at h
  rw [algebraMap_K0EndGr, shiftRingHom, RingHom.comp_apply, h, ← MulOpposite.algebraMap_apply,
    AlgHom.commutes]

/-- **`α : [End^gr_{𝒜_{n+1}}(𝒱_{m,n})] →ₐ[𝒜] End_{U̇_𝒜}(V_𝒜^{⊗ m})`**,
`α([G]) = Ψ ∘ [G(-)] ∘ Ψ⁻¹`, for `Ψ` as in Theorem 7.5 (`IsPsi`). -/
noncomputable def alphaAlg (hΨ : IsPsi τ ch Ψ) :
    EndGrK τ →ₐ[LA] SW.udotCentralizer LA SW.vT n m where
  toFun a := ⟨alpha τ Ψ a.unop, alpha_mem_udotCentralizer hΨ a.unop⟩
  map_one' := Subtype.ext (alpha_one τ Ψ)
  map_mul' a b := Subtype.ext (by
    simp only [MulOpposite.unop_mul, alpha_mul, Subalgebra.coe_mul])
  map_zero' := Subtype.ext alpha_zero
  map_add' a b := Subtype.ext (by simp only [MulOpposite.unop_add, alpha_add,
    Subalgebra.coe_add])
  commutes' r := Subtype.ext (by
    simp only [MulOpposite.algebraMap_apply, MulOpposite.unop_op, Subalgebra.coe_algebraMap]
    exact alpha_algebraMap hΨ r)

/-- `α(a)(y) = Ψ([a] · Ψ⁻¹(y))`, `[G] · [M] = [G(M)]`. -/
lemma alphaAlg_apply (hΨ : IsPsi τ ch Ψ) (a : EndGrK τ) (y : SW.Tensor LA n m) :
    (alphaAlg hΨ a : Module.End LA (SW.Tensor LA n m)) y = Ψ (K0.act a.unop (Ψ.symm y)) := rfl

/-- **`α ∘ [F] ∘ ch⁻¹ = ρ`** as homomorphisms of `𝒜`-algebras `Hᵐᵒᵖ → End_{U̇_𝒜}(V^{⊗ m})`. -/
theorem alphaAlg_comp_FH (hΨ : IsPsi τ ch Ψ) :
    (alphaAlg hΨ).comp (FH τ ch) = SW.rhoU (n := n) SW.vT := by
  ext h : 1
  apply Subtype.ext
  change alpha τ Ψ (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)
    (ch.symm h.unop)) = _
  rw [alpha_PhiRingHom hΨ, SW.rhoU_apply, MulOpposite.op_unop]

/-- In the range of Theorem 7.2, `[F] : Hᵐᵒᵖ → [End^gr]` is bijective. -/
theorem FH_bijective (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) (ch : KB k m ≃ₐ[LA] HA m) : Function.Bijective (FH τ ch) := by
  have hF := PhiRingHom_bijective τ hext hm hmn hn
  have e : (FH τ ch : (HA m)ᵐᵒᵖ → EndGrK τ) =
      MulOpposite.op ∘ (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)) ∘
        ch.symm ∘ MulOpposite.unop := rfl
  rw [e]
  exact MulOpposite.opEquiv.bijective.comp
    (hF.comp (ch.symm.bijective.comp MulOpposite.opEquiv.symm.bijective))

/-- In the range `m ≤ n + 1`, if `[F]` is surjective, `α` is bijective onto
`End_{U̇_𝒜}(V^{⊗ m})`. -/
theorem alphaAlg_bijective (hΨ : IsPsi τ ch Ψ)
    (hF : Function.Surjective
      (K0.PhiRingHom (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)))
    (hmn : m ≤ n + 1) : Function.Bijective (alphaAlg hΨ) := by
  refine ⟨fun a b hab => ?_, fun φ => ?_⟩
  · have := congrArg Subtype.val hab
    exact MulOpposite.unop_injective (alpha_injective hΨ hF hmn this)
  · have hφ : (φ : Module.End LA (SW.Tensor LA n m)) ∈ Set.range (alpha τ Ψ) := by
      rw [range_alpha hΨ hmn]; exact φ.2
    obtain ⟨a, ha⟩ := hφ
    exact ⟨MulOpposite.op a, Subtype.ext ha⟩

end Alpha

end Vmn

end CatSW

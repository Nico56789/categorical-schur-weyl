/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.EndELocal
public import CategoricalSchurWeyl.Soergel.TheoremAES3
public import CategoricalSchurWeyl.Soergel.VmnGlobal2

/-!
# The second adjunction of `𝒱_{m,n}` is given by diagrams

The concrete unit `η2W τ i lam : 1 ⇒ E_i F_i` and counit `ε2W τ i lam : F_i E_i ⇒ 1` of the second
adjunction (`F_i ⊣ E_i` in the paper's notation; Soergel/VmnGlobal2.lean) are `𝓑`-linear
(`η2W_mem_linFamily`, `ε2W_mem_linFamily`).  Assuming only the inversion relations (R4), they are
diagrams with central elements in `Zsys τ` (`η2W_diag`, `ε2W_diag`): by the abstract results of
DoubleCentralizer/SecondAdjunction.lean, every `𝓑`-linear family `1 ⇒ E_i F_i` or
`F_i E_i ⇒ 1` is a diagram, given `hbase` (Soergel/TheoremAES2.lean) and the description of the
`𝓑`-linear endomorphisms of `E_i`, `F_i` (Soergel/EndELocal.lean).

Consequently the field `second_adj` of `ExternalKL` follows from the other fields:

* `externalKL_of_inversion hσ hρpos hρneg : ExternalKL τ (Zsys τ)`.
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- The unit of the second adjunction is a diagram (with central elements in `Zsys τ`), assuming
the inversion relations (R4) for `ρ_{i,λ}`. -/
theorem η2W_diag
    (hρpos : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = c → ∀ M, (D τ).wt lam M →
      (D τ).RhoPosInvertibleAt i c M)
    (hρneg : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M,
      (D τ).wt lam M → (D τ).RhoNegInvertibleAt i c M)
    (i : Fin n) (lam : Wt n) : Diag (D τ) pairing (Zsys τ) lam _ _ (η2W τ i lam) :=
  SecondAdjunction.diag_of_linFamily_one_EF (D_hE τ) (D_hF τ) i lam (hbase τ lam)
    (diag_of_linFamily_EE τ i lam) (fun c hc => hρpos i lam c hc) (fun c hc => hρneg i lam c hc)
    _ (η2W_mem_linFamily τ i lam)

/-- The counit of the second adjunction is a diagram (with central elements in `Zsys τ`),
assuming the inversion relations (R4) for `ρ_{i,λ}`. -/
theorem ε2W_diag
    (hρpos : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = c → ∀ M, (D τ).wt lam M →
      (D τ).RhoPosInvertibleAt i c M)
    (hρneg : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M,
      (D τ).wt lam M → (D τ).RhoNegInvertibleAt i c M)
    (i : Fin n) (lam : Wt n) : Diag (D τ) pairing (Zsys τ) lam _ _ (ε2W τ i lam) :=
  SecondAdjunction.diag_of_linFamily_FE_one (D_hE τ) (D_hF τ) i lam (hbase τ lam)
    (diag_of_linFamily_FF τ i lam) (fun c hc => hρpos i lam c hc) (fun c hc => hρneg i lam c hc)
    _ (ε2W_mem_linFamily τ i lam)

/-- **The external input reduces to the inversion relations (R4)**: the field `second_adj` of
`ExternalKL` is a consequence of the others, with `η' := η2W τ`, `ε' := ε2W τ`. -/
theorem externalKL_of_inversion
    (hσ : ∀ i j : Fin n, i ≠ j → IsIso ((D τ).σ i j))
    (hρpos : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = c → ∀ M, (D τ).wt lam M →
      (D τ).RhoPosInvertibleAt i c M)
    (hρneg : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M,
      (D τ).wt lam M → (D τ).RhoNegInvertibleAt i c M) :
    ExternalKL τ (Zsys τ) where
  hσ := hσ
  hρpos := hρpos
  hρneg := hρneg
  second_adj := ⟨η2W τ, ε2W τ, η2W_diag τ hρpos hρneg, ε2W_diag τ hρpos hρneg,
    (htri_adj2 τ (D_hE τ) (D_hF τ)).1, (htri_adj2 τ (D_hE τ) (D_hF τ)).2⟩

end Vmn

end CatSW

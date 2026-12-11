/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.AbeCat
public import CategoricalSchurWeyl.Soergel.FidelityAbe

/-!
# Abe's categorification theorem for the ordinary category of Soergel bimodules

`AbeCatOrdinary k m`: Abe's categorification theorem stated for the ordinary category
`SoergelCat k m` of Soergel bimodules (`Soergel/FidelityAbe.lean`), i.e. `AbeDataOrdinary`
without its third field (eq. (7.1)).  It is equivalent to `AbeCat k m` (`abeCatOrdinary_iff`),
through the isomorphism `[SoergelCat_m] ≃ₐ[𝒜] [𝓑_m]` (`KSoergelEquivKB`), exactly as
`abeFullOrdinary_iff` does for the full hypothesis.
-/

@[expose] public section

open CategoryTheory LaurentPolynomial

namespace CatSW

namespace Vmn

universe u

variable (k : Type u) [Field k] (m : ℕ)

/-- **EXTERNAL** — Abe's categorification theorem for the *ordinary* category of Soergel
bimodules ([AbeBim, Remark 2.3, Proposition 4.2 and Theorem 4.3]; paper/main.tex §7.2,
ll. 3432–3445): an isomorphism of `𝒜`-algebras `ch : [SoergelCat_m] ≃ H` with
`ch [B_s{1}] = \underline H_s = H_s + v` for every simple reflection `s`. -/
structure AbeCatDataOrdinary where
  /-- the character map `ch : [SoergelCat_m] ≃ H` -/
  ch : KSoergel k m ≃ₐ[LA] HA m
  ch_Bs : ∀ j : Fin (m - 1),
    ch (K0.mkGr (HomGrading.HasShift.shift (BsOrd k m j) 1)) = (SW.Hecke.Hbar j : HA m)

/-- **EXTERNAL** — Abe's categorification theorem for the ordinary category, as a
proposition. -/
def AbeCatOrdinary : Prop := Nonempty (AbeCatDataOrdinary k m)

variable {k m}

/-- **`AbeCatOrdinary k m ↔ AbeCat k m`** (`k` a field). -/
theorem abeCatOrdinary_iff : AbeCatOrdinary k m ↔ AbeCat k m := by
  constructor
  · rintro ⟨d⟩
    refine ⟨⟨(KSoergelEquivKB k m).symm.trans d.ch, fun j => ?_⟩⟩
    rw [AlgEquiv.trans_apply, ← d.ch_Bs j]
    congr 1
  · rintro ⟨d⟩
    refine ⟨⟨(KSoergelEquivKB k m).trans d.ch, fun j => ?_⟩⟩
    rw [AlgEquiv.trans_apply, KSoergelEquivKB_mkGr, ← d.ch_Bs j]
    rfl

end Vmn

end CatSW

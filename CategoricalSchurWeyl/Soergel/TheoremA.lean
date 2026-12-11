/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremAFF
public import CategoricalSchurWeyl.Soergel.TheoremAES3

/-!
# Theorem A (= Theorem 6.12) for `𝒱_{m,n}`

Let `k` be a commutative domain (in the paper: a field), `m, n : ℕ`.

* `Vmn.Bcat k m` is the category `𝓑 = ^∅𝓑^∅` of Soergel bimodules for `S_m`;
* `Vmn.Vcat k n m` is the category `𝒱_{m,n}`;
* for a family of crossings `τ`, `Vmn.D τ` is the 2-representation datum on `𝒱_{m,n}` given by the
  bimodules `E_i`, `F_i` and the Khovanov–Lauda dot, cup and cap, and
  `Vmn.Φ τ : 𝓑 ⥤ StrEquivEnd (D τ)` is the monoidal functor `B ↦ (- ⊗_R B, ζ^B)`; the monoidal
  structure on `StrEquivEnd` is the paper's `End_𝒜(𝒱_{m,n})^rev`.

## Status

* `theoremA_fullyFaithful`: **unconditional.** `F` is fully faithful, for all `m`, `n` and every
  choice of crossings.  Monoidality is `Vmn.prop_6_4`.
* `theoremA_isEquivalence`, `theoremA_isMonoidal`: for `1 ≤ m ≤ n + 1`, `1 ≤ n`, `F` is an
  equivalence of monoidal categories, **assuming the explicit hypothesis `Vmn.ExternalKL`**: the
  inversion relations (R4) of Definition 4.2 and the existence of the second adjunction
  `F_i ⊣ E_i` with unit and counit given by diagrams.  In the paper these are quoted from
  [KL3, Theorem 6.13], its erratum, and [Br] (Theorem 5.2).  No other assumption is used: in
  particular Proposition 5.1, Lemmas 6.7, 6.8, 6.10 and Theorem 6.9 are proved.
-/

@[expose] public section

namespace CatSW

namespace Vmn

open CategoryTheory Bicategory

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- **Theorem A, first part** (Theorem 6.12, Proposition 6.6): the functor
`F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is fully faithful. -/
theorem theoremA_fullyFaithful : (Φ τ).Faithful ∧ (Φ τ).Full :=
  ⟨Φ_faithful τ, Φ_full τ⟩

/-- **Theorem A, second part** (Theorem 6.12): if `m ≤ n + 1` and `n ≥ 1`, the functor
`F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is an equivalence of categories, assuming `ExternalKL`. -/
theorem theoremA_isEquivalence (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) : (Φ τ).IsEquivalence :=
  Φ_isEquivalence τ hext hm hmn hn (Φ_ffHyp τ)

/-- **Theorem A, second part** (Theorem 6.12): the equivalence is an equivalence of monoidal
categories. -/
theorem theoremA_isMonoidal (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) : (Φequivalence τ hext hm hmn hn (Φ_ffHyp τ)).IsMonoidal :=
  Φequivalence_isMonoidal τ hext hm hmn hn (Φ_ffHyp τ)

end Vmn

end CatSW

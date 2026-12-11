/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremA
public import CategoricalSchurWeyl.Soergel.KLDatum

/-!
# Theorem A for the Khovanov–Lauda 2-representation on `𝒱_{m,n}`

Specialization of `Soergel/TheoremA.lean` to the crossings `τKL` of §5.2 of the paper, i.e. to
the 2-representation datum `DKL` and the functor `ΦKL : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev`.

* `theoremA_KL_fullyFaithful` is unconditional.
* `theoremA_KL_isEquivalence`, `theoremA_KL_isMonoidal` assume `ExternalKL` (inversion relations
  (R4) and second adjunction by diagrams; paper: Theorem 5.2, quoting [KL3], [Br]).
* `KL_isTwoRep` (in `KLDatum.lean`): `DKL` is a 2-representation in the sense of Definition 4.2,
  assuming `KLExternal` (braid relations (R3)(3) and (R4)); the relations (R3)(1), (R3)(2) are
  proved from the explicit formulas.
-/

@[expose] public section

namespace CatSW

namespace Vmn

open CategoryTheory Bicategory

universe u

variable (k : Type u) [CommRing k] [IsDomain k] (n m : ℕ)

/-- **Theorem A, first part**, for the Khovanov–Lauda 2-representation: `F` is fully faithful. -/
theorem theoremA_KL_fullyFaithful : (ΦKL k n m).Faithful ∧ (ΦKL k n m).Full :=
  theoremA_fullyFaithful (τKL k n m)

variable {k n m}

/-- **Theorem A, second part**, for the Khovanov–Lauda 2-representation: if `m ≤ n + 1` and
`n ≥ 1`, `F` is an equivalence of categories (assuming `ExternalKL`). -/
theorem theoremA_KL_isEquivalence (hext : ExternalKL (τKL k n m) (Zsys (τKL k n m)))
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) : (ΦKL k n m).IsEquivalence :=
  theoremA_isEquivalence (τKL k n m) hext hm hmn hn

/-- **Theorem A, second part**: the equivalence is monoidal (assuming `ExternalKL`). -/
theorem theoremA_KL_isMonoidal (hext : ExternalKL (τKL k n m) (Zsys (τKL k n m)))
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (Φequivalence (τKL k n m) hext hm hmn hn (Φ_ffHyp (τKL k n m))).IsMonoidal :=
  theoremA_isMonoidal (τKL k n m) hext hm hmn hn

end Vmn

end CatSW

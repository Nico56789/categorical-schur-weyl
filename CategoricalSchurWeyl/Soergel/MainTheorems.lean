/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremAKL
public import CategoricalSchurWeyl.Soergel.Braid
public import CategoricalSchurWeyl.Soergel.Inversion
public import CategoricalSchurWeyl.Soergel.SecondAdjDiag
public import CategoricalSchurWeyl.Soergel.TheoremGradedMain

/-!
# The main theorems, with no external hypothesis

This file assembles the final, unconditional statements of the main results of the paper for the
Khovanov–Lauda 2-representation `𝕍_{m,n}` on `𝒱_{m,n}` (over a commutative domain `k`):

* `theorem_5_2` — **Theorem 5.2**: the Khovanov–Lauda datum `DKL` (functors `E_i`, `F_i`,
  adjunctions, dots and crossings of §5.2) is a 2-representation of `𝒜_{n+1}` in the sense of
  Definition 4.2.  All relations are proved in the polynomial model: quiver Hecke relations
  (`KLDatum.lean`, `Braid*.lean`) and inversion relations (`Inversion*.lean`).
* `externalKL` — the former external hypothesis `ExternalKL` (inversion relations and second
  adjunction given by diagrams) is now a theorem.
* `theoremA` — **Theorem A = Theorem 6.12**: `F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is fully faithful
  (all `m`, `n`) and a monoidal equivalence for `1 ≤ m ≤ n + 1`, `1 ≤ n`.
* `theorem_7_2` — **Theorem 7.2**: the graded version.

`#print axioms` for all of these: `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

namespace CatSW

namespace Vmn

open CategoryTheory Bicategory

universe u

variable (k : Type u) [CommRing k] [IsDomain k] (n m : ℕ)

/-- The quiver Hecke braid relations and the inversion relations for the Khovanov–Lauda datum
(formerly an external hypothesis). -/
theorem klExternal : KLExternal k n m :=
  klExternal_of_R4 (KL_sigma_iso (k := k) (n := n) (m := m)) KL_rho_pos KL_rho_neg

/-- **Theorem 5.2.**  The Khovanov–Lauda datum on `𝒱_{m,n}` is a 2-representation of
`𝒜_{n+1}` (Definition 4.2). -/
theorem theorem_5_2 : (DKL k n m).IsTwoRep α pairing :=
  KL_isTwoRep (klExternal k n m)

/-- The inversion relations and the second adjunction by diagrams, for the Khovanov–Lauda
datum (formerly the external hypothesis of Theorem A). -/
theorem externalKL : ExternalKL (τKL k n m) (Zsys (τKL k n m)) :=
  externalKL_of_inversion (τKL k n m) KL_sigma_iso KL_rho_pos KL_rho_neg

/-- **Theorem A (Theorem 6.12), first part**: for all `m`, `n` the functor
`F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is fully faithful (and monoidal, by the instance on `ΦKL`). -/
theorem theoremA_fullyFaithful' : (ΦKL k n m).Faithful ∧ (ΦKL k n m).Full :=
  theoremA_KL_fullyFaithful k n m

variable {k n m}

/-- **Theorem A (Theorem 6.12), second part**: if `n ≥ 1` and `1 ≤ m ≤ n + 1`, then `F` is an
equivalence of categories. -/
theorem theoremA (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) : (ΦKL k n m).IsEquivalence :=
  theoremA_KL_isEquivalence (externalKL k n m) hm hmn hn

/-- **Theorem A**: the monoidal equivalence `𝓑 ≌ End_𝒜(𝒱_{m,n})^rev`. -/
noncomputable abbrev theoremAEquivalence (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    Bcat k m ≌ StrEquivEnd (DKL k n m) :=
  Φequivalence (τKL k n m) (externalKL k n m) hm hmn hn (Φ_ffHyp (τKL k n m))

/-- **Theorem A**: the equivalence is monoidal. -/
theorem theoremA_monoidal (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theoremAEquivalence (k := k) hm hmn hn).IsMonoidal :=
  theoremA_KL_isMonoidal (externalKL k n m) hm hmn hn

variable (k n m) in
/-- **Theorem 7.2, first part**: `F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is fully faithful. -/
theorem theorem_7_2_fullyFaithful :
    (Φgr (τKL k n m)).Faithful ∧ (Φgr (τKL k n m)).Full :=
  theoremA_KL_graded_fullyFaithful k n m

/-- **Theorem 7.2, second part**: if `n ≥ 1` and `1 ≤ m ≤ n + 1`, the graded functor is an
equivalence. -/
theorem theorem_7_2 (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (Φgr (τKL k n m)).IsEquivalence :=
  theoremA_KL_graded_isEquivalence (externalKL k n m) hm hmn hn

/-- **Theorem 7.2**: the graded monoidal equivalence `𝓑^gr ≌ End^gr_𝒜(𝒱_{m,n})^rev`. -/
noncomputable abbrev theorem_7_2_equivalence (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    Deg0 (Bcat k m) ≌ EndGr (DKL k n m) :=
  ΦgrEquivalence (τKL k n m) (externalKL k n m) hm hmn hn

/-- **Theorem 7.2**: the graded equivalence is monoidal. -/
theorem theorem_7_2_monoidal (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theorem_7_2_equivalence (k := k) hm hmn hn).IsMonoidal :=
  theoremA_graded_isMonoidal (τKL k n m) (externalKL k n m) hm hmn hn

end Vmn

end CatSW

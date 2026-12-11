/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.ClassicalTheorems
public import CategoricalSchurWeyl.Soergel.ClassicalRJR

/-!
# `^∅𝓑^∅` is the ordinary category of Soergel bimodules; Theorems A and 7.2 for it

Unconditional versions (`k` a field) of the results of `Soergel/ClassicalIdent.lean` and
`Soergel/ClassicalTheorems.lean`, obtained by instantiating `ClassicalRJR k m` with
`RJR_isGradedSummand_classical` (`Soergel/ClassicalRJR.lean`).

Paper, Section 3.2 (`\label{sec:singSoergel}`, main.tex l. 749): "By [W] (and the proof of
Lemma 7.4 over any field), `^∅𝓑^∅` is the usual category of Soergel bimodules."
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe u

variable {k : Type u} [Field k] {n m : ℕ}

/-- `R ⊗_{R^J} R` is a graded summand of a shifted classical Bott–Samelson bimodule. -/
theorem classicalRJR : ClassicalRJR k m := fun J =>
  RJR_isGradedSummand_classical (k := k) (m := m) J

/-- **`^∅𝓑^∅` is the usual category of Soergel bimodules** (`k` any field): a graded
`(R, R)`-bimodule is a Soergel bimodule (graded summand of a finite direct sum of shifts of
Bott–Samelson bimodules `R ⊗_{R^{s_1}} ⋯ ⊗_{R^{s_r}} R`) iff it is an object of `^∅𝓑^∅`. -/
theorem isSoergel_iff_isSingSoergel (M : RR k m ⟶ RR k m) :
    IsSoergel k m M ↔ IsSingSoergel k m ∅ ∅ M :=
  isSoergel_iff_isSingSoergel_of classicalRJR M

/-- The two full subcategories of graded `(R, R)`-bimodules coincide. -/
theorem isSoergel_eq_Pℬ : IsSoergel k m = Pℬ k m := isSoergel_eq_Pℬ_of classicalRJR

variable (k m) in
/-- **`SoergelCat k m ≌ 𝓑 = Bcat k m`**, an isomorphism of categories which is the identity on
underlying bimodules and morphisms (`soergelEquivBcat_functor`, both composites are equal to the
identity functors); it is monoidal (`soergelEquivBcat_isMonoidal`). -/
noncomputable abbrev soergelEquivBcat : SoergelCat k m ≌ Vmn.Bcat k m :=
  soergelEquivBcatOf classicalRJR

lemma soergelEquivBcat_functor : (soergelEquivBcat k m).functor = soergelToBcat k m := rfl

instance soergelEquivBcat_isMonoidal : (soergelEquivBcat k m).IsMonoidal :=
  soergelEquivBcatOf_isMonoidal classicalRJR

variable (k m) in
/-- The same on degree-`0` parts: `SoergelCat^gr ≌ 𝓑^gr` (monoidal). -/
noncomputable abbrev deg0SoergelEquivBcat : Deg0 (SoergelCat k m) ≌ Deg0 (Vmn.Bcat k m) :=
  deg0SoergelEquivBcatOf classicalRJR

instance deg0SoergelEquivBcat_isMonoidal : (deg0SoergelEquivBcat k m).IsMonoidal :=
  deg0SoergelEquivBcatOf_isMonoidal classicalRJR

namespace Vmn

/-- **Theorem A (Theorem 6.12, `mainThm`) for the ordinary category of Soergel bimodules**
(`k` a field): the functor `ΦOrd k n m : SoergelCat k m ⥤ End_𝒜(𝒱_{m,n})^rev`,
`B ↦ (- ⊗_R B, ζ^B)`, is fully faithful for all `m`, `n` (`theoremA_ordinary_fullyFaithful`),
monoidal (`ΦOrd_monoidal`), and an equivalence for `n ≥ 1`, `1 ≤ m ≤ n + 1`. -/
theorem theoremA_ordinary (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦOrd k n m).IsEquivalence :=
  theoremA_ordinary_of (hRJR := classicalRJR) hm hmn hn

/-- **Theorem A, ordinary Soergel bimodules**: the monoidal equivalence
`SoergelCat k m ≌ End_𝒜(𝒱_{m,n})^rev`, with functor `ΦOrd k n m`. -/
noncomputable abbrev theoremAOrdinaryEquivalence (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    SoergelCat k m ≌ StrEquivEnd (DKL k n m) :=
  theoremAOrdinaryEquivalenceOf classicalRJR hm hmn hn

lemma theoremAOrdinaryEquivalence_functor (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theoremAOrdinaryEquivalence (k := k) hm hmn hn).functor = ΦOrd k n m := rfl

theorem theoremA_ordinary_monoidal (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theoremAOrdinaryEquivalence (k := k) hm hmn hn).IsMonoidal :=
  theoremA_ordinary_monoidal_of hm hmn hn

/-- **Theorem 7.2 (`thm:graded`) for the ordinary category of Soergel bimodules**: the graded
functor `ΦgrOrd k n m : SoergelCat^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is fully faithful for all `m`, `n`
(`theorem_7_2_ordinary_fullyFaithful`), monoidal, and an equivalence for `n ≥ 1`,
`1 ≤ m ≤ n + 1`. -/
theorem theorem_7_2_ordinary (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦgrOrd k n m).IsEquivalence :=
  theorem_7_2_ordinary_of (hRJR := classicalRJR) hm hmn hn

/-- **Theorem 7.2, ordinary Soergel bimodules**: the monoidal equivalence
`SoergelCat^gr ≌ End^gr_𝒜(𝒱_{m,n})^rev`, with functor `ΦgrOrd k n m`. -/
noncomputable abbrev theorem_7_2_ordinaryEquivalence (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) : Deg0 (SoergelCat k m) ≌ EndGr (DKL k n m) :=
  theorem_7_2_ordinaryEquivalenceOf classicalRJR hm hmn hn

theorem theorem_7_2_ordinary_monoidal (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theorem_7_2_ordinaryEquivalence (k := k) hm hmn hn).IsMonoidal :=
  theorem_7_2_ordinary_monoidal_of hm hmn hn

end Vmn

end CatSW

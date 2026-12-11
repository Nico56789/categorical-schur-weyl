/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremGradedGen
public import CategoricalSchurWeyl.Soergel.TheoremAKL

/-!
# Theorem 7.2 (`thm:graded`): the graded version of Theorem A for `𝒱_{m,n}`

> **Theorem 7.2.** For all `m ≥ 1` and `n ≥ 0`, tensoring on the right gives a fully faithful
> monoidal functor `F : 𝓑_m^gr ⟶ End^gr_{𝒜_{n+1}}(𝒱_{m,n})^rev` commuting with shifts.
> If `n ≥ 1` and `m ≤ n+1`, it is an equivalence.

Here (DoubleCentralizer/Graded.lean):

* `Deg0 (Bcat k m)` is `𝓑^gr`: the singular Soergel bimodules with degree-`0` bimodule maps;
* `EndGr (D τ)` is `End^gr_𝒜(𝒱_{m,n})^rev`: strongly equivariant endofunctors `(G, ζ)` such that
  `G` preserves the degrees of homogeneous morphisms (of all degrees) and the `ζ_i` have
  degree-`0` components, with strongly equivariant natural transformations with degree-`0`
  components (`^rev`: the monoidal structure is `G ⊗ H = G ⋙ H`, as for `StrEquivEnd`);
* `Vmn.Φgr τ : Deg0 (Bcat k m) ⥤ EndGr (D τ)` is induced by `F = Φ τ`, `B ↦ (- ⊗_R B, ζ^B)`.

## Main results

* `theoremA_graded_fullyFaithful` (all `m`, `n`, any crossings `τ`, unconditional);
* `Φgr_monoidal`: `Φgr τ` is a monoidal functor;
* `theoremA_graded_isEquivalence`, `theoremA_graded_isMonoidal` (for `1 ≤ m ≤ n + 1`, `1 ≤ n`,
  under the same hypothesis `ExternalKL` as the ungraded `theoremA_isEquivalence`);
* the specializations `theoremA_KL_graded_*` to the Khovanov–Lauda crossings.

No hypothesis on the crossings `τ` is needed: the definition of a graded strongly equivariant
functor involves only `E_i`, `F_i` and the first adjunction (through `ζ_i` and `ζ'_i`).
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- The functor `F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev`, `B ↦ (- ⊗_R B, ζ^B)`, of Theorem 7.2. -/
noncomputable abbrev Φgr : Deg0 (Bcat k m) ⥤ EndGr (D τ) :=
  CatSW.Φgr (Φ τ) (Φ_gradedFunctorHyp τ)

/-- **Theorem 7.2**, monoidality: `F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is a monoidal functor
(its structure maps are the associators `(M ⊗ B) ⊗ B' ≅ M ⊗ (B ⊗ B')` and the unitors
`M ≅ M ⊗ R`, of degree `0`). -/
noncomputable instance Φgr_monoidal : (Φgr τ).Monoidal :=
  CatSW.Φgr.monoidal (Φ τ) (Φ_gradedFunctorHyp τ) (Φ_gradedMonoidalHyp τ)

/-- `Φgr τ` followed by the forgetful functor `End^gr ⥤ End` is `Φ τ` restricted to `𝓑^gr`. -/
lemma Φgr_comp_forget :
    Φgr τ ⋙ EndGr.forget (D τ) = wideSubcategoryInclusion (HomGrading.deg0 (Bcat k m)) ⋙ Φ τ :=
  rfl

/-- **Theorem 7.2**, first part: `F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is fully faithful, for all
`m`, `n` and every family of crossings `τ`. -/
theorem theoremA_graded_fullyFaithful : (Φgr τ).Faithful ∧ (Φgr τ).Full := by
  have := Φ_faithful τ
  have := Φ_full τ
  exact ⟨Φgr_faithful (Φ τ) (Φ_gradedFunctorHyp τ),
    Φgr_full (Φ τ) (Φ_gradedFunctorHyp τ) (fun f hf => Φ_hDeg τ f hf)⟩

/-- **Theorem 7.2**, second part: if `m ≤ n + 1` and `n ≥ 1`, the functor
`F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is an equivalence of categories, assuming `ExternalKL`
(the same hypothesis as in the ungraded `theoremA_isEquivalence`). -/
theorem theoremA_graded_isEquivalence (hext : ExternalKL τ (Zsys τ)) (_hm : 1 ≤ m)
    (hmn : m ≤ n + 1) (hn : 1 ≤ n) : (Φgr τ).IsEquivalence :=
  CatSW.Φgr_isEquivalence (Φ τ) (Φ_gradedFunctorHyp τ) (D_isGradedDatum τ) (Φ_ffHyp τ)
    (fun f hf => Φ_hDeg τ f hf) (relHyp τ hext hmn hn).toESHyp (h_img_graded τ hmn)
    (h_gen_graded τ hmn)

/-- **Theorem 7.2**: the equivalence `𝓑^gr ≌ End^gr_𝒜(𝒱_{m,n})^rev`. -/
noncomputable def ΦgrEquivalence (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) : Deg0 (Bcat k m) ≌ EndGr (D τ) :=
  haveI := theoremA_graded_isEquivalence τ hext hm hmn hn
  (Φgr τ).asEquivalence

@[simp] lemma ΦgrEquivalence_functor (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m)
    (hmn : m ≤ n + 1) (hn : 1 ≤ n) : (ΦgrEquivalence τ hext hm hmn hn).functor = Φgr τ := rfl

/-- The functor of `ΦgrEquivalence` is monoidal. -/
noncomputable instance ΦgrEquivalence_functorMonoidal (hext : ExternalKL τ (Zsys τ))
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦgrEquivalence τ hext hm hmn hn).functor.Monoidal :=
  inferInstanceAs (Φgr τ).Monoidal

/-- The inverse of `ΦgrEquivalence` is monoidal. -/
noncomputable instance ΦgrEquivalence_inverseMonoidal (hext : ExternalKL τ (Zsys τ))
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦgrEquivalence τ hext hm hmn hn).inverse.Monoidal :=
  (ΦgrEquivalence τ hext hm hmn hn).inverseMonoidal

/-- **Theorem 7.2, monoidal form**: `𝓑^gr ≃ End^gr_𝒜(𝒱_{m,n})^rev` as monoidal categories
(Mathlib's `Equivalence.IsMonoidal`), for `1 ≤ m ≤ n + 1`, `1 ≤ n`, assuming `ExternalKL`. -/
theorem theoremA_graded_isMonoidal (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m)
    (hmn : m ≤ n + 1) (hn : 1 ≤ n) : (ΦgrEquivalence τ hext hm hmn hn).IsMonoidal :=
  inferInstance

/-! ### The Khovanov–Lauda crossings -/

variable (k n m) in
/-- **Theorem 7.2**, first part, for the Khovanov–Lauda 2-representation (unconditional). -/
theorem theoremA_KL_graded_fullyFaithful :
    (Φgr (τKL k n m)).Faithful ∧ (Φgr (τKL k n m)).Full :=
  theoremA_graded_fullyFaithful (τKL k n m)

/-- **Theorem 7.2**, second part, for the Khovanov–Lauda 2-representation (assuming
`ExternalKL`). -/
theorem theoremA_KL_graded_isEquivalence (hext : ExternalKL (τKL k n m) (Zsys (τKL k n m)))
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) : (Φgr (τKL k n m)).IsEquivalence :=
  theoremA_graded_isEquivalence (τKL k n m) hext hm hmn hn

end Vmn

end CatSW

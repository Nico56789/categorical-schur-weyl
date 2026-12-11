/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremAES2
public import CategoricalSchurWeyl.DoubleCentralizer.MainRelations

/-!
# Theorem A, essential surjectivity (3): Proposition 6.11 and Theorem 6.12 for `𝒱_{m,n}`

We instantiate the abstract Theorem 6.12 (`isEquivalence_of_relHyp`,
DoubleCentralizer/MainRelations.lean) for the functor `Φ τ : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev`,
`B ↦ (- ⊗_R B, ζ^B)` (Soergel/VmnFunctor.lean), for an **arbitrary** family of crossings `τ`.

## The external input

The paper (Theorem 5.2) quotes from Khovanov–Lauda [KL3, Thm. 6.13], [KLerratum] and
Brundan [Br] that `𝒱_{m,n}` is a 2-representation of `𝒜_{n+1}`.  Of the relations of
Definition 4.2, the following are **not** proved in this formalization and are taken as the
hypothesis `ExternalKL τ (Zsys τ)`:

* (R4) the inversion relations: `σ_ij` (`i ≠ j`) and the maps `ρ^±_{i,λ}` are invertible
  (`hσ`, `hρpos`, `hρneg`);
* the second adjunction `F_i ⊣ E_i` (in the paper's notation; `E_i` is biadjoint to `F_i`), with
  unit and counit given by diagrams with central elements (`second_adj`).

Everything else (weights, finiteness of the support, the generator `R_{μ₀}`, Lemma 6.8,
`𝒱_{μ₀} = 𝓑`, the central elements and Lemma 6.10) is proved, in
Soergel/TheoremAES1.lean, Soergel/TheoremAES2.lean, Soergel/VmnFunctor.lean.

## Main results

* `Φ_essSurj` (**Proposition 6.11**, `ess-surj`): `Φ τ` is essentially surjective;
* `Φ_isEquivalence` (**Theorem 6.12**, `mainThm`), given moreover the hypotheses `FFHyp` of
  Proposition 6.6 (full faithfulness, proved elsewhere): `Φ τ` is an equivalence of categories;
* `Φequivalence`, `Φequivalence_isMonoidal`: the equivalence `𝓑 ≌ End_𝒜(𝒱_{m,n})^rev` is an
  equivalence of monoidal categories.

Hypotheses of the paper for this part: `m ≤ n + 1` (so that `μ₀` exists) and `n ≥ 1` (used in
Lemma 6.10 for the first block, through `F_1`); we also carry `1 ≤ m` as in the paper.
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}
variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- **The external input** (paper, Theorem 5.2, quoting [KL3, Thm. 6.13], [KLerratum], [Br]):
the inversion relations (R4) hold in `𝒱_{m,n}`, and the second adjunction (`F_i ⊣ E_i` in the
paper's notation) has unit `η'` and counit `ε'` given by diagrams (with central elements in `Z`).
The fields have exactly the shapes of the corresponding hypotheses of `local_fullness` /
`RelHyp`. -/
structure ExternalKL (Z : CentralSystem (D τ)) : Prop where
  hσ : ∀ i j : Fin n, i ≠ j → IsIso ((D τ).σ i j)
  hρpos : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = c → ∀ M, (D τ).wt lam M →
    (D τ).RhoPosInvertibleAt i c M
  hρneg : ∀ (i : Fin n) (lam : Wt n) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M, (D τ).wt lam M →
    (D τ).RhoNegInvertibleAt i c M
  second_adj : ∃ (η' : ∀ (i : Fin n) (lam : Wt n), WtFamily (D τ) lam .one (.comp (.E i) (.F i)))
      (ε' : ∀ (i : Fin n) (lam : Wt n), WtFamily (D τ) lam (.comp (.F i) (.E i)) .one),
      (∀ i lam, Diag (D τ) pairing Z lam _ _ (η' i lam))
          ∧ (∀ i lam, Diag (D τ) pairing Z lam _ _ (ε' i lam)) ∧
      (∀ i lam M (h : (D τ).wt lam M),
        ((D τ).F i).map (η' i lam M h) ≫
          ε' i (lam - α i) (((D τ).F i).obj M) (D_hF τ i lam M h) = 𝟙 _) ∧
      (∀ i lam M (h : (D τ).wt lam M),
        η' i (lam + α i) (((D τ).E i).obj M) (D_hE τ i lam M h) ≫
          ((D τ).E i).map (ε' i lam M h) = 𝟙 _)

/-- All hypotheses of the abstract Theorem 6.12 except those of Proposition 6.6 (`RelHyp`),
for `𝒱_{m,n}`, the generator `R_{μ₀}` and the central system `Zsys τ`, from the external
input `ExternalKL`. -/
noncomputable def relHyp (hext : ExternalKL τ (Zsys τ)) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    RelHyp (Φ τ) (Zsys τ) (wt₀ hmn) (R₀ k hmn) α pairing where
  hE := D_hE τ
  hF := D_hF τ
  horth := D_horth τ
  ht := ht
  hht := ht_α'
  Supp := Supp n m
  N := (n * m : ℤ)
  hN := D_hN
  hzero := D_hzero τ
  hσ := hext.hσ
  hρpos := hext.hρpos
  hρneg := hext.hρneg
  η' := hext.second_adj.choose
  ε' := hext.second_adj.choose_spec.choose
  hη' := hext.second_adj.choose_spec.choose_spec.1
  hε' := hext.second_adj.choose_spec.choose_spec.2.1
  htri₁ := hext.second_adj.choose_spec.choose_spec.2.2.1
  htri₂ := hext.second_adj.choose_spec.choose_spec.2.2.2
  hZnat := Zsys_isNatural τ
  hZ := respectsCentral τ hn
  hbase := hbase τ
  hR₀ := wt_R₀ τ hmn
  h_img := h_img τ hmn
  h_gen := h_gen τ hmn
  h_fullR := h_fullR τ hmn

/-- **Proposition 6.11** (`ess-surj`) for `𝒱_{m,n}`: for an arbitrary family of crossings `τ`,
and assuming only the external input `ExternalKL` (relations (R4) and the second adjunction,
quoted in the paper from [KL3], [Br]), the functor `F = Φ τ : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is
essentially surjective.  ("Let `G` be a strongly equivariant functor.  By Lemma 6.8, `G` is
determined by `G(R_{μ₀})`, which lies in `𝒱_{μ₀} = 𝓑` …") -/
theorem Φ_essSurj (hext : ExternalKL τ (Zsys τ)) (_hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (Φ τ).EssSurj :=
  (relHyp τ hext hmn hn).toESHyp.essSurj

/-- **Theorem 6.12** (`mainThm`) for `𝒱_{m,n}`: for an arbitrary family of crossings `τ`,
assuming the external input `ExternalKL` and the hypotheses `FFHyp` of Proposition 6.6 (full
faithfulness, for some weight `om` and generator `Rω`), the functor
`F = Φ τ : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev`, `B ↦ (- ⊗_R B, ζ^B)`, is an equivalence of categories. -/
theorem Φ_isEquivalence (hext : ExternalKL τ (Zsys τ)) (_hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) {om : Wt n} {Rω : Vcat k n m} (hff : FFHyp (Φ τ) om Rω) :
    (Φ τ).IsEquivalence :=
  isEquivalence_of_relHyp hff (relHyp τ hext hmn hn)

/-- **Theorem 6.12**: the equivalence `𝓑 ≌ End_𝒜(𝒱_{m,n})^rev` with functor `Φ τ`. -/
noncomputable def Φequivalence (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) {om : Wt n} {Rω : Vcat k n m} (hff : FFHyp (Φ τ) om Rω) :
    Bcat k m ≌ StrEquivEnd (D τ) :=
  haveI := Φ_isEquivalence τ hext hm hmn hn hff
  (Φ τ).asEquivalence

@[simp] lemma Φequivalence_functor (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m)
    (hmn : m ≤ n + 1) (hn : 1 ≤ n) {om : Wt n} {Rω : Vcat k n m} (hff : FFHyp (Φ τ) om Rω) :
    (Φequivalence τ hext hm hmn hn hff).functor = Φ τ := rfl

/-- The functor of `Φequivalence` is monoidal (Proposition 6.4). -/
noncomputable instance Φequivalence_functorMonoidal (hext : ExternalKL τ (Zsys τ))
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) {om : Wt n} {Rω : Vcat k n m}
    (hff : FFHyp (Φ τ) om Rω) : (Φequivalence τ hext hm hmn hn hff).functor.Monoidal :=
  inferInstanceAs (Φ τ).Monoidal

/-- The inverse of `Φequivalence` is monoidal. -/
noncomputable instance Φequivalence_inverseMonoidal (hext : ExternalKL τ (Zsys τ))
    (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) {om : Wt n} {Rω : Vcat k n m}
    (hff : FFHyp (Φ τ) om Rω) : (Φequivalence τ hext hm hmn hn hff).inverse.Monoidal :=
  (Φequivalence τ hext hm hmn hn hff).inverseMonoidal

/-- **Theorem 6.12, monoidal form**: `𝓑 ≃ End_𝒜(𝒱_{m,n})^rev` as monoidal categories
(Mathlib's `Equivalence.IsMonoidal`), for an arbitrary family of crossings `τ`, assuming
`ExternalKL` and `FFHyp`. -/
theorem Φequivalence_isMonoidal (hext : ExternalKL τ (Zsys τ)) (hm : 1 ≤ m) (hmn : m ≤ n + 1)
    (hn : 1 ≤ n) {om : Wt n} {Rω : Vcat k n m} (hff : FFHyp (Φ τ) om Rω) :
    (Φequivalence τ hext hm hmn hn hff).IsMonoidal :=
  inferInstance

end Vmn

end CatSW

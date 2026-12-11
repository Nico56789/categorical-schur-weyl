# A categorical Schur–Weyl duality — Lean 4 formalization

**Referees and readers new to Lean: start with the [guide for referees](REFEREE_GUIDE.md).**
It states Theorem A, its graded version and the decategorification theorem in ordinary notation,
with links to the formal statements and to the definitions they use, and explains how to check
the verification.

This repository contains a formalization in Lean 4 and Mathlib of

> J. C. Arias, N. Libedinsky, *A categorical Schur–Weyl duality*.

The paper is by Juan Camilo Arias and Nicolás Libedinsky. The Lean formalization was carried out
with Claude (Anthropic).

The library builds with no `sorry`, no `axiom` and no `native_decide`, and `#print axioms` gives
only `propext`, `Classical.choice` and `Quot.sound` for every result (`test/Axioms.lean`, output
in `docs/verification/axioms.txt`). Every commit is built from scratch and checked by the
GitHub Actions workflow *Verify* (`scripts/verify.sh`).

Numbers of results are those of the version of the paper that this release accompanies
(December 2026); names in parentheses such as `mainThm` are the LaTeX labels of the paper.
Some comments in the sources also cite line numbers of the paper's LaTeX source (`main.tex`),
which is not part of this repository.

* Sections 3–6, Theorem 5.2 (both sentences), Theorem A (= Theorem 6.12), Theorem 6.9,
  Theorem 7.2, Proposition 7.6 and Corollary 7.8 depend on **no** external hypothesis.
* Lemma 7.4, Theorem 7.5 and Theorem 7.7 depend on **exactly one** external hypothesis,
  `AbeCat k m` (Abe's categorification theorem `[𝓑_m] ≅ H`, `[B_s{1}] ↦ \underline H_s`, see
  [below](#the-external-hypothesis)), equivalently its form `AbeCatOrdinary k m` for the ordinary
  category of Soergel bimodules. Equation (7.1) (`eq:factA`), which the paper quotes from
  [AbeOneSided], is **proved** from this hypothesis (`eq_factA`).
* Not formalized: the uniqueness part of the universal property of `𝒜_{n+1}` (only existence of
  the lift and the fact that it extends the data), the remarks of the paper (e.g. Remark 7.3 on
  parity complexes), and the results that the paper only quotes (Section 2: [BD], [DPS], [Jim]
  surjectivity statements).
* Some statements are formalized in an equivalent formulation rather than literally; they are
  listed in [Formulations that differ from the paper](#formulations-that-differ-from-the-paper).

## Where to start

* [`REFEREE_GUIDE.md`](REFEREE_GUIDE.md): the main theorems in ordinary notation, with links to
  the formal statements and definitions.
* [`CategoricalSchurWeyl/Main.lean`](CategoricalSchurWeyl/Main.lean) is the table of contents:
  one alias per result of the paper, in the paper's order and with its numbering, each with a
  docstring giving the statement, the LaTeX label, the exact hypotheses and the original
  declaration. It is the only place with paper-numbered names (namespace `CatSW.Main`).
* [`docs/DESIGN.md`](docs/DESIGN.md): architecture and design decisions.
* [`scripts/verify.sh`](scripts/verify.sh): builds the library and runs all checks.

## Main results

| paper | `Main.lean` alias | original declaration | hypotheses |
|---|---|---|---|
| §3.2 (`sec:singSoergel`): `^∅𝓑^∅` is the usual category of Soergel bimodules | `section_3_2_ordinary` | `CatSW.isSoergel_iff_isSingSoergel`, `CatSW.soergelEquivBcat` | `k` a field |
| key input: `R ⊗_{R^J} R` is a graded summand of a classical Bott–Samelson bimodule | `section_3_2_RJR` | `CatSW.RJR_isGradedSummand_classical` | `k` a domain |
| Definition 4.1 (`2KM-alg`): the 2-Kac–Moody algebra `𝒜_{n+1}` | `definition_4_1` | `CatSW.TwoKM`, `CatSW.TwoKM.bicategory` | — |
| Definition 4.2 ⟹ pseudofunctor `𝒜_{n+1} → Cat` | `twoKM_lift` | `CatSW.TwoKM.lift` | relations (R3), (R4) |
| diagrams (eq. (4.1)) = images of the 2-morphisms of `𝒜_{n+1}` | `definition_4_1_diag_iff` | `CatSW.TwoKM.diag_iff_exists_hom₂` | (R3), (R4), orthogonality (R1) |
| Lemma 4.6 (`lem:monoidal-end`): `End_𝒜(𝒱)` is (strict) monoidal | `lemma_4_6` | instance `StrEquivEnd.instMonoidalCategory` | — |
| §5.1 (`sec:Vmn`): `𝒱_{m,n} ≅ ⨁_μ ^{L(μ)}𝓑^∅` (`k`-linear; also on degree-0 morphisms); weight spaces = summands | `section_5_1_vcatEquivPi`, `section_5_1_vcatEquivPi_linear`, `section_5_1_deg0VcatEquivPi`, `section_5_1_wt_iff_supported` | `CatSW.Vmn.vcatEquivPi`, `vcatEquivPi_linear`, `deg0VcatEquivPi`, `wt_ofComp_iff_supported` | `k` a commutative ring (domain for the weights) |
| universal property of `𝒜_{n+1}` in any `k`-linear bicategory (existence; the lift extends the data) | `theorem_5_2_universal`, `theorem_5_2_universal_extends` | `CatSW.TwoKM.KLData.liftB`, `liftB_extends` | relations of Def. 4.1 in the target |
| the bicategory `𝒮Bim_0` | `sBimZero` | `CatSW.SBimZero` | — |
| **Theorem 5.2** (`thm:KL-2rep`), first sentence: the assignments of §5.2 define a 2-functor `𝕍_{m,n} : 𝒜_{n+1} → 𝒮Bim_0` | `VV`, `theorem_5_2_twoFunctor` | `CatSW.Thm52.VV`, `theorem_5_2_twoFunctor` (relations: `Thm52.G_isKL`) | `k` a domain |
| **Theorem 5.2**, second sentence: the Khovanov–Lauda datum on `𝒱_{m,n}` is an integrable 2-representation (complete Definition 4.2), obtained from `𝕍_{m,n}` by postcomposition (all 2-morphisms, natural in the object) | `theorem_5_2`, `theorem_5_2_postcomposition`, `theorem_5_2_postcomposition'`, `theorem_5_2_postcomposition_natural` | `CatSW.Vmn.theorem_5_2_full`, `CatSW.Thm52.theorem_5_2_postcomposition*` | `k` a domain |
| Lemma 6.2 (`StrEq`), Lemma 6.3 (`NatStrEq`), Prop. 6.4 (`prop:right-monoidal`) | `lemma_6_2`, `lemma_6_3`, `proposition_6_4` | `CatSW.Vmn.lemma_6_2`, `lemma_6_3`, `prop_6_4` | `k` a domain |
| Prop. 6.6 (`f-f`): `F` fully faithful | `proposition_6_6` | `CatSW.Vmn.theoremA_fullyFaithful'` | `k` a domain; all `m`, `n` |
| Lemma 6.7 (`lem:merge-split`) | `lemma_6_7_E`, `lemma_6_7_F` | `CatSW.Vmn.Epow_iso`, `Fpow_iso` | `k` a domain |
| Lemma 6.8 (`gen_lem`), Bott–Samelson form | `lemma_6_8` | `CatSW.Vmn.BS_isGradedSummand_word` | `m ≤ n + 1` |
| **Theorem 6.9** (`thm_fullness_Web`), for bimodule maps between the word bimodules of `𝕍_{m,n}` | `theorem_6_9` | `CatSW.Vmn.theorem_6_9` | `k` a domain; all `m`, `n` |
| Theorem 6.9 with "diagrams" read as images under the 2-functor `𝕍_{m,n}` | `theorem_6_9_images` | `CatSW.Thm52.theorem_6_9_images` | `k` a domain; all `m`, `n` |
| Theorem 6.9 stated directly in `𝒮Bim_0`: every 2-morphism `𝕍_{m,n}(f) ⟶ 𝕍_{m,n}(g)` lies in the closure `ImgVV` of the images `VV.map₂ η` and the polynomials | `theorem_6_9_literal` | `CatSW.Thm52.theorem_6_9_literal` (`Soergel/Thm52Img2Main.lean`) | `k` a domain; all `m`, `n` |
| Lemma 6.10 (`lem:Rlinear`) | `lemma_6_10` | `CatSW.Vmn.respectsCentral` | `n ≥ 1` |
| Prop. 6.11 (`ess-surj`) | `proposition_6_11` | `CatSW.Vmn.Φ_essSurj`, `CatSW.Vmn.externalKL` | `n ≥ 1`, `1 ≤ m ≤ n + 1` |
| **Theorem A = Theorem 6.12** (`mainThm`): `F : 𝓑_m → End_𝒜(𝒱_{m,n})^rev` fully faithful; a `k`-linear monoidal equivalence | `theoremA_fullyFaithful`, `theoremA_isEquivalence`, `theoremA_monoidal`, `theoremA_linear` | `CatSW.Vmn.theoremA_fullyFaithful'`, `theoremA`, `theoremA_monoidal`, `theoremA_linear` | `k` a domain; equivalence for `n ≥ 1`, `1 ≤ m ≤ n + 1` |
| Theorem A with the **ordinary** Soergel category as source (fully faithful, additive, `k`-linear, monoidal; equivalence) | `theoremA_ordinary_fullyFaithful`, `theoremA_ordinary_linear`, `theoremA_ordinary`, `theoremA_ordinary_monoidal` | `CatSW.Vmn.theoremA_ordinary*` | `k` a field |
| **Theorem 7.2** (`thm:graded`): graded `F` fully faithful, `k`-linear, monoidal, commuting with shifts (natural and coherent `Functor.CommShift ℤ`, compatible with `⊗`); equivalence | `theorem_7_2_complete`, `theorem_7_2_shift_natural`, `theorem_7_2_shift_naturality`, `theorem_7_2_shift_monoidal`, `theorem_7_2_fullyFaithful`, `theorem_7_2`, `theorem_7_2_monoidal`, `theorem_7_2_linear`, `theorem_7_2_shift` | `CatSW.Vmn.theorem_7_2_*` | `k` a domain; equivalence for `n ≥ 1`, `1 ≤ m ≤ n + 1` |
| Theorem 7.2 with the ordinary Soergel category (complete statement: `k`-linear, monoidal, `Functor.CommShift ℤ`, equivalence) | `theorem_7_2_ordinary_complete`, `theorem_7_2_ordinary_shift_naturality`, `theorem_7_2_ordinary_fullyFaithful`, `theorem_7_2_ordinary`, `theorem_7_2_ordinary_monoidal` | `CatSW.Vmn.theorem_7_2_ordinary*` | `k` a field |
| uniqueness of `ch : [𝓑_m] ≅ H` with `ch [B_s{1}] = \underline H_s` | `abe_ch_unique` | `CatSW.Vmn.abe_ch_unique` | — |
| Krull–Schmidt input of Lemma 7.4: `[^J𝓑^∅]` is free over `𝒜` | `ksHyp` | `CatSW.Vmn.ksHyp` | `k` a field |
| (Abe): Abe's categorification theorem, for `𝓑_m` and for the ordinary category, and their equivalence | `abeCat`, `abeCatOrdinary`, `abeCatOrdinary_iff` | `CatSW.Vmn.AbeCat`, `AbeCatOrdinary`, `abeCatOrdinary_iff` | `k` a field (**external hypothesis**, a `Prop`) |
| rank of `[^J𝓑^∅]`: it contains as many classes linearly independent over `𝒜` as there are cosets in `W_J \ S_m` | `ksing_indep` | `CatSW.Vmn.ksing_indep` | `k` a field |
| **Equation (7.1)** (`eq:factA`): `ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J`, proved for every `ch` as in (Abe) | `eq_factA` | `CatSW.Vmn.eq_factA` (`abe_ch_RJR_of_indep`) | `k` a field |
| the statement `AbeFull` (= (Abe) and eq. (7.1)) is equivalent to (Abe); same for the ordinary forms | `abeFull_iff_abeCat`, `abeFullOrdinary`, `abeFullOrdinary_iff` | `CatSW.Vmn.abeFull_iff_abeCat`, `AbeFullOrdinary`, `abeFullOrdinary_iff` | `k` a field |
| **Lemma 7.4** (`thm:Abe`): `ch_J : [^J𝓑^∅] ≅ \underline H_J H` as right `H`-modules | `lemma_7_4`, `lemma_7_4_ordinaryHyp` | `CatSW.Vmn.lemma_7_4_abeCat` | `k` a field, `AbeCat k m` (resp. `AbeCatOrdinary k m`) |
| **Theorem 7.5** (`thm:decatV`): the unique right `H`-linear `Ψ : [𝒱_{m,n}] ≅ V_𝒜^{⊗ m}` | `theorem_7_5`, `theorem_7_5_ordinaryHyp` | `CatSW.Vmn.theorem_7_5_abeCat` | `k` a field, `AbeCat k m` (resp. `AbeCatOrdinary k m`) |
| **Proposition 7.6** (`prop:SW`): `ρ : H_{𝒜'}^op ≅ End_{U̇_{𝒜'}}(V_{𝒜'}^{⊗ m})` | `proposition_7_6`, `proposition_7_6_general` | `CatSW.SW.proposition_7_6`, `CatSW.SW.rhoU_bijective` | `m ≤ n + 1` (any commutative `𝒜`-algebra; resp. any commutative ring and unit `v`) |
| **Theorem 7.7** (`decategorification`): `[F]`, `α`, `ρ` are `𝒜`-algebra homomorphisms, `α ∘ [F] = ρ`, all isomorphisms in the stable range | `theorem_7_7`, `theorem_7_7_ordinaryHyp` | `CatSW.Vmn.theorem_7_7_abeCat` | `k` a field, `AbeCat k m` (resp. `AbeCatOrdinary k m`); isomorphisms for `n ≥ 1`, `1 ≤ m ≤ n + 1` |
| the `𝒜`-algebra structure of `[End^gr]` in Theorem 7.7 is "shift of values": `v^t [G] = [G{t}]` | `theorem_7_7_algebraStructure` | `CatSW.Vmn.theorem_7_7_algebraStructure` | `k` a field |
| **Corollary 7.8** (`cor:SW`): quantum and classical Schur–Weyl duality | `corollary_7_8_1`, `corollary_7_8_2` | `CatSW.SW.corollary_7_8_1`, `corollary_7_8_2` | `m ≤ n + 1` |

Internal names of Section 7 that predate the final numbering are kept unchanged (they follow an
off-by-one numbering): `Vmn.lemma_7_3` (= Lemma 7.4), `Vmn.theorem_7_4` (= Theorem 7.5),
`Vmn.theorem_7_6` (= Theorem 7.7, unbundled), the files `Decat/Thm73.lean`, `Thm74.lean`,
`Thm76.lean`, and `Lemma73Statement`, `Thm74Statement`, `Thm76Statement`. Their docstrings use the
final numbering.

### Results of the literature that are proved here

Some facts that the paper quotes from the literature or uses without proof are proved here:
the quiver Hecke and inversion relations for the Khovanov–Lauda action ([KL3], [KLerratum],
[Br]), in the polynomial model (`Soergel/KLDatum.lean`, `Soergel/Braid*.lean`,
`Soergel/Inversion*.lean`); that the second adjunction is given by diagrams
(`DoubleCentralizer/SecondAdjunction.lean`, `Soergel/SecondAdjDiag.lean`); the Krull–Schmidt
property of singular Soergel bimodules over a field (`KrullSchmidt/*.lean`, `Decat/KS*.lean`);
Proposition 5.1 ([CR], [LLPT]); and that `R ⊗_{R^J} R` is a summand of a Bott–Samelson bimodule
(`Soergel/ClassicalRJR*.lean`).

## The external hypothesis

**`CatSW.Vmn.AbeCat k m`** (`Decat/AbeCat.lean`) is the only result used and not proved in this
project. It states that `AbeCatData k m` is inhabited, i.e. that there is an isomorphism of
`𝒜`-algebras `ch : [𝓑_m] ≅ H` with

* `ch [B_s{1}] = \underline H_s` for every simple reflection `s` (Abe's categorification theorem,
  [AbeBim]).

Nothing else is assumed. Such a `ch` is unique (`abe_ch_unique`). Here `[𝓑_m]` is the split
Grothendieck group of the **singular model** `𝓑_m = ^∅𝓑^∅` (`Bcat k m`); Abe proves the statement
for the ordinary category of Soergel bimodules, and the two categories are identified (as monoidal
categories, over a field) by `soergelEquivBcat`. `AbeCat` appears as a hypothesis only in Lemma
7.4, Theorem 7.5 and Theorem 7.7; it is a hypothesis of these theorems, not an axiom. The same
hypothesis stated for the ordinary category, `CatSW.Vmn.AbeCatOrdinary k m`
(`Decat/AbeCatOrdinary.lean`: `ch : [SoergelCat_m] ≅ H` with `ch [B_s{1}] = \underline H_s`), is
equivalent to `AbeCat k m` over a field (`abeCatOrdinary_iff`), and the three results are also
stated with it (`*_ordinaryHyp`).

### Equation (7.1) is a theorem

The paper also quotes eq. (7.1) (`eq:factA`), `ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J`
for every `J ⊆ S`, from [AbeOneSided]. It is not an additional hypothesis (the statement `AbeFull` of
`Decat/Thm73.lean`, which includes it as a second clause, is only an intermediate statement): it is **proved** from `AbeCat`
(`CatSW.Vmn.eq_factA`, for `k` a field and the same `m`), so that `AbeFull k m ↔ AbeCat k m`
(`abeFull_iff_abeCat`). The character `ch` is not defined in the project (it is the isomorphism
given by the hypothesis), so the formula is not obtained by a computation of characters; the
proof is (`Decat/AbeCat.lean`, `Decat/SingIndep*.lean`), with `X = ch [R ⊗_{R^J} R]`,
`P_J = ∑_{w ∈ W_J} v^{-2ℓ(w)}` and `c_J = ch ∘ ext_J : [^J𝓑^∅] → H`:

1. `c_J` is injective (Krull–Schmidt) with image in `\underline H_J H`, a free `𝒜`-module of
   rank `|W_J \ S_m|` (`[B_s{1}] · ext_J x = (v + v⁻¹) ext_J x` for `s ∈ J`);
2. `X · c_J(x) = P_J · c_J(x)` (`res_J ∘ ext_J = P_J`), and `X · \underline H_s = (v + v⁻¹) X`
   for `s ∈ J` (`R ≅ R^s ⊕ R^s(-2)` as `(R^J, R^s)`-bimodules), hence
   `X · \underline H_J = v^{ℓ(w_J)} P_J · X`;
3. `[^J𝓑^∅]` contains `|W_J \ S_m|` classes linearly independent over `𝒜` (`ksing_indep`: the
   classes of the Bott–Samelson bimodules of reduced words of the minimal coset representatives,
   restricted to `(R^J, R)`-bimodules; they are separated by the dimensions of spaces of
   eigen-functionals with values in `Frac(R)`, an additive invariant which is triangular with
   respect to the length). Hence the image of `c_J` has full rank in `\underline H_J H`, and
   `X · y = P_J · y` for every `y ∈ \underline H_J H`;
4. for `y = \underline H_J`: `v^{ℓ(w_J)} P_J · X = P_J · \underline H_J`, and `H` is torsion-free.

## Formulations that differ from the paper

The following are equivalent formulations or documented modelling choices, not literal
transcriptions; each is stated in the docstrings of `Main.lean`.

* **Weights.** `𝒜_{n+1}` acts on `𝒱_{m,n}` with weights in `ℤ^{n+1}` (`Vmn.Wt n`), not in the
  weight lattice of `𝔰𝔩_{n+1}` (see Conventions).
* **No formal direct sums in `𝒜_{n+1}`.** The 1-morphisms of `TwoKM` are words, not formal direct
  sums of words; the inversion relations are stated on matrix entries (`TwoKM/Defs.lean`).
* **`𝒮Bim_0`.** The adjoined object `0` is the zero algebra (1-morphisms to/from it are zero
  bimodules, unique up to unique isomorphism); `𝒮Bim_0` is the non-strict bicategory of
  bimodules, and `𝕍_{m,n}` is a pseudofunctor into it with identity `mapId` and `eqToIso`
  `mapComp` (the paper uses a strict 2-functor into a strictification).
* **Theorem 5.2, second sentence.** "Postcomposition gives the 2-representation" is proved
  component-wise for every 2-morphism and naturally in the object of `𝒱_λ`
  (`theorem_5_2_postcomposition*`); it is not packaged as a pseudonatural equivalence of
  pseudofunctors (the representable pseudofunctor on `𝒮Bim_0` is not constructed).
* **Theorem 6.9 with images of `𝕍_{m,n}`.** `theorem_6_9_literal` states the theorem directly for
  2-morphisms `𝕍_{m,n}(f) ⟶ 𝕍_{m,n}(g)` of `𝒮Bim_0` and the class `ImgVV` generated by the images
  `VV.map₂ η` and the polynomials; the polynomial-free part of the class is exactly the set of images
  (`Thm52.imgVV₀_iff`). Horizontal composition is taken through the structural isomorphisms `mapComp`
  of the pseudofunctor (the paper works in a strictification). `theorem_6_9` (`PolyDiag`) and
  `theorem_6_9_images` (`ImgDiag`) are the same statement for the word bimodules `VW`.
* **Universal property of `𝒜_{n+1}`.** Existence of the lift and the fact that it extends the
  data are proved (`theorem_5_2_universal_extends`); uniqueness is not formalized.
* **`U̇`.** The algebra `U̇_𝒜` is not constructed; `End_{U̇}(V^{⊗ m})` is the centralizer of the
  weight projections and all divided powers `E_i^{(r)}`, `F_i^{(r)}` (`SW.udotCentralizer`), as
  the paper describes the action.

## Building and checking

Requirements: [elan](https://github.com/leanprover/elan), which installs the right version of
Lean automatically. The toolchain is Lean `v4.36.0` (`lean-toolchain`), and the Mathlib
dependency is pinned to tag `v4.36.0` (`lakefile.toml`; exact commits of all dependencies in
`lake-manifest.json`).

```sh
lake exe cache get   # download the precompiled Mathlib
scripts/verify.sh    # lake build + all checks; ends with "ALL CHECKS PASSED"
```

`scripts/verify.sh` builds the library (`CategoricalSchurWeyl.lean` imports every module), checks
that the sources contain no `sorry`, `axiom` or `native_decide`, runs `#print axioms` on every
result (`test/Axioms.lean`; the output must agree with `docs/verification/axioms.txt` and contain
only the three standard axioms), and compiles the tests of `test/audit/`: sanity checks of the
definitions (`AuditSanity.lean`, `AuditAxioms.lean`), the content of the external hypothesis
(`AbeCatSanity.lean`) and the list of results whose statement mentions it (`AbeUsage.lean`,
output in `docs/verification/abe_usage.txt`). The same script is run by GitHub Actions on every
commit (`.github/workflows/ci.yml`); a release is created only for a commit that passed.

To check a single file: `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file>`
(the lakefile sets these two options for the library).

## Repository layout

| directory | content | paper |
|---|---|---|
| `CategoricalSchurWeyl/TwoRep/` | 2-representation data `KMData`, relations `IsTwoRep`, integrability, strongly equivariant functors `StrEquivEnd` and its monoidal (`Monoidal.lean`) and `k`-linear (`Linear.lean`) structures, words and diagrams | §4 |
| `CategoricalSchurWeyl/TwoKM/` | the 2-Kac–Moody algebra by generators and relations; the pseudofunctor into `Cat` defined by a 2-representation; diagrams = images of 2-morphisms; universal property in `k`-linear bicategories | Def. 4.1, Def. 4.2, Thm. 5.2 |
| `CategoricalSchurWeyl/DoubleCentralizer/` | abstract Section 6: monoidal functor from a commuting action, full faithfulness, local fullness, essential surjectivity, equivalence; graded version | §6, Thm. 7.2 (abstract) |
| `CategoricalSchurWeyl/Graded/` | graded algebras and bimodules, shifts, direct sums, tensor products, bicategory of graded bimodules | §2–3 |
| `CategoricalSchurWeyl/Soergel/` | invariants, (singular) Soergel bimodules and the ordinary category, `𝒱_{m,n}`, the Khovanov–Lauda action, Theorem 5.2 (`Thm52*.lean`: the 2-functor `𝕍_{m,n}`), Theorem 6.9, Theorem A, Theorem 7.2, `𝒮Bim_0`, fidelity complements (`Fidelity*.lean`) | §3, §5, §6, Thm. 7.2 |
| `CategoricalSchurWeyl/SchurWeyl/` | tensor space, Hecke algebra and its bases, parabolic elements `H̲_J` and weight spaces as right ideals `H̲_J H`, Proposition 7.6, Corollary 7.8 | §2.3, §7 |
| `CategoricalSchurWeyl/KrullSchmidt/` | local endomorphism rings, Krull–Remak–Schmidt–Azumaya, hom-finite Karoubian categories are Krull–Schmidt, freeness of split Grothendieck groups (over `ℤ` and over `ℤ[v, v⁻¹]`) | §7.2 |
| `CategoricalSchurWeyl/Decat/` | split Grothendieck groups of graded categories, the concrete `[𝓑_m]`, `[𝒱_{m,n}]`, Lemma 7.4, Theorems 7.5, 7.7 | §7 |
| `CategoricalSchurWeyl/Main.lean` | table of contents of the results, final numbering | |
| `test/` | `Axioms.lean` (`#print axioms`), `audit/` (sanity checks of the definitions and of the external hypothesis) | |
| `scripts/`, `.github/` | `verify.sh` (all checks), the link checker of the guide, the CI workflow | |
| `docs/` | design notes, verification output | |

## Conventions

* **Base ring.** The paper works over a field. Sections 3–6 and Theorem 7.2 are formalized for a
  commutative domain `k`; the identification with ordinary Soergel bimodules and Section 7.2–7.4
  assume `[Field k]`. Over a domain that is not a field, the class of singular Soergel bimodules
  of the project (defined by the paper's recipe) need not be closed under graded summands, so the
  domain versions are statements about these categories, not about their Karoubian completions.
* **0-indexing.** Indices are `0`-based: the colour `i : Fin n` is the paper's `i + 1` (simple
  root `α_i = e_i - e_{i+1}` on weights `Wt n = Fin (n + 1) → ℤ`); the simple reflection
  `s_{j+1}` corresponds to `j : Fin (m - 1)`; the part `l : Fin (n + 1)` of a weak composition is
  the paper's `μ_{l+1}` (see `Soergel/WeakComp.lean`, `Decat/External.lean`).
* **Weights.** For `𝒱_{m,n}` the weights are `ℤ^{n+1}` (weights of `𝔤𝔩_{n+1}`) rather than the
  weight lattice `P` of `𝔰𝔩_{n+1}`; roots and pairings factor through `P`, and all weights of
  `𝒱_{m,n}` have the same level `m`, so the 2-representation is the same.
* **`rev` monoidal structure.** The monoidal structure of `StrEquivEnd D` is
  `G ⊗ H = G ⋙ H` ("first `G`"), i.e. the paper's `End_𝒜(𝒱)^rev`; Theorem A is stated as a
  monoidal equivalence `𝓑_m ≌ End_𝒜(𝒱_{m,n})^rev`. The paper's ring `[End^gr_𝒜(𝒱)]` (product
  `[G][H] = [G ∘ H]`) is `EndGrK τ = (K0 (EndGr (D τ)))ᵐᵒᵖ` (`Decat/Thm77Shift.lean`).
* **Single-category formulation.** A 2-representation is one `k`-linear category `𝒱` with
  endofunctors `E_i`, `F_i` and weight subcategories `𝒱_λ` given as object properties
  (Definition 4.2 (R1), `𝒱 = ⨁_λ 𝒱_λ`), not a family of categories indexed by weights.
* **Graded categories.** `Deg0 C` is the paper's `C^gr` (same objects, degree-`0` morphisms).
  Brackets `[C]` denote the split Grothendieck group `K0 (Deg0 C)`, a module over
  `𝒜 = ℤ[v, v⁻¹]` with `v [M] = [M{1}]` and `(M{r})_j = M_{j+r}`.
* **Composition.** Mathlib's composition is diagrammatic (`f ≫ g` is "first `f`"); the paper's
  `E_i G` is Lean's `G ⋙ E i` (see the top of `TwoRep/Data.lean`). In bicategories of bimodules a
  paper 1-morphism `K → J` (an `(R^J, R^K)`-bimodule) is a 1-morphism `R^J ⟶ R^K` of `GrAlg k`,
  so the paper's `𝒮Bim_0` is the 1-cell opposite of `SBimZero k m`.

## License

Apache License 2.0, see [`LICENSE`](LICENSE).

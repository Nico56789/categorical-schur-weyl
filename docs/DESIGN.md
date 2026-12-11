# Architecture of the formalization

Paper: J. C. Arias, N. Libedinsky, *A categorical Schur–Weyl duality*.
Section numbers below are those of the paper (1 Intro, 2 Preliminaries, 3 Singular Soergel
bimodules, 4 The 2-Kac–Moody algebra, 5 `𝒱_{m,n}` and the Khovanov–Lauda action,
6 Equivalence of categories, 7 Decategorification).

## 0. Guiding decisions

1. **Single-category formulation.** Definition 4.2 (R1) says `𝒱 = ⨁_λ 𝒱_λ` and gives
   `E_i, F_i` as endofunctors of `𝒱`. We formalize exactly this: one `k`-linear category `V`,
   endofunctors `E i`, `F i`, and the weight subcategories as object properties `wt lam`.
   This avoids transporting along equalities of weights such as `λ + α_i - α_i = λ`.
2. **Componentwise equations.** All identities between natural transformations are stated
   on components. Paper `E_i G` (first `G`) is Lean `G ⋙ E i`.
3. **`End_𝒜(𝒱)^rev` is the primary monoidal structure.** Mathlib's monoidal structure on
   `C ⥤ C` has `F ⊗ G = F ⋙ G`, i.e. "first `F`": this is the paper's `G ⋆ G' = G' ∘ G`.
   The literal `End_𝒜(𝒱)` (product `G ∘ G'`) is its `MonoidalOpposite`.
4. **Only the data of a 2-representation is needed to define `End_𝒜(𝒱)`.** The relations
   (R3), (R4) are a separate predicate `KMData.IsTwoRep`; the triangle identities of
   `E_i ⊣ F_i` are part of the data (they are needed for Lemma 4.6, `lem:monoidal-end`).
5. **Abstract first.** Section 6 is proved for an arbitrary 2-representation datum with a
   commuting right action; the concrete `𝒱_{m,n}` is then an instance whose hypotheses are
   the paper's Proposition 5.1, Lemma 6.8, Theorem 6.9 and elementary facts.

## 1. Layers

### Layer A — Section 4 (`CategoricalSchurWeyl/TwoRep/`)

| file | content | paper |
|---|---|---|
| `Data.lean` | `KMData`, `StrEquivEnd`, `StrEquivEnd.Hom`, category | Def. 4.2 (data), 4.3, 4.4 |
| `Monoidal.lean` | monoidal structure on `StrEquivEnd D` with `G ⊗ H = G ⋙ H` | Lemma 4.6 |
| `Words.lean` | `Word I`, `Word.functor`, `ζW : W G ≅ G W`, compatibility of `G` with cups/caps, of equivariant transformations with `ζ'` and `ζW` | §4.5.2, Remark 4.5 |
| `Diagrams.lean` | inductive class `Diag` of "diagrams with central elements in regions"; naturality; compatibility of every strongly equivariant `G` with every diagram | [BrD, Rem. 4.9], eq. (4.1) |
| `Relations.lean` | `KMData.IsTwoRep` : (R3), (R4) for type `A_n` | Def. 4.2 relations |

`Diag D pairing Z lam W W' a` : `a` is a family of morphisms `a M h : W(M) ⟶ W'(M)` for `M`
of weight `lam` (the weight of the rightmost region). Generators: dot, crossing, cup, cap,
central elements `z ∈ Z lam` (the paper's "polynomials in regions"), and the entries of the
two-sided inverses of the matrices of (R4) — `σ_ij` for `i ≠ j` (`sigmaInv`) and `ρ_{i,λ}`
(`rhoPosInv`, `rhoPosInvDot`, `rhoNegInv`, `rhoNegInvDot`, whose size `c = |⟨λ, α_i^∨⟩|` is fixed
by `pairing`), i.e. exactly the generating 2-morphisms that Definition 4.1 adjoins. Closed under
vertical composition, whiskering on both sides, `k`-linear combinations and re-bracketing (no
general matrix inverses). With no central elements, `Diag` is exactly the class of images of the
2-morphisms of `𝒜_{n+1}` under `TwoKM.lift` (`TwoKM.diag_iff_exists_hom₂`,
`TwoKM/DiagBridge.lean`).

### Layer B — abstract Section 6 (`CategoricalSchurWeyl/DoubleCentralizer/`)

Setting: a datum `D : KMData k I Λ V`, a category `ℬ` and a functor `Φ : ℬ ⥤ StrEquivEnd D`.

| file | statement | paper |
|---|---|---|
| `Action.lean` | if `ℬ` is monoidal and acts on `V` on the right, `E_i, F_i` are right-linear (module) functors and `x, τ, η, ε` are module transformations, then `B ↦ (− ⊙ B, lineators)` is a monoidal functor `ℬ ⥤ StrEquivEnd D` | Lemmas 6.2, 6.3, Prop. 6.4 |
| `FullyFaithful.lean` | `Φ` is fully faithful if there is `R_ω` of weight `ω` with (i) `f ↦ Φ(f)_{R_ω}` injective with image the maps commuting with `End(R_ω)`; (ii) the maps `Φ_B(h)`, `h : R_ω ⟶ M`, are jointly epi for `M ∈ 𝒱_ω`; (iii) every object reaches `𝒱_ω` through weight-locally faithful `E_i, F_i` and finite retract sums | Prop. 6.6 |
| `Central.lean` | if the dot of a letter `X` satisfies a monic relation with central coefficients `c_r` on `𝒱_λ` and `1, x, …, x^{d-1}` are independent, every strongly equivariant `G` satisfies `G(c_r) = c_r` | Lemma 6.10 |
| `EssSurj.lean` | `Φ` is essentially surjective if there is `R_0` of weight `μ_0` with (a) every object of `𝒱_{μ_0}` is `Φ_B(R_0)`; (b) every object is a finite retract-sum of `W(R_0)`'s; (c) every map `W(R_0) ⟶ W'(R_0)` is the value of a diagram in `Diag Z`; (d) every `G` respects `Z` | Prop. 6.11 |
| `Main.lean` | equivalence of monoidal categories | Thm. 6.12 (abstract form) |

The hypotheses (b), (c) are the abstract forms of Lemma 6.8 and Theorem 6.9 (Webster's local
fullness); (d) follows from `Central.lean` and Proposition 5.1.

### Layer C — concrete algebra (`CategoricalSchurWeyl/Soergel/`, `Graded/`)

Invariant rings `R^J`, graded bimodules, Bott–Samelson bimodules, `^J𝓑^K`, the ordinary
category of Soergel bimodules, weak compositions, `E_i(μ)`, `F_i(μ)`, Proposition 5.1, the
Khovanov–Lauda maps, Theorem 5.2, Lemmas 6.7, 6.8, Theorem 6.9 (literal form, `Thm69*.lean`),
Theorem A, Theorem 7.2, the bicategory `𝒮Bim_0`, and the 2-functor `𝕍_{m,n} : 𝒜_{n+1} → 𝒮Bim_0`
of Theorem 5.2 (`Thm52*.lean`: the assignments `Thm52.G` are checked against every relation of
Definition 4.1 by evaluating on `𝒱_{m,n}`, where the relations are known (`theorem_5_2_full`),
and pulling back along the faithful functor `1_λ ⊗ -`; then `KLData.liftB` gives the
pseudofunctor `Thm52.VV`). `Fidelity*.lean`: `𝒱_{m,n} ≅ ⨁_μ ^{L(μ)}𝓑^∅`, Theorems A and 7.2 for
the ordinary category with linearity and shifts, `liftB_extends`, (Abe) for the ordinary category.

### Layer D — Section 7 and Section 2 (`CategoricalSchurWeyl/SchurWeyl/`, `Decat/`, `KrullSchmidt/`)

Hecke algebra, tensor space, Proposition 7.6 (`prop:SW`), Corollary 7.8 (`cor:SW`), split
Grothendieck groups, Krull–Schmidt, Lemma 7.4, Theorems 7.5, 7.7.

## 2. External results cited in the paper

They were first admitted as explicit hypotheses; all are now proved except Abe's theorem.

* [KL3, Thm 6.13] + erratum, [Br]: the Khovanov–Lauda maps satisfy (R3), (R4) (used in Thm 5.2):
  proved in the polynomial model.
* [CR §3.2.1], [LLPT]: freeness of partially symmetric polynomials (Prop. 5.1): proved.
* [Abe]: `[𝓑_m] ≅ H`, `[B_s{1}] ↦ \underline H_s` (Section 7): the only external hypothesis,
  `AbeCat k m`. The character formula (7.1) for `R ⊗_{R^J} R` is proved from it (`eq_factA`).
* [BD], [DPS], [Jim]: surjectivity statements of Section 2 (not used in the proofs of the
  main theorems; only quoted, not formalized).

# Guide for referees

This is a short guide to the Lean 4 formalization of

> J. C. Arias, N. Libedinsky, *A categorical Schur–Weyl duality*,

written for a reader who knows representation theory and has little or no experience with Lean.
It explains what has been verified, and gives, for each main theorem, the statement in ordinary
notation next to a link to its formal statement and to the definitions that the statement uses.
Numbers of results are those of the version of the paper that this release accompanies
(December 2026).

## 1. What has been checked, and what you need to read

Lean is a proof assistant: every proof in this repository has been checked, step by step, by
Lean's kernel. You do **not** need to read any proof. To be convinced that a theorem of the paper
has been verified, it is enough to check two things.

1. **The statement says what it should.** This means reading the formal statement of the theorem
   and the definitions it refers to. All the main statements are collected in one file,
   [`Main.lean`](CategoricalSchurWeyl/Main.lean), in the order of the paper; the links below
   point to the relevant lines.
2. **Nothing has been assumed without proof.** Section 6 explains how this is checked
   mechanically. In short: the library contains no `sorry` (Lean's placeholder for a missing
   proof) and no axiom of its own; every result depends only on the three standard axioms of
   Lean's logic; and the single external theorem that is used (Abe's categorification theorem)
   appears as an explicit hypothesis in the statements of the three results that need it
   (Section 5).

The checks are run automatically on every version of this repository (GitHub Actions, "Verify"),
and the release was created only after they passed.

## 2. How to read a Lean statement

A theorem has the form

```lean
theorem name (hypotheses) : statement := proof
```

Only the part before `:=` matters. A short dictionary:

| Lean | meaning |
|---|---|
| `(k : Type u) [Field k]` | let `k` be a field (`[CommRing k] [IsDomain k]`: an integral domain) |
| `(hm : 1 ≤ m)` | a hypothesis, here `1 ≤ m`, named `hm` |
| `Fin n` | the set `{0, …, n-1}`; indices are `0`-based, so `i : Fin n` is the paper's `i + 1` |
| `C ⥤ D`, `C ≌ D` | a functor, an equivalence of categories |
| `X ⟶ Y`, `X ≅ Y` | a morphism, an isomorphism |
| `f ≫ g` | composition in diagrammatic order: first `f`, then `g` |
| `F.Faithful`, `F.Full`, `F.EssSurj`, `F.IsEquivalence` | the functor `F` is faithful, full, essentially surjective, an equivalence |
| `F.Additive`, `F.Linear k` | `F` is additive, `k`-linear on morphisms |
| `Nonempty F.Monoidal` | `F` carries the structure of a (strong) monoidal functor |
| `A ∧ B`, `A → B`, `∀`, `∃` | and, implies, for all, there exists |
| `structure` | a tuple of data together with the properties it must satisfy |

On GitHub one cannot click on a name to jump to its definition; this is why the tables below link
every name. (In an editor with the Lean extension, e.g. VS Code, Ctrl-click does it.)

## 3. Theorem A (Theorem 6.12)

**Statement.** Let $`\Bbbk`$ be a field, $`R=\Bbbk[x_1,\dots,x_m]`$ with $`\deg x_i=2`$, and
$`\mathcal{B}=\mathcal{B}_m`$ the monoidal category of Soergel bimodules of the symmetric group
$`S_m`$. Let $`\mathcal{V}_{m,n}`$ be the categorification of $`V^{\otimes m}`$ ($`V`$ the natural
representation of $`\mathfrak{sl}_{n+1}`$) by singular Soergel bimodules, with the Khovanov–Lauda
action of the 2-Kac–Moody algebra $`\mathcal{A}_{n+1}`$, and let
$`\mathrm{End}_{\mathcal{A}_{n+1}}(\mathcal{V}_{m,n})`$ be the monoidal category of strongly
equivariant endofunctors of $`\mathcal{V}_{m,n}`$ (the centralizer of the action).

> **Theorem A.** For all $`m\geq 1`$ and $`n\geq 0`$, the functor
>
> ```math
> F\colon \mathcal{B}\longrightarrow \mathrm{End}_{\mathcal{A}_{n+1}}(\mathcal{V}_{m,n})^{\mathrm{rev}},\qquad B\longmapsto -\otimes_R B,
> ```
>
> is fully faithful and monoidal. If $`n\geq 1`$ and $`m\leq n+1`$, it is an equivalence of
> monoidal categories.

**Formal statement.** [`Main.theoremA_ordinary_linear`](CategoricalSchurWeyl/Main.lean#L712)
(shown here with the variables of the file written out):

```lean
theorem theoremA_ordinary_linear (k : Type u) [Field k] (n m : ℕ) :
    (ΦOrd k n m).Faithful ∧ (ΦOrd k n m).Full ∧ (ΦOrd k n m).Additive ∧
      (ΦOrd k n m).Linear k ∧ Nonempty (ΦOrd k n m).Monoidal ∧
      (1 ≤ m → m ≤ n + 1 → 1 ≤ n → (ΦOrd k n m).IsEquivalence)
```

Here `ΦOrd k n m : SoergelCat k m ⥤ StrEquivEnd (DKL k n m)` is the functor `F`, and
`StrEquivEnd (DKL k n m)` is the centralizer with its reversed monoidal structure. In words: for
every field `k` and all `m`, `n`, the functor `F` is faithful, full, additive, `k`-linear and
monoidal, and it is an equivalence if `1 ≤ m ≤ n + 1` and `1 ≤ n`. That the resulting equivalence
is an equivalence *of monoidal categories* is
[`Main.theoremA_ordinary_monoidal`](CategoricalSchurWeyl/Main.lean#L731).

**The objects in the statement.**

| paper | Lean (the links lead to the definitions) |
|---|---|
| $`R`$, and the invariants $`R^J`$ for $`J\subseteq S`$ (graded, $`\deg x_i=2`$) | `RR k m`, `Rinv k m J`<br>[`Rinv`](CategoricalSchurWeyl/Soergel/Rings.lean#L173), [`RR`](CategoricalSchurWeyl/Soergel/Rings.lean#L334) |
| graded bimodules, bimodule maps, $`\otimes`$ | the bicategory `GrAlg k`: objects are graded `k`-algebras, a 1-morphism `A ⟶ B` is a graded $`(A,B)`$-bimodule, `M ≫ N` is $`M\otimes_B N`$, 2-morphisms are bimodule maps (of all degrees)<br>[`GrAlg`](CategoricalSchurWeyl/Graded/Basic.lean#L42), [`GrBimod`](CategoricalSchurWeyl/Graded/Basic.lean#L66), [`instBicategory`](CategoricalSchurWeyl/Graded/Bicategory.lean#L382) |
| Bott–Samelson bimodule $`R\otimes_{R^{s_1}}R\otimes\cdots\otimes_{R^{s_r}}R`$ | `classicalBSList k m [s_1, …, s_r]`<br>[`classicalBSList`](CategoricalSchurWeyl/Soergel/BottSamelson.lean#L408) |
| **the category of Soergel bimodules $`\mathcal{B}_m`$**: graded direct summands of finite direct sums of shifts of Bott–Samelson bimodules, with bimodule maps of all degrees | `SoergelCat k m`, the full subcategory of $`(R,R)`$-bimodules with property `IsSoergel`<br>[`IsSoergel`](CategoricalSchurWeyl/Soergel/ClassicalSoergel.lean#L109), [`SoergelCat`](CategoricalSchurWeyl/Soergel/ClassicalSoergel.lean#L116) |
| singular Soergel bimodules $`{}^J\mathcal{B}^K`$ (Section 3) | `SBim k m J K`, with property `IsSingSoergel`<br>[`IsSingSoergel`](CategoricalSchurWeyl/Soergel/BottSamelson.lean#L262), [`SBim`](CategoricalSchurWeyl/Soergel/BottSamelson.lean#L268) |
| $`\mathcal{V}_{m,n}=\bigoplus_\mu {}^{L(\mu)}\mathcal{B}^{\varnothing}`$, $`\mu`$ running over the weak compositions of $`m`$ with $`n+1`$ parts | `Vcat k n m`: bimodules over $`(\prod_\mu R^{L(\mu)},R)`$ all of whose components are singular Soergel bimodules<br>[`AA`](CategoricalSchurWeyl/Soergel/Rings.lean#L400), [`PV`](CategoricalSchurWeyl/Soergel/VmnObjects.lean#L453), [`Vcat`](CategoricalSchurWeyl/Soergel/VmnFunctor.lean#L69); the decomposition is [`Main.section_5_1_vcatEquivPi`](CategoricalSchurWeyl/Main.lean#L224) |
| the Khovanov–Lauda action: $`E_i`$, $`F_i`$, adjunctions, dots $`x_i`$, crossings $`\tau_{ij}`$ (Section 5.2) | `DKL k n m`, a `KMData` (the list of these data) on `Vcat k n m`<br>[`KMData`](CategoricalSchurWeyl/TwoRep/Data.lean#L59), [`Ebimod`](CategoricalSchurWeyl/Soergel/VmnObjects.lean#L439), [`Fbimod`](CategoricalSchurWeyl/Soergel/VmnObjects.lean#L446), [`τKL`](CategoricalSchurWeyl/Soergel/KLDatum.lean#L595), [`DKL`](CategoricalSchurWeyl/Soergel/KLDatum.lean#L603) |
| **the centralizer $`\mathrm{End}_{\mathcal{A}_{n+1}}(\mathcal{V})`$**: strongly equivariant endofunctors $`(G,\zeta)`$ (Definition 4.3: isomorphisms $`\zeta_i\colon E_iG\cong GE_i`$ compatible with the adjunctions, dots and crossings) and strongly equivariant natural transformations (Definition 4.4) | `StrEquivEnd D` for a datum `D`; here `D = DKL k n m`<br>[`StrEquivEnd`](CategoricalSchurWeyl/TwoRep/Data.lean#L104) (objects), [`Hom`](CategoricalSchurWeyl/TwoRep/Data.lean#L151) (morphisms) |
| its monoidal structure (Lemma 4.6), in the convention $`{}^{\mathrm{rev}}`$ | `G ⊗ H = G ⋙ H` (first `G`, then `H`)<br>[`instMonoidalCategory`](CategoricalSchurWeyl/TwoRep/Monoidal.lean#L252) |
| **the functor $`F`$, $`B\mapsto -\otimes_R B`$** | `ΦOrd k n m` (source `SoergelCat k m`), `ΦKL k n m` (source $`{}^{\varnothing}\mathcal{B}^{\varnothing}`$)<br>[`ΦOrd`](CategoricalSchurWeyl/Soergel/ClassicalTheorems.lean#L107), [`ΦKL`](CategoricalSchurWeyl/Soergel/KLDatum.lean#L606), [`Φ`](CategoricalSchurWeyl/Soergel/VmnFunctor.lean#L79) |

Three remarks that help in checking that these are the right objects.

* **The functor is literally $`-\otimes_R B`$.** [`Main.lemma_6_2`](CategoricalSchurWeyl/Main.lean#L543)
  states that $`F(B)`$ sends an object $`M`$ to $`M\otimes_R B`$ (written `M.obj ≫ B.obj`), a
  morphism $`f`$ to $`f\otimes\mathrm{id}_B`$, and that $`\zeta_i`$ is the associativity
  isomorphism $`E_i\otimes(M\otimes B)\cong(E_i\otimes M)\otimes B`$; [`Main.lemma_6_3`](CategoricalSchurWeyl/Main.lean#L552)
  states that $`F`$ sends $`f\colon B\to B'`$ to the transformation with components
  $`\mathrm{id}_M\otimes f`$. Both are true by definition. (`ΦOrd` is `ΦKL` applied to the same
  bimodule.)
* **The action is a 2-representation.** The definition of the centralizer only uses the data
  $`E_i`$, $`F_i`$, $`x_i`$, $`\tau_{ij}`$ and the adjunctions, exactly as in Definitions 4.3 and
  4.4 of the paper. That these data satisfy the relations of the 2-Kac–Moody algebra
  $`\mathcal{A}_{n+1}`$ (Theorem 5.2)
  is [`Main.theorem_5_2`](CategoricalSchurWeyl/Main.lean#L471); the 2-category
  $`\mathcal{A}_{n+1}`$ itself is [`Main.definition_4_1`](CategoricalSchurWeyl/Main.lean#L143).
* **Two models of the Soergel category.** The proofs work with the model $`\mathcal{B}={}^{\varnothing}\mathcal{B}^{\varnothing}`$
  ([`Bcat`](CategoricalSchurWeyl/Soergel/VmnFunctor.lean#L73)) of Section 3 of the
  paper. Over a field it has the same objects as the ordinary category of Soergel bimodules:
  [`Main.section_3_2_ordinary`](CategoricalSchurWeyl/Main.lean#L107).
  Theorem A for this model, over any integral domain `k`, is
  [`Main.theoremA_fullyFaithful`](CategoricalSchurWeyl/Main.lean#L667),
  [`Main.theoremA_linear`](CategoricalSchurWeyl/Main.lean#L688) and
  [`Main.theoremA_monoidal`](CategoricalSchurWeyl/Main.lean#L681).

Conventions that differ from the paper in presentation only (the reversed monoidal structure,
`0`-based indices, weights in $`\mathbb{Z}^{n+1}`$, one category $`\mathcal{V}`$ with weight subcategories instead of a
family of categories) are listed in the [README](README.md#conventions), together with the
statements that are formalized in an equivalent formulation rather than literally.

## 4. The graded version (Theorem 7.2)

> **Theorem 7.2.** For all $`m\geq 1`$ and $`n\geq 0`$, tensoring on the right gives a fully
> faithful monoidal functor
>
> ```math
> F\colon \mathcal{B}_m^{\mathrm{gr}}\longrightarrow \mathrm{End}^{\mathrm{gr}}_{\mathcal{A}_{n+1}}(\mathcal{V}_{m,n})^{\mathrm{rev}}
> ```
>
> commuting with shifts. If $`n\geq 1`$ and $`m\leq n+1`$, it is an equivalence.

**Formal statement.**
[`Main.theorem_7_2_ordinary_complete`](CategoricalSchurWeyl/Main.lean#L877)
(ordinary Soergel bimodules, `k` a field) and
[`Main.theorem_7_2_complete`](CategoricalSchurWeyl/Main.lean#L755)
(the model $`{}^{\varnothing}\mathcal{B}^{\varnothing}`$, `k` an integral domain).

| paper | Lean (the links lead to the definitions) |
|---|---|
| $`\mathcal{C}^{\mathrm{gr}}`$: the same objects, morphisms of degree $`0`$ | `Deg0 C`<br>[`Deg0`](CategoricalSchurWeyl/DoubleCentralizer/Graded.lean#L178) |
| graded strongly equivariant functors (Definition 7.1) and $`\mathrm{End}^{\mathrm{gr}}_{\mathcal{A}}(\mathcal{V})`$ | `StrEquivEnd.IsGraded`, `EndGr D`<br>[`IsGraded`](CategoricalSchurWeyl/DoubleCentralizer/Graded.lean#L266), [`EndGr`](CategoricalSchurWeyl/DoubleCentralizer/Graded.lean#L511) |
| the graded functor $`F`$ | `Φgr (τKL k n m)`<br>[`Φgr`](CategoricalSchurWeyl/Soergel/TheoremGradedMain.lean#L52) |
| "commuting with shifts" | Mathlib's `Functor.CommShift ℤ`: natural isomorphisms $`F(B\{t\})\cong F(B)\{t\}`$ compatible with $`\{0\}`$ and $`\{a+b\}`$<br>the last clauses of the statement |

## 5. Decategorification (Theorems 7.5 and 7.7) and the use of Abe's theorem

Let $`\mathcal{A}=\mathbb{Z}[v,v^{-1}]`$, $`H`$ the Hecke algebra of $`S_m`$ over
$`\mathcal{A}`$, and $`[\mathcal{C}]`$ the split Grothendieck group of
$`\mathcal{C}^{\mathrm{gr}}`$, an $`\mathcal{A}`$-module by $`v[M]=[M\{1\}]`$.

> **Theorem 7.5.** For all $`m\geq 1`$ and $`n\geq 0`$, there is a unique isomorphism of right
> $`H`$-modules
>
> ```math
> \Psi\colon[\mathcal{V}_{m,n}]\xrightarrow{\ \sim\ }V_{\mathcal{A}}^{\otimes m}
> ```
>
> sending $`[R_\mu]`$ to $`u_{t_\mu}`$ for every $`\mu`$. It identifies $`[\mathcal{V}_\mu]`$ with
> the weight space of weight $`\mu`$ and satisfies $`\Psi([E_iM])=e_i\Psi([M])`$,
> $`\Psi([F_iM])=f_i\Psi([M])`$.

Formal statement: [`Main.theorem_7_5`](CategoricalSchurWeyl/Main.lean#L1045).

> **Theorem 7.7.** Under the identification $`[\mathcal{B}_m]\cong H`$, the composite
>
> ```math
> H^{\mathrm{op}}\xrightarrow{\ [F]\ }[\mathrm{End}^{\mathrm{gr}}_{\mathcal{A}_{n+1}}(\mathcal{V}_{m,n})]\xrightarrow{\ \alpha\ }\mathrm{End}_{\dot{U}_{\mathcal{A}}}(V_{\mathcal{A}}^{\otimes m})
> ```
>
> is the right action $`\rho`$ of the Hecke algebra on tensor space. If $`n\geq 1`$ and
> $`m\leq n+1`$, all three maps are isomorphisms.

Formal statement: [`Main.theorem_7_7`](CategoricalSchurWeyl/Main.lean#L1081) (the
three maps are homomorphisms of $`\mathcal{A}`$-algebras, and isomorphisms of
$`\mathcal{A}`$-algebras in the stable range).

Lemma 7.4 is [`Main.lemma_7_4`](CategoricalSchurWeyl/Main.lean#L1011). The quantum
Schur–Weyl duality that is used (Proposition 7.6) is
[`Main.proposition_7_6`](CategoricalSchurWeyl/Main.lean#L1154), and
Corollary 7.8 is [`Main.corollary_7_8_1`](CategoricalSchurWeyl/Main.lean#L1173),
[`Main.corollary_7_8_2`](CategoricalSchurWeyl/Main.lean#L1185); these two do
not use Abe's theorem.

| paper | Lean (the links lead to the definitions) |
|---|---|
| the split Grothendieck group; $`[\mathcal{B}_m]`$, $`[{}^J\mathcal{B}^{\varnothing}]`$, $`[\mathcal{V}_{m,n}]`$ | `K0 C`; `KB k m`, `KSing k m J`, `KV k n m`<br>[`K0`](CategoricalSchurWeyl/Decat/K0.lean#L63), [`KB`](CategoricalSchurWeyl/Decat/Concrete.lean#L179), [`KSing`](CategoricalSchurWeyl/Decat/Concrete.lean#L185), [`KV`](CategoricalSchurWeyl/Decat/Concrete.lean#L214) |
| the $`\mathcal{A}`$-module structure $`v[M]=[M\{1\}]`$ | [`instModuleLaurent`](CategoricalSchurWeyl/Decat/Graded.lean#L353) |
| $`H`$, $`H_s`$, $`\underline{H}_s=H_s+v`$, $`\underline{H}_J`$ | `HA m`, `Hecke.gen`, `Hecke.Hbar`, `SW.HJ`<br>[`Hecke`](CategoricalSchurWeyl/SchurWeyl/Hecke.lean#L60), [`Hbar`](CategoricalSchurWeyl/SchurWeyl/Hecke.lean#L108), [`HJ`](CategoricalSchurWeyl/SchurWeyl/Parabolic.lean#L212) |
| $`V_{\mathcal{A}}^{\otimes m}`$, the action $`\rho`$ of $`H`$, and $`\mathrm{End}_{\dot{U}_{\mathcal{A}}}(V_{\mathcal{A}}^{\otimes m})`$ | `SW.Tensor`, `SW.rhoU`, `SW.udotCentralizer` (the endomorphisms commuting with the weight projections and all divided powers $`E_i^{(r)}`$, $`F_i^{(r)}`$)<br>[`Tensor`](CategoricalSchurWeyl/SchurWeyl/TensorSpace.lean#L48), [`rhoU`](CategoricalSchurWeyl/SchurWeyl/Hecke.lean#L606), [`udotCentralizer`](CategoricalSchurWeyl/SchurWeyl/TensorSpace.lean#L1023) |
| the properties of $`\Psi`$ in Theorem 7.5 | `IsPsi`<br>[`IsPsi`](CategoricalSchurWeyl/Decat/Thm74.lean#L207) |
| $`[\mathrm{End}^{\mathrm{gr}}]`$ as an $`\mathcal{A}`$-algebra, $`[F]`$, $`\alpha`$ | `EndGrK`, `FH`, `alphaAlg`<br>[`EndGrK`](CategoricalSchurWeyl/Decat/Thm77.lean#L52), [`FH`](CategoricalSchurWeyl/Decat/Thm77.lean#L88), [`alphaAlg`](CategoricalSchurWeyl/Decat/Thm77.lean#L120) |

### Where Abe's theorem is used

Section 7 of the paper uses the categorification theorem for Soergel bimodules in the form
proved by Abe (N. Abe, *A bimodule description of the Hecke category*, Compos. Math. 157 (2021)):
there is an isomorphism of $`\mathcal{A}`$-algebras

```math
\mathrm{ch}\colon[\mathcal{B}_m]\xrightarrow{\ \sim\ }H,\qquad \mathrm{ch}[B_s\{1\}]=\underline{H}_s=H_s+v\quad\text{for every simple reflection } s,
```

where $`B_s=R\otimes_{R^s}R`$. This theorem is **not** formalized. It is not an axiom either: it is
the proposition

* [`AbeCat`](CategoricalSchurWeyl/Decat/AbeCat.lean#L168) `k m`, "there exists
  [`AbeCatData`](CategoricalSchurWeyl/Decat/AbeCat.lean#L161)", i.e. an
  isomorphism $`\mathrm{ch}`$ as above and nothing else,

and it appears as the hypothesis `(hA : AbeCat k m)` of exactly three results:

* Lemma 7.4, [`Main.lemma_7_4`](CategoricalSchurWeyl/Main.lean#L1011);
* Theorem 7.5, [`Main.theorem_7_5`](CategoricalSchurWeyl/Main.lean#L1045);
* Theorem 7.7, [`Main.theorem_7_7`](CategoricalSchurWeyl/Main.lean#L1081)

(each of them is also stated with the same hypothesis for the ordinary category of Soergel
bimodules, [`AbeCatOrdinary`](CategoricalSchurWeyl/Decat/AbeCatOrdinary.lean#L44),
which is proved to be equivalent). So these three theorems read "if Abe's theorem holds for
$`S_m`$ over `k`, then …", and no other result of the paper depends on it: Theorem A, Theorem 7.2,
Proposition 7.6 and Corollary 7.8 have no such hypothesis. This is checked mechanically:
[`test/audit/AbeUsage.lean`](test/audit/AbeUsage.lean) lists the statements of `Main.lean` that
mention the hypothesis in any of its forms (output:
[`docs/verification/abe_usage.txt`](docs/verification/abe_usage.txt)): the three results above
and their variants for the ordinary category, equation (7.1) below (a statement about any such
$`\mathrm{ch}`$), and three equivalences between forms of the hypothesis. Moreover
[`test/audit/AbeCatSanity.lean`](test/audit/AbeCatSanity.lean) checks that `AbeCat` is exactly
the statement above. Such a $`\mathrm{ch}`$ is unique:
[`Main.abe_ch_unique`](CategoricalSchurWeyl/Main.lean#L929).

### Equation (7.1) is proved

The paper also uses the formula

```math
\mathrm{ch}(R\otimes_{R^J}R)=v^{-\ell(w_J)}\,\underline{H}_J\qquad\text{for every } J\subseteq S,\qquad\qquad(7.1)
```

which it quotes from N. Abe, *On one-sided singular Soergel bimodules*, J. Algebra 633 (2023).
In the formalization this formula is **not** an additional hypothesis: it is proved for every
$`\mathrm{ch}`$ as above.

* Statement: [`Main.eq_factA`](CategoricalSchurWeyl/Main.lean#L979).
* Proof: [`abe_ch_RJR_of_indep`](CategoricalSchurWeyl/Decat/AbeCat.lean#L321)
  (the algebraic argument) together with
  [`ksing_indep`](CategoricalSchurWeyl/Decat/SingIndep.lean#L133) (a lower bound
  for the rank of $`[{}^J\mathcal{B}^{\varnothing}]`$), combined in
  [`eq_factA`](CategoricalSchurWeyl/Decat/AbeCatMain.lean#L49).

Sketch of the argument, with $`X=\mathrm{ch}[R\otimes_{R^J}R]`$,
$`P_J=\sum_{w\in W_J}v^{-2\ell(w)}`$ and
$`c_J=\mathrm{ch}\circ(R\otimes_{R^J}-)\colon[{}^J\mathcal{B}^{\varnothing}]\to H`$:

1. $`c_J`$ is injective (Krull–Schmidt) and its image lies in $`\underline{H}_JH`$, a free
   $`\mathcal{A}`$-module whose rank is the number of cosets in $`W_J\backslash S_m`$.
2. $`X\cdot c_J(x)=P_J\,c_J(x)`$, because restriction after induction is multiplication by
   $`P_J`$; and $`X\cdot\underline{H}_s=(v+v^{-1})X`$ for $`s\in J`$, hence
   $`X\cdot\underline{H}_J=v^{\ell(w_J)}P_J\,X`$.
3. $`[{}^J\mathcal{B}^{\varnothing}]`$ contains as many classes that are linearly independent over
   $`\mathcal{A}`$ as there are cosets in $`W_J\backslash S_m`$ (the classes of the Bott–Samelson
   bimodules of reduced words of the minimal coset representatives, restricted to
   $`(R^J,R)`$-bimodules). Hence the image of $`c_J`$ has full rank in $`\underline{H}_JH`$, and
   $`X\cdot y=P_J\,y`$ for every $`y\in\underline{H}_JH`$.
4. For $`y=\underline{H}_J`$ this gives $`v^{\ell(w_J)}P_J\,X=P_J\,\underline{H}_J`$, and $`H`$ is
   torsion-free.

## 6. How to check everything yourself

**Without installing anything.** Every version of this repository is built from scratch by
GitHub Actions (workflow "Verify", see the Actions tab), which then runs the checks below; the
release page links to the successful run for the released commit.

**On your computer.** Install [elan](https://github.com/leanprover/elan) (the Lean version
manager; it downloads the right version of Lean automatically), then

```sh
git clone https://github.com/Nico56789/categorical-schur-weyl.git && cd categorical-schur-weyl
lake exe cache get      # downloads the compiled Mathlib (a few minutes)
scripts/verify.sh       # builds the library and runs all checks (15–30 minutes)
```

The script ends with `ALL CHECKS PASSED`. It does the following.

1. `lake build` compiles every file of the library; Lean's kernel checks every proof. An
   incorrect proof does not compile.
2. It checks that the sources contain no `sorry`, no `axiom` declaration and no `native_decide`.
3. It runs [`test/Axioms.lean`](test/Axioms.lean), which asks Lean, for every result of
   `Main.lean`, which axioms its proof depends on (`#print axioms`), and checks that the answer
   is always a subset of `propext`, `Classical.choice`, `Quot.sound`. These are the three
   standard axioms of Lean and Mathlib (propositional extensionality, the axiom of choice,
   quotients); they are what "classical mathematics" means in Lean. An unproved statement would
   show up here as the axiom `sorryAx`. The output is saved in
   [`docs/verification/axioms.txt`](docs/verification/axioms.txt).
4. It compiles the tests of [`test/audit/`](test/audit): sanity checks that the objects of the
   main statements are not degenerate, the content of the hypothesis `AbeCat`, and the list of
   results that use it.

**What the verification does not cover.** Lean guarantees that the formal statements are proved.
That the formal statements faithfully express the theorems of the paper is a matter of reading
the definitions; Sections 3–5 above are meant to make that reading possible, and the
[README](README.md#formulations-that-differ-from-the-paper) lists the places where the formal
statement is an equivalent formulation rather than a literal transcription.

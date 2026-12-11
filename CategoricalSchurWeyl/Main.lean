/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.Lift
public import CategoricalSchurWeyl.TwoKM.DiagBridge
public import CategoricalSchurWeyl.TwoKM.LiftBicat5
public import CategoricalSchurWeyl.TwoKM.LiftBicatOp
public import CategoricalSchurWeyl.Soergel.Thm52SBim
public import CategoricalSchurWeyl.Soergel.MainTheorems
public import CategoricalSchurWeyl.Soergel.MainTheorems2
public import CategoricalSchurWeyl.Soergel.Generation
public import CategoricalSchurWeyl.Soergel.Thm69
public import CategoricalSchurWeyl.Soergel.ClassicalMain
public import CategoricalSchurWeyl.Soergel.TheoremGradedShift2Main
public import CategoricalSchurWeyl.Decat.Thm7Final
public import CategoricalSchurWeyl.Decat.Thm77Final
public import CategoricalSchurWeyl.SchurWeyl.Duality
public import CategoricalSchurWeyl.Soergel.Thm52Post
public import CategoricalSchurWeyl.Soergel.Thm52Img2Main
public import CategoricalSchurWeyl.Soergel.FidelityOrdinary
public import CategoricalSchurWeyl.Soergel.FidelityVmn
public import CategoricalSchurWeyl.Soergel.FidelityLiftB
public import CategoricalSchurWeyl.Soergel.FidelityAbe
public import CategoricalSchurWeyl.Decat.AbeCatMain

/-!
# Table of contents: the results of the paper, with the paper's final numbering

This file restates, in the order of the paper and with its **final numbering** (LaTeX labels of
the paper's source in parentheses), the results of the formalization of J. C. Arias,
N. Libedinsky, *A categorical Schur–Weyl duality*.  Every declaration below (namespace
`CatSW.Main`) is a one-line alias of a declaration proved elsewhere in the library, whose name is
given in the docstring; the statement is copied verbatim.  `test/Axioms.lean` prints the axioms
of every declaration of this file (only `propext`, `Classical.choice`, `Quot.sound`;
`docs/verification/axioms.txt`).

This is the only place with paper-numbered names: some internal names (`Vmn.lemma_7_3`,
`Vmn.theorem_7_4`, `Vmn.theorem_7_6`, `Decat/Thm73.lean`, …) follow an earlier, off-by-one
numbering of Section 7 (7.3–7.7 for the final 7.4–7.8).

Notation (see `README.md` and `docs/DESIGN.md` for the conventions):
* `Bcat k m` is `𝓑_m = ^∅𝓑^∅` (singular Soergel bimodules with trivial parabolics; the simple
  reflections are `0`-indexed: `Fin (m - 1)`), `SoergelCat k m` is the ordinary category of Soergel
  bimodules (graded summands of finite sums of shifts of Bott–Samelson bimodules), and
  `Vcat k n m` is `𝒱_{m,n}`;
* `DKL k n m : KMData k (Fin n) (Wt n) (Vcat k n m)` is the Khovanov–Lauda datum of §5.2
  (`sec:KL-action`), and `ΦKL k n m : Bcat k m ⥤ StrEquivEnd (DKL k n m)` is the functor `F`;
* the monoidal structure of `StrEquivEnd D` is `G ⊗ H = G ⋙ H`, i.e. the paper's
  `End_𝒜(𝒱)^rev`;
* `Deg0 C` is the paper's `C^gr` (same objects, degree-zero morphisms), `EndGr D` is
  `End^gr_𝒜(𝒱)`, and `Φgr (τKL k n m) : Deg0 (Bcat k m) ⥤ EndGr (DKL k n m)` is the graded
  functor of Theorem 7.2;
* `KB k m = [𝓑_m]`, `KV k n m = [𝒱_{m,n}]` are split Grothendieck groups of the degree-zero
  categories, `LA = 𝒜 = ℤ[v, v⁻¹]`, `HA m` is the Hecke algebra `H` over `𝒜`.

Hypotheses on the base ring: the paper works over a field `𝕜`.  Sections 4–6 and Theorem 7.2 are
formalized for `k` a commutative domain (`[CommRing k] [IsDomain k]`); the identification of
`^∅𝓑^∅` with ordinary Soergel bimodules and Section 7.2–7.4 assume `[Field k]`.  Over a domain
that is not a field the class of singular Soergel bimodules of the project need not be closed
under graded summands, so the domain versions are statements about the categories defined by the
same recipe, not about their Karoubian completions (see `README.md`, Conventions).

**The only external hypothesis** is `Vmn.AbeCat k m`: Abe's categorification theorem, i.e. the
existence of an isomorphism of `𝒜`-algebras `ch : [𝓑_m] ≅ H` with `ch [B_s{1}] = \underline H_s`
for every simple reflection `s`.  It is used only in Lemma 7.4, Theorem 7.5 and Theorem 7.7.
Equation (7.1) (`eq:factA`), `ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J`, which the paper
quotes from [AbeOneSided], is **proved** from that hypothesis (`eq_factA`; the statement
`Vmn.AbeFull`, which includes eq. (7.1), is therefore equivalent to `AbeCat`: `abeFull_iff_abeCat`).
`AbeCat` is equivalent (`abeCatOrdinary_iff`) to the same hypothesis stated for the ordinary
category of Soergel bimodules (`Vmn.AbeCatOrdinary k m`), and the three results are also stated
with that hypothesis (`lemma_7_4_ordinaryHyp`, `theorem_7_5_ordinaryHyp`,
`theorem_7_7_ordinaryHyp`).
-/

@[expose] public section

namespace CatSW

namespace Main

open CategoryTheory MonoidalCategory

universe w u v u' u₁ v₁ w₁

/-! ## Section 3: singular Soergel bimodules

* §3.2 (`sec:singSoergel`): the categories `^J𝓑^K` are `SBim k m J K` (full subcategory
  `IsSingSoergel k m J K` of graded bimodules), Bott–Samelson bimodules `BS k e` (eq. (3.1)
  `eq:BS`), and Remark 3.1 (`rem:classical-BS`) is `CatSW.classicalExprIso`.
* "`^∅𝓑^∅` is the usual category of Soergel bimodules" (main.tex l. 749): `section_3_2_ordinary`
  below. -/

section Section3

variable {k : Type u} [Field k] {m : ℕ}

/-- **§3.2 (`sec:singSoergel`, main.tex l. 749): `^∅𝓑^∅` is the usual category of Soergel
bimodules** ("By [W] (and the proof of Lemma 7.4 over any field)").  For `k` a field, a graded
`(R, R)`-bimodule is an ordinary Soergel bimodule (`IsSoergel`: a graded direct summand of a finite
direct sum of shifts of Bott–Samelson bimodules `R ⊗_{R^{s_1}} ⋯ ⊗_{R^{s_r}} R`) iff it lies in
`^∅𝓑^∅` (`IsSingSoergel k m ∅ ∅`).  Original: `CatSW.isSoergel_iff_isSingSoergel`.  Hypotheses:
`k` a field.  The categories themselves are identified by the monoidal isomorphism of categories
`CatSW.soergelEquivBcat k m : SoergelCat k m ≌ Bcat k m`. -/
theorem section_3_2_ordinary (M : RR k m ⟶ RR k m) :
    IsSoergel k m M ↔ IsSingSoergel k m ∅ ∅ M :=
  isSoergel_iff_isSingSoergel M

/-- The key input of `section_3_2_ordinary` (original: `CatSW.RJR_isGradedSummand_classical`):
over any commutative domain, `R ⊗_{R^J} R` is a graded summand of a shifted classical
Bott–Samelson bimodule (Frobenius retraction along a Demazure word). -/
theorem section_3_2_RJR {k : Type u} [CommRing k] [IsDomain k] (J : Set (Fin (m - 1))) :
    ∃ (w : List (Fin (m - 1))) (t : ℤ),
      GrBimod.IsGradedSummand (stepBimod k m ∅ J ≫ stepBimod k m J ∅)
        ((classicalBSList k m w).shift t) :=
  RJR_isGradedSummand_classical J

end Section3

/-! ## Section 4: the 2-Kac–Moody algebra and its 2-representations

* Definition 4.2 (`defi2rep`): `KMData` (data (R1)–(R3)), `KMData.IsTwoRep` (relations (R3),
  (R4)) and `KMData.IsIntegrableTwoRep` (in addition: (R1) `𝒱 = ⨁ 𝒱_λ`, biadjointness in (R2),
  local nilpotency).
* Definition 4.3 (`DefStrEqFun`): `StrEquivEnd D` (strongly equivariant endofunctors; (E1) is
  `isIso_mate`, (E2) `dot`, (E3) `cross`).  Definition 4.4 (`stent`): `StrEquivEnd.Hom`;
  Remark 4.5: `StrEquivEnd.Hom.comm'`.
* Equation (4.1) (`bigdrawing`): `StrEquivEnd.diag_compat`. -/

section Def41

variable (k : Type w) [CommRing k] (n : ℕ) (Λ : Type u) [AddCommGroup Λ] (α : Fin n → Λ)
  (pairing : Λ → Fin n → ℤ)

/-- **Definition 4.1** (`2KM-alg`; original: `CatSW.TwoKM`, bicategory instance
`CatSW.TwoKM.bicategory`): the 2-Kac–Moody algebra `𝒜_{n+1}`, a `k`-linear bicategory with
objects the weights `λ : Λ`, `1`-morphisms generated by `E_i 1_λ`, `F_i 1_λ`, `2`-morphisms
generated by dots, crossings, cups, caps and the components of the inverses of `σ_ij`, `ρ_{i,λ}`,
modulo the relations of Definition 4.1.  For `𝒱_{m,n}` the weight lattice is `Λ = ℤ^{n+1}`
(`Vmn.Wt n`), see `README.md`, Conventions. -/
abbrev definition_4_1 : Type u := TwoKM k n Λ α pairing

example : Bicategory (definition_4_1 k n Λ α pairing) := inferInstance

end Def41

section Lift

open Bicategory

variable {k : Type w} [CommRing k] {n : ℕ} {Λ : Type u} [AddCommGroup Λ] {α : Fin n → Λ}
  {pairing : Λ → Fin n → ℤ} {V : Type u'} [Category.{v} V] [Preadditive V] [Linear k V]
  {D : KMData k (Fin n) Λ V}

/-- **Definition 4.2 ⟹ 2-functor** (original: `CatSW.TwoKM.lift`): a datum satisfying the
relations of Definition 4.2 (`defi2rep`) defines a pseudofunctor `𝒜_{n+1} → 𝔆𝔞𝔱`,
`λ ↦ 𝒱_λ`.  Hypothesis: `hD : D.IsTwoRep α pairing`. -/
noncomputable abbrev twoKM_lift (hD : D.IsTwoRep α pairing) :
    TwoKM k n Λ α pairing ⥤ᵖ Cat.{v, u'} :=
  TwoKM.lift hD

/-- **Diagrams = images of 2-morphisms of `𝒜_{n+1}`** (original: `CatSW.TwoKM.diag_iff_exists_hom₂`,
file `TwoKM/DiagBridge.lean`).  The class `Diag D pairing (TwoKM.noCentral D)` used throughout the proof
(the "diagrams" of eq. (4.1) and Section 6) consists exactly of the families of components of
`(lift hD).map₂ η` for the 2-morphisms `η : f ⟶ g` of Definition 4.1.  Hypotheses: (R3), (R4)
(`hD`) and the orthogonality part of (R1) (`horth`). -/
theorem definition_4_1_diag_iff (hD : D.IsTwoRep α pairing) (horth : D.WtOrthogonal)
    {a b : TwoKM k n Λ α pairing} (f g : a ⟶ b)
    (φ : WtFamily D (TwoKM.weight a) (TwoKM.word f) (TwoKM.word g)) :
    Diag D pairing (TwoKM.noCentral D) (TwoKM.weight a) (TwoKM.word f) (TwoKM.word g) φ ↔
      ∃ η : f ⟶ g, ∀ (M : V) (hM : D.wt (TwoKM.weight a) M),
        (((TwoKM.lift hD).map₂ η).toNatTrans.app ⟨M, hM⟩).hom = φ M hM :=
  TwoKM.diag_iff_exists_hom₂ hD horth f g φ

end Lift

section Lemma46

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type u} [AddCommGroup Λ] {V : Type u'}
  [Category.{v} V] [Preadditive V] [Linear k V]

/-- **Lemma 4.6** (`lem:monoidal-end`; original: the instance
`CatSW.StrEquivEnd.instMonoidalCategory`, `TwoRep/Monoidal.lean`): the category
`End_𝒜(𝒱) = StrEquivEnd D` of strongly equivariant endofunctors is a monoidal category under
composition of functors.  Convention: `(G ⊗ H).G = G.G ⋙ H.G` ("first `G`"), i.e. the paper's
`End_𝒜(𝒱)^rev`; its associator and unitors have identity components (strictness:
`StrEquivEnd.associator_hom_nat_app` etc.).  No hypothesis on the datum `D` beyond the data. -/
noncomputable abbrev lemma_4_6 (D : KMData k I Λ V) : MonoidalCategory (StrEquivEnd D) :=
  inferInstance

end Lemma46

/-! ## Section 5: the 2-representation `𝕍_{m,n}`

* §5.1 (`sec:Vmn`): weak compositions `WeakComp n m`, `L μ`, the bimodules `E_i(μ)`, `F_i(μ)`
  (`Vmn.Ebimod`, `Vmn.Fbimod`), the category `Vcat k n m = 𝒱_{m,n}` (a full subcategory of
  graded `(R_{m,n}, R)`-bimodules, `R_{m,n} = ∏_μ R^{L(μ)}`), and its description as
  `⨁_μ ^{L(μ)}𝓑^∅` (`section_5_1_vcatEquivPi` below).
* Proposition 5.1 (`prop:distinguished-bases`): `WeakComp.E_exists_sum_right`,
  `E_sum_eq_zero_right`, `E_exists_sum_left`, … (`Soergel/WeakComp.lean`, `Soergel/Freeness.lean`).
* §5.2 (`sec:KL-action`): `Vmn.xGlobal`, `Vmn.tauGlobal`, `Vmn.cupGlobal`, `Vmn.capGlobal`, the
  datum `DKL k n m` (the action on `𝒱_{m,n}`), and the assignments `Thm52.G k n m` into `𝒮Bim_0`
  (`Soergel/Thm52Data.lean`).
* Theorem 5.2 (`thm:KL-2rep`): first sentence `VV`, `theorem_5_2_twoFunctor`; second sentence
  `theorem_5_2` (integrability) and `theorem_5_2_postcomposition` (the link between the two). -/

section Section51

open Vmn

variable (k : Type u) [CommRing k] (n m : ℕ)

/-- **§5.1 (`sec:Vmn`, main.tex l. 1866–1872): `𝒱_{m,n} ≅ ⨁_{μ ∈ WC_{n+1}(m)} ^{L(μ)}𝓑^∅`**
(original: `CatSW.Vmn.vcatEquivPi`, `Soergel/FidelityVmn.lean`).  The category `Vcat k n m`
(defined as a full subcategory of graded `(R_{m,n}, R)`-bimodules) is equivalent to the product
category `Vmn.PiSBim k n m = ∀ μ, SBim k m (L μ) ∅` (finite index set, so this is the direct sum
of the additive categories; preadditive and `k`-linear structures componentwise,
`CatSW.piPreadditive`, `CatSW.piLinear`).  Functor `M ↦ (e_μ M)_μ` (`piecesV`), inverse
`(N_μ) ↦ ⨁_μ inflate_μ N_μ` (`sumInflateV`); unit and counit of degree `0`
(`vcatEquivPi_unitIso_app_isHomogeneous`, `vcatEquivPi_counitIso_app_isHomogeneous`).
Hypothesis: `k` a commutative ring. -/
noncomputable abbrev section_5_1_vcatEquivPi : Vcat k n m ≌ PiSBim k n m :=
  Vmn.vcatEquivPi

/-- **§5.1, `k`-linearity of `𝒱_{m,n} ≅ ⨁_μ ^{L(μ)}𝓑^∅`** (original:
`CatSW.Vmn.vcatEquivPi_linear`): both functors of `section_5_1_vcatEquivPi` are additive and
`k`-linear. -/
theorem section_5_1_vcatEquivPi_linear :
    (vcatEquivPi (k := k) (n := n) (m := m)).functor.Additive ∧
      (vcatEquivPi (k := k) (n := n) (m := m)).functor.Linear k ∧
      (vcatEquivPi (k := k) (n := n) (m := m)).inverse.Additive ∧
      (vcatEquivPi (k := k) (n := n) (m := m)).inverse.Linear k :=
  Vmn.vcatEquivPi_linear

/-- **§5.1, graded version: `𝒱_{m,n}^{gr} ≅ ⨁_μ (^{L(μ)}𝓑^∅)^{gr}`** (original:
`CatSW.Vmn.deg0VcatEquivPi`): the equivalence `section_5_1_vcatEquivPi` restricts to the
categories with the same objects and degree-`0` morphisms (`Deg0`), since all its structure maps
have degree `0`.  Hypothesis: `k` a commutative ring. -/
noncomputable abbrev section_5_1_deg0VcatEquivPi :
    Deg0 (Vcat k n m) ≌ ∀ μ : WeakComp n m, Deg0 (SBim k m (WeakComp.L μ) ∅) :=
  Vmn.deg0VcatEquivPi

variable {k n m} [IsDomain k] in
/-- **§5.1–5.2: the weight spaces are the summands** (original:
`CatSW.Vmn.wt_ofComp_iff_supported`): an object `M` of `𝒱_{m,n}` lies in the weight space
`𝒱_{μ}` of the 2-representation datum (`(D τ).wt (ofComp μ)`, for any family of crossings `τ`,
in particular `τKL`) iff its image `(e_ν M)_ν` under `section_5_1_vcatEquivPi` is supported at
`μ`.  Hypothesis: `k` a commutative domain. -/
theorem section_5_1_wt_iff_supported
    (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)
    (M : Vcat k n m) (μ : WeakComp n m) :
    (D τ).wt (ofComp μ) M ↔
      ∀ ν, ν ≠ μ → Limits.IsZero ((vcatEquivPi (k := k) (n := n) (m := m)).functor.obj M ν) :=
  Vmn.wt_ofComp_iff_supported τ M μ

end Section51

section Universal

open Bicategory TwoKM

variable {k : Type w} [CommRing k] {n : ℕ} {Λ : Type u} [AddCommGroup Λ] {α : Fin n → Λ}
  {pairing : Λ → Fin n → ℤ} {B : Type u₁} [Bicategory.{w₁, v₁} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LinearBicategory k B]

/-- **Universal property of `𝒜_{n+1}`** (Definition 4.1 as a presentation; original:
`CatSW.TwoKM.KLData.liftB`, `TwoKM/LiftBicat5.lean`): Khovanov–Lauda data `G` (objects,
generating 1-morphisms `E_i 1_λ`, `F_i 1_λ` and generating 2-morphisms) in an arbitrary
`k`-linear bicategory `𝔅`, satisfying the relations of Definition 4.1 (`hG : G.IsKL`, one field
per relation), define a pseudofunctor `𝒜_{n+1} ⥤ᵖ 𝔅` which is `k`-linear on 2-morphisms
(`liftBMap₂Linear`) and lands in every locally full sub-bicategory containing the images of the
`E_i`, `F_i` (`liftB_map_mem`).  This is the tool for the first sentence of Theorem 5.2.
Only existence is formalized: the uniqueness part of the universal property is not stated. -/
noncomputable abbrev theorem_5_2_universal {G : TwoKM.KLData α pairing B} (hG : G.IsKL) :
    TwoKM k n Λ α pairing ⥤ᵖ B :=
  TwoKM.KLData.liftB (k := k) hG

/-- **Universal property of `𝒜_{n+1}`: the lift extends the data** (Definition 4.1, `2KM-alg`;
original: `CatSW.TwoKM.KLData.liftB_extends`, `Soergel/FidelityLiftB.lean`).  For Khovanov–Lauda
data `G` in a `k`-linear bicategory `𝔅` satisfying the relations (`hG : G.IsKL`), the
pseudofunctor `liftB hG = theorem_5_2_universal hG` sends `λ ↦ G.X λ`, `E_i 1_λ ↦ G.E i`,
`F_i 1_λ ↦ G.F i`, has identity `mapId`, sends each generating 2-morphism (dot, crossing, cup,
cap and the generators `σInv`, `ρInv`, `ρInvPos`, `ρInvNeg` of the inversion relations) to the
corresponding datum of `G` conjugated by the structure isomorphisms `mapComp`/`mapId` (which are
`eqToHom`s), and is `k`-linear on 2-morphisms.  Uniqueness (any pseudofunctor with these values
agrees with `liftB hG`) is **not** formalized. -/
theorem theorem_5_2_universal_extends {G : TwoKM.KLData α pairing B} (hG : G.IsKL) :
    (∀ a : TwoKM k n Λ α pairing, (KLData.liftB hG).obj a = G.X (weight a)) ∧
    (∀ (i : Fin n) (a b : TwoKM k n Λ α pairing) (h : weight a + α i = weight b),
      (KLData.liftB hG).map (TwoKM.E i a b h) = G.E i (weight a) (weight b) h) ∧
    (∀ (i : Fin n) (a b : TwoKM k n Λ α pairing) (h : weight a - α i = weight b),
      (KLData.liftB hG).map (TwoKM.F i a b h) =
        G.F i (weight a) (weight b) ((sub_eq_add_neg _ _).symm.trans h)) ∧
    (∀ a : TwoKM k n Λ α pairing, ((KLData.liftB hG).mapId a).hom = 𝟙 _) ∧
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (h : weight a + α i = weight b),
      (KLData.liftB hG).map₂ (TwoKM.x i h) = G.x i h) ∧
    (∀ {a b b' c : TwoKM k n Λ α pairing} (i j : Fin n) (h₁ : weight a + α j = weight b)
      (h₂ : weight b + α i = weight c) (h₃ : weight a + α i = weight b')
      (h₄ : weight b' + α j = weight c),
      (KLData.liftB hG).map₂ (TwoKM.τ i j h₁ h₂ h₃ h₄) =
        ((KLData.liftB hG).mapComp _ _).hom ≫ G.τ i j h₁ h₂ h₃ h₄ ≫
          ((KLData.liftB hG).mapComp _ _).inv) ∧
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (h₁ : weight a + α i = weight b)
      (h₂ : weight b - α i = weight a),
      (KLData.liftB hG).map₂ (TwoKM.η i h₁ h₂) =
        ((KLData.liftB hG).mapId a).hom ≫ G.η i h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
          ((KLData.liftB hG).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).inv) ∧
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (h₁ : weight a - α i = weight b)
      (h₂ : weight b + α i = weight a),
      (KLData.liftB hG).map₂ (TwoKM.ε i h₁ h₂) =
        ((KLData.liftB hG).mapComp _ _).hom ≫ G.ε i ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
          ((KLData.liftB hG).mapId a).inv) ∧
    (∀ {a b b' c : TwoKM k n Λ α pairing} (i j : Fin n) (hij : i ≠ j)
      (h₁ : weight a + α j = weight b) (h₂ : weight b - α i = weight c)
      (h₃ : weight a - α i = weight b') (h₄ : weight b' + α j = weight c),
      (KLData.liftB hG).map₂ (TwoKM.σInv i j hij h₁ h₂ h₃ h₄) =
        ((KLData.liftB hG).mapComp _ _).hom ≫
          G.σInv i j hij h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
            ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫ ((KLData.liftB hG).mapComp _ _).inv) ∧
    (∀ {a b b' : TwoKM k n Λ α pairing} (i : Fin n) (h₁ : weight a + α i = weight b)
      (h₂ : weight b - α i = weight a) (h₃ : weight a - α i = weight b')
      (h₄ : weight b' + α i = weight a),
      (KLData.liftB hG).map₂ (TwoKM.ρInv i h₁ h₂ h₃ h₄) =
        ((KLData.liftB hG).mapComp _ _).hom ≫
          G.ρInv i h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
            ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫ ((KLData.liftB hG).mapComp _ _).inv) ∧
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (m : ℕ) (hm : m < (pairing (weight a) i).toNat)
      (h₁ : weight a - α i = weight b) (h₂ : weight b + α i = weight a),
      (KLData.liftB hG).map₂ (TwoKM.ρInvPos i m hm h₁ h₂) =
        ((KLData.liftB hG).mapId a).hom ≫
          G.ρInvPos i m hm ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
            ((KLData.liftB hG).mapComp (TwoKM.F i a b h₁) (TwoKM.E i b a h₂)).inv) ∧
    (∀ {a b : TwoKM k n Λ α pairing} (i : Fin n) (m : ℕ)
      (hm : m < (-pairing (weight a) i).toNat)
      (h₁ : weight a + α i = weight b) (h₂ : weight b - α i = weight a),
      (KLData.liftB hG).map₂ (TwoKM.ρInvNeg i m hm h₁ h₂) =
        ((KLData.liftB hG).mapComp _ _).hom ≫
          G.ρInvNeg i m hm h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
            ((KLData.liftB hG).mapId a).inv) ∧
    (∀ {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b} (η θ : f ⟶ g),
      (KLData.liftB hG).map₂ (η + θ) = (KLData.liftB hG).map₂ η + (KLData.liftB hG).map₂ θ) ∧
    (∀ {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b} (r : k) (η : f ⟶ g),
      (KLData.liftB hG).map₂ (r • η) = r • (KLData.liftB hG).map₂ η) :=
  TwoKM.KLData.liftB_extends hG

end Universal

section SBimZero

variable (k : Type u) [CommRing k] (m : ℕ)

/-- **The bicategory `𝒮Bim_0`** (§3.2 and §5.2, main.tex l. 749–765 and 2049–2056; original:
`CatSW.SBimZero k m`, `Soergel/Thm52SBim.lean`): objects `J ⊆ S` and a zero object (`none`),
1-morphisms the singular Soergel bimodules (and zero bimodules to/from `0`), 2-morphisms all
bimodule maps of all degrees; a locally full sub-bicategory of graded bimodules, with `k`-linear
hom-categories.  The paper's convention (a 1-morphism `K → J` is an `(R^J, R^K)`-bimodule) makes
the paper's `𝒮Bim_0` the 1-cell opposite `(SBimZero k m)ᵒᵖ`, which is again `k`-linear
(`TwoKM/LiftBicatOp.lean`).  Modelling choice: the adjoined object `0` is the zero algebra; the
1-morphisms to/from `0` are zero bimodules, unique up to unique isomorphism.  `𝒮Bim_0` is not
strictified (it is the bicategory of bimodules with the tensor product). -/
abbrev sBimZero : Type := SBimZero k m

noncomputable example : Bicategory (sBimZero k m) := inferInstance

end SBimZero

section Thm52

open Vmn TwoKM Bicategory
open Thm52 (G ξ Pwo cw Θ Θo Ob Qo decompO concO_of_wt)

variable (k : Type u) [CommRing k] [IsDomain k] (n m : ℕ)

/-- **Theorem 5.2, first sentence: the 2-functor `𝕍_{m,n}`** (`thm:KL-2rep`, main.tex
l. 2104–2105, with the assignments of §5.2, l. 2047–2100; original: `CatSW.Thm52.VV`,
`Soergel/Thm52Main.lean`): "the above assignments define a 2-functor
`𝕍_{m,n} : 𝒜_{n+1} → 𝒮Bim_0`".  Formally a pseudofunctor
`TwoKM k n (Wt n) α pairing ⥤ᵖ (SBimZero k m)ᵒᵖ`, obtained from the universal property
(`theorem_5_2_universal`) applied to the assignments `Thm52.G k n m` and their relations
(`Thm52.G_isKL`, every relation of Definition 4.1 at every weight).  Hypothesis: `k` a
commutative domain.  Modelling choices: weights in `Λ = ℤ^{n+1}` (`Wt n`); the adjoined object
`0` of `𝒮Bim_0` is the zero algebra (the image of every weight outside the support); `𝒮Bim_0`
is the non-strict bicategory of bimodules, so `𝕍_{m,n}` is a pseudofunctor whose `mapId` are
identities and whose `mapComp` are `eqToIso`s (the paper's strict 2-functor into a
strictification, up to coherence). -/
noncomputable abbrev VV : TwoKM k n (Wt n) Vmn.α Vmn.pairing ⥤ᵖ (SBimZero k m)ᵒᵖ :=
  Thm52.VV k n m

variable {k n m} in
/-- **Theorem 5.2, first sentence, values** (`thm:KL-2rep`; original:
`CatSW.Thm52.theorem_5_2_twoFunctor`): the pseudofunctor `𝕍_{m,n} = VV k n m` takes the values
of the assignments `G k n m` of §5.2: on objects (`R^{L(μ)}` at `λ = ofComp μ`, the zero
algebra otherwise), on `E_i 1_λ`, `F_i 1_λ` (the bimodules `1_{μ'}𝕍(E_i)1_μ`, degree-0
isomorphic to `E_i(μ){μ_{i+1}-1}`, resp. `F_i`, `Thm52.Θo_Eo`, `Vmn.VW_E_iso`), identity
`mapId`, on the dot, crossing, cup, cap (multiplication by `ξ_i`, the Khovanov–Lauda formulas,
unit and counit: `Thm52.G_x_spec`, `G_τ_spec`, `G_η_spec`, `G_ε_spec`) and on the generators of
the inversion relations (the entries of the two-sided inverses), up to the structure isomorphisms
`mapComp`/`mapId`; and it is `k`-linear on 2-morphisms.  Hypothesis: `k` a commutative domain. -/
theorem theorem_5_2_twoFunctor :
      (∀ a, (Thm52.VV k n m).obj a = (G k n m).X (weight a)) ∧
      (∀ (i : Fin n) (a b) (h : weight a + Vmn.α i = weight b),
        (Thm52.VV k n m).map (TwoKM.E i a b h) = (G k n m).E i (weight a) (weight b) h) ∧
      (∀ (i : Fin n) (a b) (h : weight a - Vmn.α i = weight b),
        (Thm52.VV k n m).map (TwoKM.F i a b h) =
          (G k n m).F i (weight a) (weight b) ((sub_eq_add_neg _ _).symm.trans h)) ∧
      (∀ (a : TwoKM k n (Wt n) Vmn.α Vmn.pairing), ((Thm52.VV k n m).mapId a).hom = 𝟙 _) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h : weight a + Vmn.α i = weight b),
          (Thm52.VV k n m).map₂ (TwoKM.x i h) = (G k n m).x i h) ∧
      (∀ (i j : Fin n) (a b b' c : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a + Vmn.α j = weight b) (h₂ : weight b + Vmn.α i = weight c)
        (h₃ : weight a + Vmn.α i = weight b') (h₄ : weight b' + Vmn.α j = weight c),
        (Thm52.VV k n m).map₂ (TwoKM.τ i j h₁ h₂ h₃ h₄) =
          ((Thm52.VV k n m).mapComp (TwoKM.E j a b h₁) (TwoKM.E i b c h₂)).hom ≫
            (G k n m).τ i j h₁ h₂ h₃ h₄ ≫
              ((Thm52.VV k n m).mapComp (TwoKM.E i a b' h₃) (TwoKM.E j b' c h₄)).inv) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a + Vmn.α i = weight b) (h₂ : weight b - Vmn.α i = weight a),
        (Thm52.VV k n m).map₂ (TwoKM.η i h₁ h₂) = ((Thm52.VV k n m).mapId a).hom ≫
          (G k n m).η i h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
            ((Thm52.VV k n m).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).inv) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a - Vmn.α i = weight b) (h₂ : weight b + Vmn.α i = weight a),
        (Thm52.VV k n m).map₂ (TwoKM.ε i h₁ h₂) =
          ((Thm52.VV k n m).mapComp (TwoKM.F i a b h₁) (TwoKM.E i b a h₂)).hom ≫
            (G k n m).ε i ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
              ((Thm52.VV k n m).mapId a).inv) ∧
      (∀ (i j : Fin n) (hij : i ≠ j) (a b b' c : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a + Vmn.α j = weight b) (h₂ : weight b - Vmn.α i = weight c)
        (h₃ : weight a - Vmn.α i = weight b') (h₄ : weight b' + Vmn.α j = weight c),
        (Thm52.VV k n m).map₂ (TwoKM.σInv i j hij h₁ h₂ h₃ h₄) =
          ((Thm52.VV k n m).mapComp (TwoKM.E j a b h₁) (TwoKM.F i b c h₂)).hom ≫
          (G k n m).σInv i j hij h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
            ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫
              ((Thm52.VV k n m).mapComp (TwoKM.F i a b' h₃) (TwoKM.E j b' c h₄)).inv) ∧
      (∀ (i : Fin n) (a b b' : TwoKM k n (Wt n) Vmn.α Vmn.pairing)
        (h₁ : weight a + Vmn.α i = weight b) (h₂ : weight b - Vmn.α i = weight a)
        (h₃ : weight a - Vmn.α i = weight b') (h₄ : weight b' + Vmn.α i = weight a),
        (Thm52.VV k n m).map₂ (TwoKM.ρInv i h₁ h₂ h₃ h₄) =
          ((Thm52.VV k n m).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).hom ≫
          (G k n m).ρInv i h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
            ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫
              ((Thm52.VV k n m).mapComp (TwoKM.F i a b' h₃) (TwoKM.E i b' a h₄)).inv) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing) (mm : ℕ)
        (hm : mm < (Vmn.pairing (weight a) i).toNat)
        (h₁ : weight a - Vmn.α i = weight b) (h₂ : weight b + Vmn.α i = weight a),
        (Thm52.VV k n m).map₂ (TwoKM.ρInvPos i mm hm h₁ h₂) = ((Thm52.VV k n m).mapId a).hom ≫
          (G k n m).ρInvPos i mm hm ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
            ((Thm52.VV k n m).mapComp (TwoKM.F i a b h₁) (TwoKM.E i b a h₂)).inv) ∧
      (∀ (i : Fin n) (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing) (mm : ℕ)
        (hm : mm < (-Vmn.pairing (weight a) i).toNat)
        (h₁ : weight a + Vmn.α i = weight b) (h₂ : weight b - Vmn.α i = weight a),
        (Thm52.VV k n m).map₂ (TwoKM.ρInvNeg i mm hm h₁ h₂) =
          ((Thm52.VV k n m).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).hom ≫
          (G k n m).ρInvNeg i mm hm h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
            ((Thm52.VV k n m).mapId a).inv) ∧
      (∀ (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing) (f g : a ⟶ b) (η θ : f ⟶ g),
        (Thm52.VV k n m).map₂ (η + θ) = (Thm52.VV k n m).map₂ η + (Thm52.VV k n m).map₂ θ) ∧
      (∀ (a b : TwoKM k n (Wt n) Vmn.α Vmn.pairing) (f g : a ⟶ b) (r : k) (η : f ⟶ g),
        (Thm52.VV k n m).map₂ (r • η) = r • (Thm52.VV k n m).map₂ η) :=
  Thm52.theorem_5_2_twoFunctor

/-- **Theorem 5.2, second sentence** (`thm:KL-2rep`; original: `CatSW.Vmn.theorem_5_2_full`):
the Khovanov–Lauda datum on `𝒱_{m,n}` is an integrable 2-representation of `𝒜_{n+1}` (complete
Definition 4.2: (R1) weight decomposition and orthogonality, (R2) biadjoint `E_i`, `F_i`, (R3)
quiver Hecke relations, (R4) inversion relations, and local nilpotency).  Hypotheses: `k` a
commutative domain; no hypothesis on `m`, `n`.  That this 2-representation is the one obtained
from `𝕍_{m,n}` by postcomposition is `theorem_5_2_postcomposition` below. -/
theorem theorem_5_2 : (DKL k n m).IsIntegrableTwoRep α pairing :=
  theorem_5_2_full k n m

variable {k n m}

/-- **Theorem 5.2, second sentence: "postcomposition gives the 2-representation on `𝒱_{m,n}`"**
(`thm:KL-2rep`; original: `CatSW.Thm52.theorem_5_2_postcomposition`, `Soergel/Thm52Post.lean`).
Let `lift = TwoKM.lift (Vmn.theorem_5_2 k n m)` be the 2-representation of `𝒜_{n+1}` on
`𝒱_{m,n}` (integrable: `theorem_5_2`).  For every 2-morphism `η : f ⟶ g` of `𝒜_{n+1}`
(`f, g : λ ⟶ λ'`, words `W = word f`, `W' = word g`), every object `X` of the weight space `𝒱_λ`
and every decomposition `e : X ≅ 1_λ ⊗ Q`, the component `(lift η)_X`, transported along
`ω : f(X) ≅ 𝕍(W) ⊗ X` (`Vmn.cj`), corresponds through the isomorphisms
`ξ_f : 𝕍(W) ⊗ X ≅ 1_{λ'} ⊗ (𝕍_{m,n}(f) ⊗ Q)` to `1_{λ'} ⊗ (𝕍_{m,n}(η) ⊗ Q)`.  Hypothesis: `k` a
commutative domain.  Formal status: proved for all 2-morphisms, component-wise and naturally in
`X` (`theorem_5_2_postcomposition_natural`), but not packaged as a pseudonatural equivalence
`lift ≃ Hom(-, ·) ∘ 𝕍_{m,n}` (the representable pseudofunctor is not constructed). -/
theorem theorem_5_2_postcomposition {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
    (η : f ⟶ g) (X : ((DKL k n m).wt (weight a)).FullSubcategory)
    {Q : Ob k m (cw m (weight a)) ⟶ RR k m} (e : X.obj.obj ≅ Pwo k (cw m (weight a)) ≫ Q) :
    cj (τKL k n m) ((((TwoKM.lift (Vmn.theorem_5_2 k n m)).map₂ η).toNatTrans.app X).hom) ≫
        (ξ k m (word g) (weight a) (weight c) (KLData.wordAct g) e).hom =
      (ξ k m (word f) (weight a) (weight c) (KLData.wordAct f) e).hom ≫
        Pwo k (cw m (weight c)) ◁ (Θ ((Thm52.VV k n m).map₂ η) ▷ Q) :=
  Thm52.theorem_5_2_postcomposition η X e

/-- **Theorem 5.2, second sentence, canonical decomposition** (original:
`CatSW.Thm52.theorem_5_2_postcomposition'`): `theorem_5_2_postcomposition` with the canonical
decomposition `X ≅ 1_λ ⊗ X_λ` (`Thm52.decompO`: the weight piece `X_λ`, the zero bimodule when
`λ` is outside the support).  Hypothesis: `k` a commutative domain. -/
theorem theorem_5_2_postcomposition' {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
    (η : f ⟶ g) (X : ((DKL k n m).wt (weight a)).FullSubcategory) :
    cj (τKL k n m) ((((TwoKM.lift (Vmn.theorem_5_2 k n m)).map₂ η).toNatTrans.app X).hom) ≫
        (ξ k m (word g) (weight a) (weight c) (KLData.wordAct g)
          (decompO _ _ (concO_of_wt X.property))).hom =
      (ξ k m (word f) (weight a) (weight c) (KLData.wordAct f)
          (decompO _ _ (concO_of_wt X.property))).hom ≫
        Pwo k (cw m (weight c)) ◁ (Θ ((Thm52.VV k n m).map₂ η) ▷ Qo _ X.obj.obj) :=
  Thm52.theorem_5_2_postcomposition' η X

/-- **Theorem 5.2, second sentence, naturality** (original:
`CatSW.Thm52.theorem_5_2_postcomposition_natural`): the isomorphisms
`ξ_f(X) : f(X) ≅ 1_{λ'} ⊗ (𝕍_{m,n}(f) ⊗ X_λ)` of `theorem_5_2_postcomposition'` are natural in
`X ∈ 𝒱_λ` (for every morphism `φ : X ⟶ Y` there is `q : X_λ ⟶ Y_λ` making the square commute).
Hypothesis: `k` a commutative domain. -/
theorem theorem_5_2_postcomposition_natural {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing}
    (f : a ⟶ c) {X Y : ((DKL k n m).wt (weight a)).FullSubcategory} (φ : X ⟶ Y) :
    ∃ q : Qo (cw m (weight a)) X.obj.obj ⟶ Qo (cw m (weight a)) Y.obj.obj,
      wordB k m (word f) ◁ φ.hom.hom ≫
          (ξ k m (word f) (weight a) (weight c) (KLData.wordAct f)
            (decompO _ _ (concO_of_wt Y.property))).hom =
        (ξ k m (word f) (weight a) (weight c) (KLData.wordAct f)
            (decompO _ _ (concO_of_wt X.property))).hom ≫
          Pwo k (cw m (weight c)) ◁ (Θo ((G k n m).wordHom (word f) (weight a) (weight c)
            (KLData.wordAct f)) ◁ q) :=
  Thm52.theorem_5_2_postcomposition_natural f φ

end Thm52

/-! ## Section 6: equivalence of categories (Theorem A)

Notation 6.5 (`not:Rmu`): `Vmn.Rmu`. -/

section Section6

open Vmn Bicategory

variable (k : Type u) [CommRing k] [IsDomain k] (n m : ℕ)

/-- **Lemma 6.2** (`StrEq`; original: `CatSW.Vmn.lemma_6_2`, for `τ = τKL`): for `B ∈ 𝓑`, the
functor `- ⊗_R B` with the isomorphisms `ζ^B_i` given by associativity is strongly equivariant:
`(ΦKL k n m).obj B : StrEquivEnd (DKL k n m)` has underlying functor `M ↦ M ⊗_R B` and `ζ` the
associators.  No hypothesis on `m`, `n`. -/
theorem lemma_6_2 (B : Bcat k m) :
    (∀ M : Vcat k n m, (((ΦKL k n m).obj B).G.obj M).obj = M.obj ≫ B.obj) ∧
      (∀ {M N : Vcat k n m} (f : M ⟶ N), (((ΦKL k n m).obj B).G.map f).hom = f.hom ▷ B.obj) ∧
      ∀ (i : Fin n) (M : Vcat k n m),
        ((((ΦKL k n m).obj B).ζ i).hom.app M).hom = (α_ (Ebimod k m i) M.obj B.obj).inv :=
  Vmn.lemma_6_2 (τKL k n m) B

/-- **Lemma 6.3** (`NatStrEq`; original: `CatSW.Vmn.lemma_6_3`): a morphism `f : B ⟶ B'` of `𝓑`
gives a strongly equivariant natural transformation with components `M ⊗ f`. -/
theorem lemma_6_3 {B B' : Bcat k m} (f : B ⟶ B') :
    ∃ θ : (ΦKL k n m).obj B ⟶ (ΦKL k n m).obj B',
      ∀ M : Vcat k n m, (θ.nat.app M).hom = M.obj ◁ f.hom :=
  Vmn.lemma_6_3 (τKL k n m) f

open Functor.LaxMonoidal in
/-- **Proposition 6.4** (`prop:right-monoidal`; original: `CatSW.Vmn.prop_6_4`): the functor
`F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev`, `B ↦ (- ⊗_R B, ζ^B)` is monoidal, with structure maps the
associator `(M ⊗ B) ⊗ B' ≅ M ⊗ (B ⊗ B')` and the right unitor. -/
theorem proposition_6_4 : Nonempty (ΦKL k n m).Monoidal ∧
    (∀ (B B' : Bcat k m) (M : Vcat k n m),
      ((μ (ΦKL k n m) B B').nat.app M).hom = (α_ M.obj B.obj B'.obj).hom) ∧
    ∀ M : Vcat k n m, ((ε (ΦKL k n m)).nat.app M).hom = (Bicategory.rightUnitor M.obj).inv :=
  Vmn.prop_6_4 (τKL k n m)

/-- **Proposition 6.6** (`f-f`; original: `CatSW.Vmn.theoremA_fullyFaithful'`): `F` is fully
faithful, for all `m`, `n` (no hypothesis; the paper states `m ≥ 1`, `n ≥ 0`). -/
theorem proposition_6_6 : (ΦKL k n m).Faithful ∧ (ΦKL k n m).Full :=
  theoremA_fullyFaithful' k n m

/-- **Lemma 6.7 (1)** (`lem:merge-split`; original: `CatSW.Vmn.Epow_iso`): if `ν_{i+1} = b` and
`μ = ν + b α_i`, the bimodule of `E_i^b 1_ν` is degree-`0` isomorphic to a direct sum of `b!`
shifted copies of `R^{L(ν)}`, viewed as an `(R^{L(μ)}, R^{L(ν)})`-bimodule. -/
theorem lemma_6_7_E (ν : WeakComp n m) (i : Fin n) (b : ℕ) (hb : ν.1 i.succ = b) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (t : ι → ℤ), Fintype.card ι = b.factorial ∧
      ∃ e : Epow k ν i b ≅ GrBimod.directSum
          (fun c : ι => (stepBimod k m (WeakComp.L (iterAlpha ν i b)) (WeakComp.L ν)).shift (t c)),
        e.hom.IsHomogeneous 0 :=
  Epow_iso ν i b hb

/-- **Lemma 6.7 (2)** (`lem:merge-split`; original: `CatSW.Vmn.Fpow_iso`): if `μ_{i+1} = 0`,
`b ≤ μ_i` and `ν = μ - b α_i`, the bimodule of `F_i^b 1_μ` is degree-`0` isomorphic to a direct sum
of `b!` shifted copies of `R^{L(ν)}`, viewed as an `(R^{L(ν)}, R^{L(μ)})`-bimodule. -/
theorem lemma_6_7_F (μ : WeakComp n m) (i : Fin n) (hμ : μ.1 i.succ = 0) (b : ℕ)
    (hb : b ≤ μ.1 i.castSucc) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (t : ι → ℤ), Fintype.card ι = b.factorial ∧
      ∃ e : Fpow k μ i b ≅ GrBimod.directSum
          (fun c : ι => (stepBimod k m (WeakComp.L (iterSub μ i b)) (WeakComp.L μ)).shift (t c)),
        e.hom.IsHomogeneous 0 :=
  Fpow_iso μ i hμ b hb

/-- **Lemma 6.8** (`gen_lem`; original: `CatSW.Vmn.BS_isGradedSummand_word`), in Bott–Samelson
form: for `m ≤ n + 1`, every weight `μ` and every singular expression `e : L(μ) → ∅`, a shift of
`BS(e)` (inflated to an object of `𝒱_μ`) is a graded direct summand of `W(R_{μ₀})` for a word `W`
in the `E_i`, `F_i`.  (The paper states it for indecomposable objects; over a field every
indecomposable is a summand of a shifted Bott–Samelson bimodule.) -/
theorem lemma_6_8 (hm : m ≤ n + 1) (μ : WeakComp n m) (e : SingExpr m (WeakComp.L μ) ∅) :
    ∃ (W : List (Bool × Fin n)) (t : ℤ), GrBimod.IsGradedSummand
      ((GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (WeakComp.L ρ)) μ (BS k e)).shift t)
      (wordObj k m W (R0 k hm)) :=
  BS_isGradedSummand_word hm μ e

variable {k n m} in
/-- **Theorem 6.9** (`thm_fullness_Web`; original: `CatSW.Vmn.theorem_6_9`, `Soergel/Thm69.lean`),
literal form: for words `W, W'` in the `E_i`, `F_i` and weights `μ, μ'` in the support, every
bimodule map (of any degree) `g : 𝕍_{m,n}(W)1_μ ⟶ 𝕍_{m,n}(W')1_μ` is a linear combination of
images of diagrams with polynomials in their regions (`PolyDiag`: generated by the images of the
dots, crossings, cups, caps and of the inverse entries of (R4), multiplication by `p ∈ R^{L(μ)}`,
under composition, whiskering, structural isomorphisms and `k`-linear combinations).  No
hypothesis on `m`, `n`; `k` a commutative domain. -/
theorem theorem_6_9 (μ μ' : WeakComp n m) (W W' : Word (Fin n))
    (g : VW k m μ μ' W ⟶ VW k m μ μ' W') : PolyDiag k m μ μ' W W' g :=
  Vmn.theorem_6_9 μ μ' W W' g

variable {k n m} in
/-- **Theorem 6.9** (`thm_fullness_Web`), **restated with the images of the 2-functor
`𝕍_{m,n}` of Theorem 5.2** (original: `CatSW.Thm52.theorem_6_9_images`,
`Soergel/Thm52Img.lean`): every bimodule map (of any degree)
`g : 𝕍_{m,n}(W)1_μ ⟶ 𝕍_{m,n}(W')1_μ` lies in `Thm52.ImgDiag`, the smallest class containing
the images of 2-morphisms `[p]` of `𝒜_{n+1}` (`ImgDiag.img`: the weight-`μ'` piece of
`Thm52.Hof p μ`, which is the inflated and conjugated image `𝕍_{m,n}(η)` by
`Thm52.VV_map₂_spec`) and the multiplications by polynomials `p ∈ R^{L(μ)}` on identity
bimodules, closed under vertical composition, whiskering with word bimodules and `k`-linear
combinations.  This reads "image of a diagram" in the paper as "image under `𝕍_{m,n}`".  Proved
from `theorem_6_9` and the inclusion `PolyDiag ⊆ ImgDiag` (`Thm52.polyDiag_imgDiag`); the
equality of the polynomial-free part of `PolyDiag` with the span of the images is not formalized
(not needed).  No hypothesis on `m`, `n`; `k` a commutative domain. -/
theorem theorem_6_9_images (μ μ' : WeakComp n m) (W W' : Word (Fin n))
    (g : VW k m μ μ' W ⟶ VW k m μ μ' W') : Thm52.ImgDiag k m μ μ' W W' g :=
  Thm52.theorem_6_9_images μ μ' W W' g

variable {k n m} in
/-- **Theorem 6.9** (`thm_fullness_Web`), **literally in terms of the 2-functor
`𝕍_{m,n} = VV : 𝒜_{n+1} → 𝒮Bim_0`** of Theorem 5.2 (original:
`CatSW.Thm52.theorem_6_9_literal`, `Soergel/Thm52Img2Main.lean`): for all 1-morphisms
`f, g : λ ⟶ λ'` of `𝒜_{n+1}` (words in the `E_i`, `F_i`), every 2-morphism
`θ : 𝕍_{m,n}(f) ⟶ 𝕍_{m,n}(g)` of `𝒮Bim_0` — i.e. every bimodule map of any degree — lies in
`Thm52.ImgVV`, the smallest class containing the images `VV.map₂ η` of the 2-morphisms `η` of
`𝒜_{n+1}` and the multiplications by polynomials `p ∈ R^{L(μ)}` on the identity bimodule of a
weight in the support, closed under vertical composition, horizontal composition with `VV(h)`
(through the structural isomorphisms `mapComp` of the pseudofunctor) and `k`-linear
combinations.  If `λ` or `λ'` is not in the support both bimodules are zero.  The polynomial-free
part of the class is exactly the set of images (`Thm52.imgVV₀_iff`).  No hypothesis on `m`, `n`;
`k` a commutative domain. -/
theorem theorem_6_9_literal {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
    (θ : (Thm52.VV k n m).map f ⟶ (Thm52.VV k n m).map g) : Thm52.ImgVV k n m θ :=
  Thm52.theorem_6_9_literal θ

variable {k n m} in
/-- **Lemma 6.10** (`lem:Rlinear`; original: `CatSW.Vmn.respectsCentral`): for `n ≥ 1`, every
strongly equivariant endofunctor `G` of `𝒱_{m,n}` commutes with left multiplication by the
elements `p ∈ R^{L(μ)}` (the central system `Zsys`). -/
theorem lemma_6_10 (hn : 1 ≤ n) (G : StrEquivEnd (DKL k n m)) :
    G.RespectsCentral (Zsys (τKL k n m)) :=
  respectsCentral (τKL k n m) hn G

variable {k n m} in
/-- **Proposition 6.11** (`ess-surj`; original: `CatSW.Vmn.Φ_essSurj` with the theorem
`Vmn.externalKL`): if `n ≥ 1` and `1 ≤ m ≤ n + 1`, `F` is essentially surjective. -/
theorem proposition_6_11 (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) : (ΦKL k n m).EssSurj :=
  Φ_essSurj (τKL k n m) (externalKL k n m) hm hmn hn

/-- **Theorem A = Theorem 6.12 (`mainThm`), first part** (original:
`CatSW.Vmn.theoremA_fullyFaithful'`): for all `m`, `n`, the monoidal functor
`F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is fully faithful. -/
theorem theoremA_fullyFaithful : (ΦKL k n m).Faithful ∧ (ΦKL k n m).Full :=
  theoremA_fullyFaithful' k n m

variable {k n m}

/-- **Theorem A = Theorem 6.12 (`mainThm`)** (original: `CatSW.Vmn.theoremA`): if `n ≥ 1` and
`1 ≤ m ≤ n + 1`, `F : 𝓑 ⥤ End_𝒜(𝒱_{m,n})^rev` is an equivalence of categories. -/
theorem theoremA_isEquivalence (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦKL k n m).IsEquivalence :=
  Vmn.theoremA hm hmn hn

/-- **Theorem A = Theorem 6.12, monoidality** (original: `CatSW.Vmn.theoremA_monoidal`): the
equivalence `theoremAEquivalence : 𝓑 ≌ End_𝒜(𝒱_{m,n})^rev` (whose functor is `F`) is monoidal.
Hypotheses: `n ≥ 1`, `1 ≤ m ≤ n + 1`. -/
theorem theoremA_monoidal (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theoremAEquivalence (k := k) hm hmn hn).IsMonoidal :=
  Vmn.theoremA_monoidal hm hmn hn

/-- **Theorem A = Theorem 6.12, `k`-linear monoidal equivalence** (original:
`CatSW.Vmn.theoremA_linear`): `F` is additive, `k`-linear, monoidal and an equivalence.
Hypotheses: `n ≥ 1`, `1 ≤ m ≤ n + 1`. -/
theorem theoremA_linear (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦKL k n m).Additive ∧ (ΦKL k n m).Linear k ∧ Nonempty (ΦKL k n m).Monoidal ∧
      (ΦKL k n m).IsEquivalence :=
  Vmn.theoremA_linear hm hmn hn

end Section6

section TheoremAOrdinary

open Vmn

variable (k : Type u) [Field k] (n m : ℕ)

/-- **Theorem A (Theorem 6.12), ordinary Soergel bimodules, first part** (original:
`CatSW.Vmn.theoremA_ordinary_fullyFaithful`): for `k` a field and all `m`, `n`, the monoidal
functor `ΦOrd k n m : SoergelCat k m ⥤ End_𝒜(𝒱_{m,n})^rev`, `B ↦ - ⊗_R B`, is fully faithful. -/
theorem theoremA_ordinary_fullyFaithful : (ΦOrd k n m).Faithful ∧ (ΦOrd k n m).Full :=
  Vmn.theoremA_ordinary_fullyFaithful

/-- **Theorem A (Theorem 6.12, `mainThm`), ordinary Soergel bimodules, `k`-linear form**
(original: `CatSW.Vmn.theoremA_ordinary_linear`, `Soergel/FidelityOrdinary.lean`): for `k` a
field and all `m`, `n`, `ΦOrd k n m : SoergelCat k m ⥤ End_𝒜(𝒱_{m,n})^rev`, `B ↦ - ⊗_R B`, is
faithful, full, additive, `k`-linear and monoidal; if `n ≥ 1` and `1 ≤ m ≤ n + 1` it is an
equivalence (monoidal: `theoremA_ordinary_monoidal`). -/
theorem theoremA_ordinary_linear :
    (ΦOrd k n m).Faithful ∧ (ΦOrd k n m).Full ∧ (ΦOrd k n m).Additive ∧
      (ΦOrd k n m).Linear k ∧ Nonempty (ΦOrd k n m).Monoidal ∧
      (1 ≤ m → m ≤ n + 1 → 1 ≤ n → (ΦOrd k n m).IsEquivalence) :=
  Vmn.theoremA_ordinary_linear

variable {k n m}

/-- **Theorem A (Theorem 6.12), ordinary Soergel bimodules** (original:
`CatSW.Vmn.theoremA_ordinary`): for `k` a field, `n ≥ 1` and `1 ≤ m ≤ n + 1`,
`ΦOrd k n m : SoergelCat k m ⥤ End_𝒜(𝒱_{m,n})^rev` is an equivalence. -/
theorem theoremA_ordinary (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦOrd k n m).IsEquivalence :=
  Vmn.theoremA_ordinary hm hmn hn

/-- **Theorem A (Theorem 6.12), ordinary Soergel bimodules, monoidality** (original:
`CatSW.Vmn.theoremA_ordinary_monoidal`): the equivalence
`theoremAOrdinaryEquivalence : SoergelCat k m ≌ End_𝒜(𝒱_{m,n})^rev` (functor `ΦOrd k n m`) is
monoidal.  Hypotheses: `k` a field, `n ≥ 1`, `1 ≤ m ≤ n + 1`. -/
theorem theoremA_ordinary_monoidal (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theoremAOrdinaryEquivalence (k := k) hm hmn hn).IsMonoidal :=
  Vmn.theoremA_ordinary_monoidal hm hmn hn

end TheoremAOrdinary

/-! ## Section 7.1: Theorem 7.2 (graded version)

Definition 7.1 (graded strongly equivariant functors, `End^gr`): `StrEquivEnd.IsGraded`, `EndGr`
(`DoubleCentralizer/Graded.lean`).  Remark 7.3 (parity complexes) is not formalized. -/

section Thm72

open Vmn Bicategory

variable (k : Type u) [CommRing k] [IsDomain k] (n m : ℕ)

/-- **Theorem 7.2, complete statement** (`thm:graded`; original:
`CatSW.Vmn.theorem_7_2_complete`, `Soergel/TheoremGradedShift2Main.lean`).  For all `m`, `n`,
the functor `F = Φgr τKL : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` ("tensoring on the right") is
faithful, full, additive, `k`-linear, monoidal, and commutes with shifts (Mathlib's
`Functor.CommShift ℤ`, for the `ℤ`-actions `B ↦ B{t}` on `𝓑^gr` and `G ↦ G{t}` (values
shifted) on `End^gr`; the commutation isomorphisms are `Φgr_shiftIso`, compatibly with `0` and
`+`).  If `1 ≤ m ≤ n + 1` and `1 ≤ n`, it is an equivalence. -/
theorem theorem_7_2_complete :
    (Vmn.Φgr (τKL k n m)).Faithful ∧ (Vmn.Φgr (τKL k n m)).Full ∧ (Vmn.Φgr (τKL k n m)).Additive ∧
      (Vmn.Φgr (τKL k n m)).Linear k ∧ Nonempty (Vmn.Φgr (τKL k n m)).Monoidal ∧
      Nonempty ((Vmn.Φgr (τKL k n m)).CommShift ℤ) ∧
      (∀ (t : ℤ) (B : Deg0 (Bcat k m)),
        ((Vmn.Φgr (τKL k n m)).commShiftIso t).app B = Φgr_shiftIso (τKL k n m) B.obj t) ∧
      (Vmn.Φgr (τKL k n m)).commShiftIso (0 : ℤ) = Functor.CommShift.isoZero (Vmn.Φgr (τKL k n m)) ℤ ∧
      (∀ a b : ℤ, (Vmn.Φgr (τKL k n m)).commShiftIso (a + b) =
        Functor.CommShift.isoAdd ((Vmn.Φgr (τKL k n m)).commShiftIso a)
          ((Vmn.Φgr (τKL k n m)).commShiftIso b)) ∧
      (1 ≤ m → m ≤ n + 1 → 1 ≤ n → (Vmn.Φgr (τKL k n m)).IsEquivalence) :=
  Vmn.theorem_7_2_complete k n m

/-- **Theorem 7.2, fully faithful** (original: `CatSW.Vmn.theorem_7_2_fullyFaithful`): for all
`m`, `n`, the graded functor `F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is fully faithful. -/
theorem theorem_7_2_fullyFaithful :
    (Vmn.Φgr (τKL k n m)).Faithful ∧ (Vmn.Φgr (τKL k n m)).Full :=
  Vmn.theorem_7_2_fullyFaithful k n m

/-- **Theorem 7.2, commuting with shifts, natural and coherent form** (original:
`CatSW.Vmn.theorem_7_2_shift_natural`): the `CommShift` structure of `F` has components
`Φgr_shiftIso B t : F(B{t}) ≅ F(B){t}` and is compatible with `{0} ≅ id` and
`{a + b} ≅ {a}{b}`. -/
theorem theorem_7_2_shift_natural :
    (∀ (t : ℤ) (B : Deg0 (Bcat k m)),
        ((Vmn.Φgr (τKL k n m)).commShiftIso t).app B = Φgr_shiftIso (τKL k n m) B.obj t) ∧
      (Vmn.Φgr (τKL k n m)).commShiftIso (0 : ℤ) = Functor.CommShift.isoZero (Vmn.Φgr (τKL k n m)) ℤ ∧
      ∀ a b : ℤ, (Vmn.Φgr (τKL k n m)).commShiftIso (a + b) =
        Functor.CommShift.isoAdd ((Vmn.Φgr (τKL k n m)).commShiftIso a)
          ((Vmn.Φgr (τKL k n m)).commShiftIso b) :=
  Vmn.theorem_7_2_shift_natural k n m

/-- **Theorem 7.2, naturality of the shift isomorphisms in `B`** (original:
`CatSW.Vmn.theorem_7_2_shift_naturality`). -/
theorem theorem_7_2_shift_naturality {B B' : Deg0 (Bcat k m)} (f : B ⟶ B') (t : ℤ) :
    (Vmn.Φgr (τKL k n m)).map ((CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t).map f) ≫
        (Φgr_shiftIso (τKL k n m) B'.obj t).hom =
      (Φgr_shiftIso (τKL k n m) B.obj t).hom ≫
        (CategoryTheory.shiftFunctor (EndGr (Vmn.D (τKL k n m))) t).map ((Vmn.Φgr (τKL k n m)).map f) :=
  Vmn.theorem_7_2_shift_naturality k n m f t

/-- **Theorem 7.2, shifts and the monoidal structures** (original:
`CatSW.Vmn.theorem_7_2_shift_monoidal`): the commutation with shifts is induced by the monoidal
structure (`B{t} ≅ B ⊗ R{t}`, `F(R{t}) ≅ {t}`), and is compatible with
`B ⊗ B'{t} ≅ (B ⊗ B'){t}` and with `B{t} ⊗ B' ≅ (B ⊗ B'){t}` (the latter through the
isomorphisms `G(M{t}) ≅ G(M){t}`, `shiftComm`). -/
theorem theorem_7_2_shift_monoidal (t : ℤ) :
    (∀ B : Deg0 (Bcat k m), ((Vmn.Φgr (τKL k n m)).commShiftIso t).app B =
      (Vmn.Φgr (τKL k n m)).mapIso ((shiftBTensorIso k m t).app B) ≪≫
        (Functor.Monoidal.μIso (Vmn.Φgr (τKL k n m)) B ⟨unitShift k m t⟩).symm ≪≫
          whiskerLeftIso ((Vmn.Φgr (τKL k n m)).obj B) (ΦgrUnitShiftIso (τKL k n m) t)) ∧
    (∀ B B' : Deg0 (Bcat k m),
      (Vmn.Φgr (τKL k n m)).map (tensorShiftRightIsoB B B' t).hom ≫
          ((Vmn.Φgr (τKL k n m)).commShiftIso t).hom.app (B ⊗ B') =
        (Functor.Monoidal.μIso (Vmn.Φgr (τKL k n m)) B _).inv ≫
          ((Vmn.Φgr (τKL k n m)).obj B ◁ ((Vmn.Φgr (τKL k n m)).commShiftIso t).hom.app B') ≫
            (α_ ((Vmn.Φgr (τKL k n m)).obj B) ((Vmn.Φgr (τKL k n m)).obj B') (SVgr (τKL k n m) t)).inv ≫
              ((Functor.Monoidal.μIso (Vmn.Φgr (τKL k n m)) B B').hom ▷ SVgr (τKL k n m) t)) ∧
    (∀ B B' : Deg0 (Bcat k m),
      (Vmn.Φgr (τKL k n m)).map (tensorShiftLeftIsoB B B' t).hom ≫
          ((Vmn.Φgr (τKL k n m)).commShiftIso t).hom.app (B ⊗ B') =
        (Functor.Monoidal.μIso (Vmn.Φgr (τKL k n m)) _ B').inv ≫
          (((Vmn.Φgr (τKL k n m)).commShiftIso t).hom.app B ▷ (Vmn.Φgr (τKL k n m)).obj B') ≫
            (α_ ((Vmn.Φgr (τKL k n m)).obj B) (SVgr (τKL k n m) t) ((Vmn.Φgr (τKL k n m)).obj B')).hom ≫
              ((Vmn.Φgr (τKL k n m)).obj B ◁
                (shiftComm (τKL k n m) ((Vmn.Φgr (τKL k n m)).obj B') t).hom) ≫
                (α_ ((Vmn.Φgr (τKL k n m)).obj B) ((Vmn.Φgr (τKL k n m)).obj B')
                    (SVgr (τKL k n m) t)).inv ≫
                  ((Functor.Monoidal.μIso (Vmn.Φgr (τKL k n m)) B B').hom ▷ SVgr (τKL k n m) t)) :=
  Vmn.theorem_7_2_shift_monoidal k n m t

variable {k n m}

/-- **Theorem 7.2, equivalence** (original: `CatSW.Vmn.theorem_7_2`): if `n ≥ 1` and
`1 ≤ m ≤ n + 1`, the graded functor `F : 𝓑^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is an equivalence. -/
theorem theorem_7_2 (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (Vmn.Φgr (τKL k n m)).IsEquivalence :=
  Vmn.theorem_7_2 hm hmn hn

/-- **Theorem 7.2, monoidality** (original: `CatSW.Vmn.theorem_7_2_monoidal`): the graded
equivalence `theorem_7_2_equivalence : 𝓑^gr ≌ End^gr_𝒜(𝒱_{m,n})^rev` is monoidal.
Hypotheses: `n ≥ 1`, `1 ≤ m ≤ n + 1`. -/
theorem theorem_7_2_monoidal (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theorem_7_2_equivalence (k := k) hm hmn hn).IsMonoidal :=
  Vmn.theorem_7_2_monoidal hm hmn hn

/-- **Theorem 7.2, `k`-linearity** (original: `CatSW.Vmn.theorem_7_2_linear`): the graded functor
is additive, `k`-linear, monoidal and an equivalence.  Hypotheses: `n ≥ 1`, `1 ≤ m ≤ n + 1`. -/
theorem theorem_7_2_linear (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (Vmn.Φgr (τKL k n m)).Additive ∧ (Vmn.Φgr (τKL k n m)).Linear k ∧
      Nonempty (Vmn.Φgr (τKL k n m)).Monoidal ∧ (Vmn.Φgr (τKL k n m)).IsEquivalence :=
  Vmn.theorem_7_2_linear hm hmn hn

/-- **Theorem 7.2, commutation with one shift** (original: `CatSW.Vmn.theorem_7_2_shift`):
`F(B{t}) ≅ F(B) ⊗ SVgr t = F(B){t}` (the components of the `CommShift` structure, see
`theorem_7_2_shift_natural`). -/
noncomputable abbrev theorem_7_2_shift (B : Bcat k m) (t : ℤ) :
    (Vmn.Φgr (τKL k n m)).obj ⟨Bshift B t⟩ ≅ (Vmn.Φgr (τKL k n m)).obj ⟨B⟩ ⊗ SVgr (τKL k n m) t :=
  Vmn.theorem_7_2_shift B t

end Thm72

section Thm72Ordinary

open Vmn

variable (k : Type u) [Field k] (n m : ℕ)

/-- **Theorem 7.2, ordinary Soergel bimodules, first part** (original:
`CatSW.Vmn.theorem_7_2_ordinary_fullyFaithful`): for `k` a field and all `m`, `n`, the graded
functor `ΦgrOrd k n m : SoergelCat^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is fully faithful. -/
theorem theorem_7_2_ordinary_fullyFaithful :
    (ΦgrOrd k n m).Faithful ∧ (ΦgrOrd k n m).Full :=
  Vmn.theorem_7_2_ordinary_fullyFaithful

/-- **Theorem 7.2 (`thm:graded`), complete statement, ordinary Soergel bimodules** (original:
`CatSW.Vmn.theorem_7_2_ordinary_complete`, `Soergel/FidelityOrdinary.lean`).  For `k` a field
and all `m`, `n`, `F = ΦgrOrd k n m : SoergelCat^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is faithful, full,
additive, `k`-linear, monoidal, and commutes with shifts (`Functor.CommShift ℤ` for the shift
`B ↦ B{t}` of `SoergelCat^gr`, `instHasShiftDeg0Soergel`; commutation isomorphisms the canonical
`Φgr_shiftIso`, compatible with `0` and `+`).  If `1 ≤ m ≤ n + 1` and `1 ≤ n`, it is an
equivalence. -/
theorem theorem_7_2_ordinary_complete :
    (ΦgrOrd k n m).Faithful ∧ (ΦgrOrd k n m).Full ∧ (ΦgrOrd k n m).Additive ∧
      (ΦgrOrd k n m).Linear k ∧ Nonempty (ΦgrOrd k n m).Monoidal ∧
      Nonempty ((ΦgrOrd k n m).CommShift ℤ) ∧
      (∀ (t : ℤ) (B : Deg0 (SoergelCat k m)),
        ((ΦgrOrd k n m).commShiftIso t).app B =
          Φgr_shiftIso (τKL k n m) (deg0SoergelToBcat.obj B).obj t) ∧
      (ΦgrOrd k n m).commShiftIso (0 : ℤ) = Functor.CommShift.isoZero (ΦgrOrd k n m) ℤ ∧
      (∀ a b : ℤ, (ΦgrOrd k n m).commShiftIso (a + b) =
        Functor.CommShift.isoAdd ((ΦgrOrd k n m).commShiftIso a)
          ((ΦgrOrd k n m).commShiftIso b)) ∧
      (1 ≤ m → m ≤ n + 1 → 1 ≤ n → (ΦgrOrd k n m).IsEquivalence) :=
  Vmn.theorem_7_2_ordinary_complete

/-- **Theorem 7.2, ordinary Soergel bimodules, naturality of the shift isomorphisms in `B`**
(original: `CatSW.Vmn.theorem_7_2_ordinary_shift_naturality`).  Hypothesis: `k` a field. -/
theorem theorem_7_2_ordinary_shift_naturality {B B' : Deg0 (SoergelCat k m)} (f : B ⟶ B')
    (t : ℤ) :
    (ΦgrOrd k n m).map ((CategoryTheory.shiftFunctor (Deg0 (SoergelCat k m)) t).map f) ≫
        ((ΦgrOrd k n m).commShiftIso t).hom.app B' =
      ((ΦgrOrd k n m).commShiftIso t).hom.app B ≫
        (CategoryTheory.shiftFunctor (EndGr (D (τKL k n m))) t).map ((ΦgrOrd k n m).map f) :=
  Vmn.theorem_7_2_ordinary_shift_naturality f t

variable {k n m}

/-- **Theorem 7.2, ordinary Soergel bimodules** (original: `CatSW.Vmn.theorem_7_2_ordinary`):
for `k` a field, `n ≥ 1` and `1 ≤ m ≤ n + 1`, `ΦgrOrd k n m` is an equivalence. -/
theorem theorem_7_2_ordinary (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (ΦgrOrd k n m).IsEquivalence :=
  Vmn.theorem_7_2_ordinary hm hmn hn

/-- **Theorem 7.2, ordinary Soergel bimodules, monoidality** (original:
`CatSW.Vmn.theorem_7_2_ordinary_monoidal`).  Hypotheses: `k` a field, `n ≥ 1`,
`1 ≤ m ≤ n + 1`. -/
theorem theorem_7_2_ordinary_monoidal (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theorem_7_2_ordinaryEquivalence (k := k) hm hmn hn).IsMonoidal :=
  Vmn.theorem_7_2_ordinary_monoidal hm hmn hn

end Thm72Ordinary

/-! ## Sections 7.2–7.4: decategorification (over a field; only hypothesis: `AbeCat`, Abe's
categorification theorem; eq. (7.1) is proved, `eq_factA`) -/

section Decat

open Vmn LaurentPolynomial

/-- **Uniqueness of the identification `[𝓑_m] ≅ H`** (original: `CatSW.Vmn.abe_ch_unique`): an
`𝒜`-algebra isomorphism `ch : [𝓑_m] ≃ H` with `ch [B_s{1}] = \underline H_s` for all `s` is
unique, so "under the identification `[𝓑_m] ≅ H`" (Theorem 7.7) is unambiguous.  No
hypothesis (`k` any commutative ring). -/
theorem abe_ch_unique {k : Type u} [CommRing k] {m : ℕ} (ch ch' : KB k m ≃ₐ[LA] HA m)
    (h : ∀ j : Fin (m - 1),
      ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m))
    (h' : ∀ j : Fin (m - 1),
      ch' (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) :
    ch = ch' :=
  Vmn.abe_ch_unique ch ch' h h'

variable (k : Type u) [Field k] (n m : ℕ)

/-- **Krull–Schmidt input of Lemma 7.4** (original: `CatSW.Vmn.ksHyp`): over a field, the split
Grothendieck groups `[^J𝓑^∅]` of singular Soergel bimodules are free `𝒜`-modules ("free over `𝒜`
by Krull–Schmidt", end of the proof of Lemma 7.4).  Proved; no hypothesis beyond `k` a field. -/
theorem ksHyp : KSHyp k m :=
  Vmn.ksHyp k m

/-- **(Abe): Abe's categorification theorem** (§7.2, main.tex l. 3432–3445; original:
`CatSW.Vmn.AbeCat`, `Decat/AbeCat.lean`; **external** hypothesis, a `Prop`, not proved; it is the
only external hypothesis of this formalization): there is an isomorphism of `𝒜`-algebras
`ch : [𝓑_m] ≃ H` with `ch [B_s{1}] = \underline H_s` for every simple reflection `s`
([AbeBim]).  Nothing is assumed about `ch [R ⊗_{R^J} R]`: eq. (7.1) is the theorem `eq_factA`. -/
abbrev abeCat : Prop := Vmn.AbeCat k m

/-- **(Abe), ordinary form** (original: `CatSW.Vmn.AbeCatOrdinary`, `Decat/AbeCatOrdinary.lean`;
**external** hypothesis, a `Prop`, not proved): there is an isomorphism of `𝒜`-algebras
`ch : [SoergelCat_m] ≃ H` (split Grothendieck group of the *ordinary* graded category of Soergel
bimodules) with `ch [B_s{1}] = \underline H_s` for every simple reflection `s`.  This is the
categorification theorem as cited by the paper. -/
abbrev abeCatOrdinary : Prop := Vmn.AbeCatOrdinary k m

/-- **The two forms of (Abe) are equivalent** (original: `CatSW.Vmn.abeCatOrdinary_iff`), via
`[SoergelCat_m] ≅ [𝓑_m]`, `[B] ↦ [B]` (`Vmn.KSoergelEquivKB`); `k` a field. -/
theorem abeCatOrdinary_iff : AbeCatOrdinary k m ↔ AbeCat k m :=
  Vmn.abeCatOrdinary_iff

/-- **Rank of `[^J𝓑^∅]`** (used for eq. (7.1); original: `CatSW.Vmn.ksing_indep`,
`Decat/SingIndep.lean`): over a field, the split Grothendieck group `[^J𝓑^∅]` contains
`|W_J \ S_m|` classes that are linearly independent over `𝒜` (the classes of
`R ⊗_{R^{s_1}} R ⋯ ⊗_{R^{s_l}} R`, regarded as `(R^J, R)`-bimodules, for reduced words of the
minimal coset representatives).  Proved; no hypothesis beyond `k` a field. -/
theorem ksing_indep (J : Set (Fin (m - 1))) :
    ∃ f : ↥(SW.minReps J) → KSing k m J, LinearIndependent (LaurentPolynomial ℤ) f :=
  Vmn.ksing_indep J

variable {k m} in
/-- **Equation (7.1)** (`eq:factA`, §7.2; original: `CatSW.Vmn.eq_factA`,
`Decat/AbeCatMain.lean`), **proved** from Abe's categorification theorem: if
`ch : [𝓑_m] ≃ H` is an isomorphism of `𝒜`-algebras with `ch [B_s{1}] = \underline H_s` for all
`s` (`AbeCatData`), then `ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J` for every `J ⊆ S`.
Hypothesis: `k` a field.  (The paper quotes this formula from [AbeOneSided].) -/
theorem eq_factA (d : AbeCatData k m) (J : Set (Fin (m - 1))) :
    d.ch (K0.mkGr (RJR k m J)) = (T (-lenJ J) : LA) • (SW.HJ SW.vT J : HA m) :=
  Vmn.eq_factA d J

/-- **The statement `AbeFull` is equivalent to the categorification theorem** (original:
`CatSW.Vmn.abeFull_iff_abeCat`): `AbeFull k m` (categorification theorem *and* eq. (7.1),
`Decat/Thm73.lean`; an intermediate statement of the proofs) holds if and only if
`AbeCat k m` holds; `k` a field. -/
theorem abeFull_iff_abeCat : AbeFull k m ↔ AbeCat k m :=
  Vmn.abeFull_iff_abeCat k m

/-- **(Abe) together with eq. (7.1), ordinary form** (original: `CatSW.Vmn.AbeFullOrdinary`,
`Soergel/FidelityAbe.lean`; a `Prop`; **not a hypothesis of any result of this file**): there
is an isomorphism of `𝒜`-algebras `ch : [SoergelCat_m] ≃ H` with `ch [B_s{1}] = \underline H_s`
for every simple reflection `s` and `ch [R ⊗_{R^J} R] = v^{-ℓ(w_J)} \underline H_J` for every
`J ⊆ S` (eq. (7.1), `eq:factA`).  Equivalent to `AbeCat k m` by `abeFullOrdinary_iff` and
`abeFull_iff_abeCat`. -/
abbrev abeFullOrdinary : Prop := Vmn.AbeFullOrdinary k m

/-- **`AbeFullOrdinary ↔ AbeFull`** (original: `CatSW.Vmn.abeFullOrdinary_iff`): over a field,
the two forms of "categorification theorem and eq. (7.1)" are equivalent (via
`[SoergelCat_m] ≅ [𝓑_m]`, `[B] ↦ [B]`, `Vmn.KSoergelEquivKB`). -/
theorem abeFullOrdinary_iff : AbeFullOrdinary k m ↔ AbeFull k m :=
  Vmn.abeFullOrdinary_iff

/-- **Lemma 7.4** (`thm:Abe`; original: `CatSW.Vmn.lemma_7_4_abeCat`, `Decat/AbeCatMain.lean`).
Hypotheses: `k` a field and **(Abe)** `AbeCat k m` (the categorification theorem; eq. (7.1) is
used in the proof as the proved lemma `eq_factA`).  With `ch : [𝓑_m] ≃ₐ[𝒜] H` Abe's character
isomorphism (`ch [B_s{1}] = \underline H_s`), for every `J ⊆ S` the map
`ch_J : [^J𝓑^∅] → \underline H_J H`, `[M] ↦ v^{ℓ(w_J)} ch(R ⊗_{R^J} M)` (with `R ⊗_{R^J} M` a
Soergel bimodule) is an isomorphism of right `H`-modules (an `𝒜`-linear isomorphism commuting
with the right actions) sending `[R]` to `\underline H_J`. -/
theorem lemma_7_4 (hA : AbeCat k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ J : Set (Fin (m - 1)), ∃ chJ : KSing k m J ≃ₗ[LA] SW.rightIdeal SW.vT J,
        (∀ M : SBim k m J ∅, ∃ hM : IsSingSoergel k m ∅ ∅ (stepBimod k m ∅ J ≫ M.obj),
          (chJ (K0.mkGr M) : HA m) =
            (T (lenJ J) : LA) • ch (K0.mkGr (⟨_, hM⟩ : Bcat k m))) ∧
        (∀ (b : KB k m) (x : KSing k m J),
          (chJ (K0.rightActSing J b x) : HA m) = (chJ x : HA m) * ch b) ∧
        (chJ (classRsing J) : HA m) = SW.HJ SW.vT J :=
  Vmn.lemma_7_4_abeCat k m hA

/-- **Lemma 7.4** (`thm:Abe`) **with the ordinary form of (Abe)** (original:
`CatSW.Vmn.lemma_7_4_abeCat` and `abeCatOrdinary_iff`): same conclusion as `lemma_7_4`;
hypotheses: `k` a field and `AbeCatOrdinary k m`. -/
theorem lemma_7_4_ordinaryHyp (hA : AbeCatOrdinary k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ J : Set (Fin (m - 1)), ∃ chJ : KSing k m J ≃ₗ[LA] SW.rightIdeal SW.vT J,
        (∀ M : SBim k m J ∅, ∃ hM : IsSingSoergel k m ∅ ∅ (stepBimod k m ∅ J ≫ M.obj),
          (chJ (K0.mkGr M) : HA m) =
            (T (lenJ J) : LA) • ch (K0.mkGr (⟨_, hM⟩ : Bcat k m))) ∧
        (∀ (b : KB k m) (x : KSing k m J),
          (chJ (K0.rightActSing J b x) : HA m) = (chJ x : HA m) * ch b) ∧
        (chJ (classRsing J) : HA m) = SW.HJ SW.vT J :=
  Vmn.lemma_7_4_abeCat k m (Vmn.abeCatOrdinary_iff.1 hA)

/-- **Theorem 7.5** (`thm:decatV`; original: `CatSW.Vmn.theorem_7_5_abeCat`).  Hypotheses: `k` a
field and **(Abe)** `AbeCat k m`; no hypothesis on `m`, `n`, and any family of crossings `τ` (in
particular `τKL`).  There is a unique `𝒜`-linear isomorphism `Ψ : [𝒱_{m,n}] ≃ V_𝒜^{⊗ m}` which is
right `H`-linear with `Ψ [R_μ] = u_{t_μ}` (`IsPsi`, `PsiProp`); it identifies `[𝒱_μ]` with the
weight space `V_μ`, and `Ψ [E_i M] = e_i Ψ [M]`, `Ψ [F_i M] = f_i Ψ [M]`. -/
theorem theorem_7_5 (hA : AbeCat k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ (n : ℕ) (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i),
        ∃ Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m,
          IsPsi τ ch Ψ ∧
          (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp τ ch Ψ' → Ψ' = Ψ) ∧
          ∀ μ : WeakComp n m,
            ∃ e : KSing k m (WeakComp.L μ) ≃ₗ[LA] SW.weightSpace (A := LA) (m := m) μ.1,
              ∀ x, (e x : SW.Tensor LA n m) = Ψ (K0.wtIncl μ x) :=
  Vmn.theorem_7_5_abeCat k m hA

/-- **Theorem 7.5** (`thm:decatV`) **with the ordinary form of (Abe)** (original:
`CatSW.Vmn.theorem_7_5_abeCat` and `abeCatOrdinary_iff`): same conclusion as `theorem_7_5`;
hypotheses: `k` a field and `AbeCatOrdinary k m`. -/
theorem theorem_7_5_ordinaryHyp (hA : AbeCatOrdinary k m) :
    ∃ ch : KB k m ≃ₐ[LA] HA m,
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      ∀ (n : ℕ) (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i),
        ∃ Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m,
          IsPsi τ ch Ψ ∧
          (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp τ ch Ψ' → Ψ' = Ψ) ∧
          ∀ μ : WeakComp n m,
            ∃ e : KSing k m (WeakComp.L μ) ≃ₗ[LA] SW.weightSpace (A := LA) (m := m) μ.1,
              ∀ x, (e x : SW.Tensor LA n m) = Ψ (K0.wtIncl μ x) :=
  Vmn.theorem_7_5_abeCat k m (Vmn.abeCatOrdinary_iff.1 hA)

/-- **Theorem 7.7** (`decategorification`; original: `CatSW.Vmn.theorem_7_7_abeCat`).  Hypotheses:
`k` a field and **(Abe)** `AbeCat k m`.  Under the identification `ch : [𝓑_m] ≅ H` (unique,
`abe_ch_unique`) and with `Ψ` as in Theorem 7.5, the maps
`[F] = FH … ch : H^op → [End^gr_{𝒜_{n+1}}(𝒱_{m,n})]` (`EndGrK`: product `[G][H] = [G ∘ H]`,
`𝒜`-structure by shifting values), `α = alphaAlg hΨ : [End^gr] → End_{U̇_𝒜}(V_𝒜^{⊗ m})` and
`ρ = SW.rhoU` are homomorphisms of `𝒜`-algebras with `α ∘ [F] = ρ`; if `n ≥ 1` and
`1 ≤ m ≤ n + 1` all three are isomorphisms of `𝒜`-algebras. -/
theorem theorem_7_7 (hA : AbeCat k m) :
    ∃ (ch : KB k m ≃ₐ[LA] HA m) (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m)
      (hΨ : IsPsi (τKL k n m) ch Ψ),
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp (τKL k n m) ch Ψ' → Ψ' = Ψ) ∧
      (∀ B : Bcat k m, FH (τKL k n m) ch (MulOpposite.op (ch (K0.mkGr B))) =
        MulOpposite.op (K0.mk ((Vmn.Φgr (τKL k n m)).obj ⟨B⟩))) ∧
      (∀ (a : EndGrK (τKL k n m)) (y : SW.Tensor LA n m),
        (alphaAlg hΨ a : Module.End LA (SW.Tensor LA n m)) y = Ψ (K0.act a.unop (Ψ.symm y))) ∧
      (alphaAlg hΨ).comp (FH (τKL k n m) ch) = SW.rhoU (n := n) SW.vT ∧
      (1 ≤ n → 1 ≤ m → m ≤ n + 1 →
        ∃ (eF : (HA m)ᵐᵒᵖ ≃ₐ[LA] EndGrK (τKL k n m))
          (eα : EndGrK (τKL k n m) ≃ₐ[LA] SW.udotCentralizer LA SW.vT n m)
          (eρ : (HA m)ᵐᵒᵖ ≃ₐ[LA] SW.udotCentralizer LA SW.vT n m),
          (eF : (HA m)ᵐᵒᵖ →ₐ[LA] EndGrK (τKL k n m)) = FH (τKL k n m) ch ∧
          (eα : EndGrK (τKL k n m) →ₐ[LA] SW.udotCentralizer LA SW.vT n m) = alphaAlg hΨ ∧
          (eρ : (HA m)ᵐᵒᵖ →ₐ[LA] SW.udotCentralizer LA SW.vT n m) = SW.rhoU SW.vT) :=
  Vmn.theorem_7_7_abeCat k m n hA

/-- **Theorem 7.7** (`decategorification`) **with the ordinary form of (Abe)** (original:
`CatSW.Vmn.theorem_7_7_abeCat` and `abeCatOrdinary_iff`): same conclusion as `theorem_7_7`;
hypotheses: `k` a field and `AbeCatOrdinary k m`. -/
theorem theorem_7_7_ordinaryHyp (hA : AbeCatOrdinary k m) :
    ∃ (ch : KB k m ≃ₐ[LA] HA m) (Ψ : KV k n m ≃ₗ[LA] SW.Tensor LA n m)
      (hΨ : IsPsi (τKL k n m) ch Ψ),
      (∀ j : Fin (m - 1),
        ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m)) ∧
      (∀ Ψ' : KV k n m ≃ₗ[LA] SW.Tensor LA n m, PsiProp (τKL k n m) ch Ψ' → Ψ' = Ψ) ∧
      (∀ B : Bcat k m, FH (τKL k n m) ch (MulOpposite.op (ch (K0.mkGr B))) =
        MulOpposite.op (K0.mk ((Vmn.Φgr (τKL k n m)).obj ⟨B⟩))) ∧
      (∀ (a : EndGrK (τKL k n m)) (y : SW.Tensor LA n m),
        (alphaAlg hΨ a : Module.End LA (SW.Tensor LA n m)) y = Ψ (K0.act a.unop (Ψ.symm y))) ∧
      (alphaAlg hΨ).comp (FH (τKL k n m) ch) = SW.rhoU (n := n) SW.vT ∧
      (1 ≤ n → 1 ≤ m → m ≤ n + 1 →
        ∃ (eF : (HA m)ᵐᵒᵖ ≃ₐ[LA] EndGrK (τKL k n m))
          (eα : EndGrK (τKL k n m) ≃ₐ[LA] SW.udotCentralizer LA SW.vT n m)
          (eρ : (HA m)ᵐᵒᵖ ≃ₐ[LA] SW.udotCentralizer LA SW.vT n m),
          (eF : (HA m)ᵐᵒᵖ →ₐ[LA] EndGrK (τKL k n m)) = FH (τKL k n m) ch ∧
          (eα : EndGrK (τKL k n m) →ₐ[LA] SW.udotCentralizer LA SW.vT n m) = alphaAlg hΨ ∧
          (eρ : (HA m)ᵐᵒᵖ →ₐ[LA] SW.udotCentralizer LA SW.vT n m) = SW.rhoU SW.vT) :=
  Vmn.theorem_7_7_abeCat k m n (Vmn.abeCatOrdinary_iff.1 hA)

variable {k m} in
/-- **Theorem 7.7: the `𝒜`-algebra structure of `[End^gr_{𝒜_{n+1}}(𝒱_{m,n})]`** (§7.1, "we shift
functors by shifting their values"; original: `CatSW.Vmn.theorem_7_7_algebraStructure`,
`Soergel/FidelityAbe.lean`): for every family of crossings `τ`, every graded strongly
equivariant functor `G` and `t ∈ ℤ`, `v^t · [G] = [G{t}]` in `EndGrK τ`, where `G{t}` is the
shift of `G` in `End^gr` (`= G ⊗ SVgr τ t`), whose underlying functor is `M ↦ G(M){t}`.  No
hypothesis beyond `k` a field (of the section; the statement itself holds by definition). -/
theorem theorem_7_7_algebraStructure {n : ℕ}
    (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)
    (t : ℤ) (G : EndGr (D τ)) :
    (T t : LA) • (MulOpposite.op (K0.mk G) : EndGrK τ) =
        MulOpposite.op (K0.mk ((CategoryTheory.shiftFunctor (EndGr (D τ)) t).obj G)) ∧
      (CategoryTheory.shiftFunctor (EndGr (D τ)) t).obj G = G ⊗ SVgr τ t ∧
      ∀ M : Vcat k n m,
        ((((CategoryTheory.shiftFunctor (EndGr (D τ)) t).obj G).obj.obj.G.obj M).obj) =
          (G.obj.obj.G.obj M).obj.shift t :=
  Vmn.theorem_7_7_algebraStructure τ t G

end Decat

/-! ## Proposition 7.6 and Corollary 7.8: quantum and classical Schur–Weyl duality
(no hypothesis; Proposition 7.6 is stated in §7.4, before Theorem 7.7) -/

section SchurWeyl

/-- **Proposition 7.6** (`prop:SW`; original: `CatSW.SW.proposition_7_6`).  For every commutative
`𝒜`-algebra `𝒜'` and `m ≤ n + 1`, the right action of the Hecke algebra is an isomorphism of
`𝒜'`-algebras `ρ_{𝒜'} : H_{𝒜'}^{op} ≃ End_{U̇_{𝒜'}}(V_{𝒜'}^{⊗ m})` (`H_{𝒜'}` the Hecke algebra over
`𝒜'` with parameter the image of `v`; `End_{U̇_{𝒜'}}` the endomorphisms commuting with the weight
projections and all divided powers).  No other hypothesis. -/
theorem proposition_7_6 (A' : Type*) [CommRing A'] [Algebra (LaurentPolynomial ℤ) A'] {n m : ℕ}
    (h : m ≤ n + 1) :
    ∃ e : (SW.Hecke A' (SW.vOf A') m)ᵐᵒᵖ ≃ₐ[A'] SW.udotCentralizer A' (SW.vOf A') n m,
      (e : (SW.Hecke A' (SW.vOf A') m)ᵐᵒᵖ →ₐ[A'] SW.udotCentralizer A' (SW.vOf A') n m) =
        SW.rhoU (SW.vOf A') :=
  SW.proposition_7_6 A' h

/-- **Proposition 7.6, general form** (original: `CatSW.SW.rhoU_bijective`): for every
commutative ring `A`, every unit `v ∈ A` and `m ≤ n + 1`, `ρ : H_A^{op} → End_{U̇_A}(V_A^{⊗ m})`
is bijective. -/
theorem proposition_7_6_general {A : Type*} [CommRing A] (v : Aˣ) {n m : ℕ} (h : m ≤ n + 1) :
    Function.Bijective
      (SW.rhoU (n := n) v : (SW.Hecke A v m)ᵐᵒᵖ → SW.udotCentralizer A v n m) :=
  SW.rhoU_bijective v h

/-- **Corollary 7.8 (1)** (`cor:SW`; original: `CatSW.SW.corollary_7_8_1`, from
`SW.rhoUqEquivComplex`): over `ℂ(v)` and for `m ≤ n + 1`, the right action gives an isomorphism
of `ℂ(v)`-algebras `H_{ℂ(v)}^{op} ≃ End_U(V_{ℂ(v)}^{⊗ m})`, `U = U_v(𝔰𝔩_{n+1})` (commuting with
all `E_i`, `F_i`, `K_i`). -/
theorem corollary_7_8_1 {n m : ℕ} (h : m ≤ n + 1) :
    ∃ e : (SW.Hecke (RatFunc ℂ) (SW.ratFuncV ℂ) m)ᵐᵒᵖ ≃ₐ[RatFunc ℂ]
        SW.uCentralizer (RatFunc ℂ) (SW.ratFuncV ℂ) n m,
      ∀ x, (e x : Module.End (RatFunc ℂ) (SW.Tensor (RatFunc ℂ) n m)) =
        SW.rho (SW.ratFuncV ℂ) x :=
  SW.corollary_7_8_1 h

/-- **Corollary 7.8 (2)** (`cor:SW`; original: `CatSW.SW.corollary_7_8_2`, from
`SW.groupAlgEquiv`, `SW.groupAlgEquiv_apply`): over any field `𝕜` and for `m ≤ n + 1`, place
permutations give an isomorphism of `𝕜`-algebras `𝕜[S_m]^{op} ≃ End_{U_𝕜}(V_𝕜^{⊗ m})`, `U_𝕜` the
specialization of Kostant's `ℤ`-form (commuting with all `e_i^{(r)}`, `f_i^{(r)}`,
`binom(h_i, r)`). -/
theorem corollary_7_8_2 (𝕜 : Type*) [Field 𝕜] {n m : ℕ} (h : m ≤ n + 1) :
    ∃ e : (MonoidAlgebra 𝕜 (Equiv.Perm (Fin m)))ᵐᵒᵖ ≃ₐ[𝕜] SW.kostantCentralizer 𝕜 n m,
      ∀ x, (e (MulOpposite.op x) : Module.End 𝕜 (SW.Tensor 𝕜 n m)) =
        (SW.placeAction 𝕜 n m x).unop :=
  SW.corollary_7_8_2 𝕜 h

end SchurWeyl

end Main

end CatSW

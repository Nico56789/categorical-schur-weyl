/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm69Basic
public import CategoricalSchurWeyl.Soergel.KLDatum

/-!
# Theorem 6.9 (`thm_fullness_Web`), part 3: images of diagrams with polynomials in their regions

Paper, `paper/main.tex` l. 3053–3056 (before `\label{thm_fullness_Web}`): "Allow a polynomial
`p ∈ R^{L(ν)}` in any region of a diagram labelled by a weight `ν` in the support. This means
that in this region we insert the endomorphism of the identity bimodule `R^{L(ν)}` given by
multiplication by `p`."

We define the class `PolyDiag μ μ' W W'` of bimodule maps `𝕍(W)1_μ ⟶ 𝕍(W')1_μ` (target `μ'`,
`VW k m μ μ' W`, Thm69Basic.lean) which are "linear combinations of images of diagrams with
polynomials allowed in their regions".  It is the smallest class

* containing the images under `𝕍_{m,n}` (Section 5.2, `sec:KL-action`) of the generating
  2-morphisms of `𝒜_{n+1}` (Definition 4.1, `2KM-alg`): the dot `x_i`, the crossing `τ_ij`, the
  cup `η_i`, the cap `ε_i` (constructors `dot`, `cross`, `cup`, `cap`);
* containing the images of the adjoined inverses (paper l. 1238: "the components of the inverses
  of the isomorphisms in the inversion relations"), i.e. the entries of the two-sided inverses of
  the images of `σ_ij` (`i ≠ j`) and of `ρ_{i,λ}` (both signs) — and only those (constructors
  `sigmaInv`, `rhoPosInv`, `rhoPosInvDot`, `rhoNegInv`, `rhoNegInvDot`; since two-sided inverses
  are unique, these are *the* images of the formal inverses);
* containing the multiplication by a polynomial `p ∈ R^{L(μ)}` on the identity bimodule
  `R^{L(μ)}` of a weight `μ` (constructor `poly`);
* closed under identities, vertical composition, horizontal composition with the identity of a
  word bimodule on either side (`whiskerLeft`, `whiskerRight`: together with `poly` this inserts a
  polynomial in an arbitrary region), the structural isomorphisms re-bracketing words
  (`assoc_*`, `leftUnit_*`, `rightUnit_*`), and `k`-linear combinations (`zero`, `add`, `smul`).

There is one constructor per generator of the free 2-category `TwoKM` (TwoKM/Defs.lean) plus `poly`
plus the closure operations, so that a 2-functor `𝕍 : 𝒜_{n+1} → 𝒮Bim_0` can later be compared
with the polynomial-free part.

All generators are given as the weight pieces `1_{μ'} 𝕍(c) 1_μ` of the global 2-morphisms `c`
between the global word bimodules (`VWmap c μ μ' = pieceMap (c ▷ 1_μ) μ'`): the dot `xGlobal`,
the Khovanov–Lauda crossing `τKL`, the cup `cupGlobal`, the cap `capGlobal` (whose weight pieces
are the paper's local formulas, see `xGlobal_piece`, `cupGlobal_piece`, `capGlobal_piece`,
KLCrossingGlobal.lean), and `σ_ij`, `ε_i (x_i F_i)^m`, `(F_i x_i)^m η_i` built from them exactly
as in Definition 4.2 (R4) (`sigmaB`, `capDotsB`, `cupDotsB`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory

namespace CatSW

universe u

namespace Vmn

open GrBimod WeakComp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-! ### Global 2-morphisms -/

variable (k m) in
/-- The polynomial `p ∈ R^{L(μ)}` as a global 2-morphism `𝟙 ⟶ 𝟙` (multiplication by the element
`p` of the factor `μ` of `AA`). -/
noncomputable def polyG (μ : WeakComp n m) (p : Rinv k m (L μ)) : 𝟙 (AA k n m) ⟶ 𝟙 (AA k n m) :=
  lmul (𝟙 (AA k n m)) (GrAlg.pi.single (fun ν : WeakComp n m => Rinv k m (L ν)) μ p)

variable (k n m) in
/-- `σ_ij = (F_i E_j ε_i) ∘ (F_i τ_ij F_i) ∘ (η_i E_j F_i) : E_j F_i ⇒ F_i E_j` (Definition 4.2
(R4)), globally. -/
noncomputable def sigmaB (i j : Fin n) :
    Ebimod k m j ≫ Fbimod k m i ⟶ Fbimod k m i ≫ Ebimod k m j :=
  (λ_ _).inv ≫ cupGlobal i ▷ (Ebimod k m j ≫ Fbimod k m i) ≫ (α_ _ _ _).hom ≫
    Fbimod k m i ◁ (α_ _ _ _).inv ≫ Fbimod k m i ◁ (τKL k n m i j ▷ Fbimod k m i) ≫
      Fbimod k m i ◁ (α_ _ _ _).hom ≫ Fbimod k m i ◁ Ebimod k m j ◁ capGlobal i ≫
        Fbimod k m i ◁ (ρ_ _).hom

variable (k m) in
/-- `ε_i ∘ (x_i F_i)^r : E_i F_i ⇒ 1`, globally. -/
noncomputable def capDotsB (i : Fin n) : ℕ → (Ebimod k m i ≫ Fbimod k m i ⟶ 𝟙 (AA k n m))
  | 0 => capGlobal i
  | r + 1 => xGlobal i ▷ Fbimod k m i ≫ capDotsB i r

variable (k m) in
/-- `(F_i x_i)^r ∘ η_i : 1 ⇒ F_i E_i`, globally. -/
noncomputable def cupDotsB (i : Fin n) : ℕ → (𝟙 (AA k n m) ⟶ Fbimod k m i ≫ Ebimod k m i)
  | 0 => cupGlobal i
  | r + 1 => cupDotsB i r ≫ Fbimod k m i ◁ xGlobal i

/-- `c ▷ 1_μ : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` for a global 2-morphism `c : 𝕍(W) ⟶ 𝕍(W')`. -/
noncomputable abbrev gcell {W W' : Word (Fin n)} (c : wordB k m W ⟶ wordB k m W')
    (μ : WeakComp n m) : wordB k m W ≫ Pw k μ ⟶ wordB k m W' ≫ Pw k μ :=
  c ▷ Pw k μ

/-- The weight piece `1_{μ'} 𝕍(c) 1_μ : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` of a global 2-morphism
`c : 𝕍(W) ⟶ 𝕍(W')`. -/
noncomputable def VWmap {W W' : Word (Fin n)} (c : wordB k m W ⟶ wordB k m W')
    (μ μ' : WeakComp n m) : VW k m μ μ' W ⟶ VW k m μ μ' W' :=
  pieceMap (c ▷ Pw k μ) μ'

/-- `1_{μ'} 𝕍(σ_ij) 1_μ`. -/
noncomputable abbrev sigmaV (μ μ' : WeakComp n m) (i j : Fin n) :
    VW k m μ μ' (.comp (.E j) (.F i)) ⟶ VW k m μ μ' (.comp (.F i) (.E j)) :=
  VWmap (W := .comp (.E j) (.F i)) (W' := .comp (.F i) (.E j)) (sigmaB k n m i j) μ μ'

/-- `1_{μ'} 𝕍(ε_i (x_i F_i)^r) 1_μ`. -/
noncomputable abbrev capDotsV (μ μ' : WeakComp n m) (i : Fin n) (r : ℕ) :
    VW k m μ μ' (.comp (.E i) (.F i)) ⟶ VW k m μ μ' .one :=
  VWmap (W := .comp (.E i) (.F i)) (W' := .one) (capDotsB k m i r) μ μ'

/-- `1_{μ'} 𝕍((F_i x_i)^r η_i) 1_μ`. -/
noncomputable abbrev cupDotsV (μ μ' : WeakComp n m) (i : Fin n) (r : ℕ) :
    VW k m μ μ' .one ⟶ VW k m μ μ' (.comp (.F i) (.E i)) :=
  VWmap (W := .one) (W' := .comp (.F i) (.E i)) (cupDotsB k m i r) μ μ'

/-- Horizontal composition `𝕍(U) ∘ h` (on the left), for `h : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` with target
`ν`, seen in the weight `μ'` (`𝕍(U)1_ν ⊗_{R^{L(ν)}} h`). -/
noncomputable def whL (U : Word (Fin n)) {μ ν : WeakComp n m} {W W' : Word (Fin n)}
    (h : VW k m μ ν W ⟶ VW k m μ ν W') (μ' : WeakComp n m) :
    VW k m μ μ' (.comp U W) ⟶ VW k m μ μ' (.comp U W') :=
  pieceMap ((α_ (wordB k m U) _ _).hom ≫ wordB k m U ◁ liftP ν h ≫ (α_ _ _ _).inv) μ'

/-- Horizontal composition `h ∘ 𝕍(U)` (on the right), for `h : 𝕍(W)1_ν ⟶ 𝕍(W')1_ν` with target
`ρ` and `U` starting at `μ` (`h ⊗_{R^{L(ν)}} 𝕍(U)1_μ`, through the realization `real`), seen in the
weight `μ'` (it is zero unless `μ' = ρ`). -/
noncomputable def whR (U : Word (Fin n)) {μ ν ρ : WeakComp n m} {W W' : Word (Fin n)}
    (h : VW k m ν ρ W ⟶ VW k m ν ρ W') (μ' : WeakComp n m) :
    VW k m μ μ' (.comp W U) ⟶ VW k m μ μ' (.comp W' U) :=
  pieceMap ((α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫ real (liftP ρ h) (wordB k m U ≫ Pw k μ) ≫
    (α_ _ _ _).inv) μ'

/-- `(s, γ)` is the two-sided inverse of the image of
`ρ_{i,μ} = (σ_ii ; ε_i (x_i F_i)^r)_{r < c} : E_i F_i ⇒ F_i E_i ⊕ 1^{⊕ c}` (case
`⟨μ, α_i^∨⟩ = c ≥ 0` of (R4); same shape as `KMData.IsRhoPosInverseAt`). -/
def IsRhoPosInvV (μ μ' : WeakComp n m) (i : Fin n) (c : ℕ)
    (s : VW k m μ μ' (.comp (.F i) (.E i)) ⟶ VW k m μ μ' (.comp (.E i) (.F i)))
    (γ : Fin c → (VW k m μ μ' .one ⟶ VW k m μ μ' (.comp (.E i) (.F i)))) : Prop :=
  sigmaV μ μ' i i ≫ s + ∑ r : Fin c, capDotsV μ μ' i r ≫ γ r = 𝟙 _ ∧
  s ≫ sigmaV μ μ' i i = 𝟙 _ ∧
  (∀ r : Fin c, s ≫ capDotsV μ μ' i r = 0) ∧
  (∀ r : Fin c, γ r ≫ sigmaV μ μ' i i = 0) ∧
  (∀ r r' : Fin c, γ r ≫ capDotsV μ μ' i r' = if r = r' then 𝟙 _ else 0)

/-- `(s, δ)` is the two-sided inverse of the image of
`ρ_{i,μ} = (σ_ii , (F_i x_i)^r η_i)_{r < c} : E_i F_i ⊕ 1^{⊕ c} ⇒ F_i E_i` (case
`⟨μ, α_i^∨⟩ = -c ≤ 0` of (R4); same shape as `KMData.IsRhoNegInverseAt`). -/
def IsRhoNegInvV (μ μ' : WeakComp n m) (i : Fin n) (c : ℕ)
    (s : VW k m μ μ' (.comp (.F i) (.E i)) ⟶ VW k m μ μ' (.comp (.E i) (.F i)))
    (δ : Fin c → (VW k m μ μ' (.comp (.F i) (.E i)) ⟶ VW k m μ μ' .one)) : Prop :=
  s ≫ sigmaV μ μ' i i + ∑ r : Fin c, δ r ≫ cupDotsV μ μ' i r = 𝟙 _ ∧
  sigmaV μ μ' i i ≫ s = 𝟙 _ ∧
  (∀ r : Fin c, sigmaV μ μ' i i ≫ δ r = 0) ∧
  (∀ r : Fin c, cupDotsV μ μ' i r ≫ s = 0) ∧
  (∀ r r' : Fin c, cupDotsV μ μ' i r ≫ δ r' = if r = r' then 𝟙 _ else 0)

variable (k m) in
/-- **Linear combinations of images of diagrams with polynomials in their regions** (paper,
l. 3053–3062): the class of bimodule maps `𝕍_{m,n}(W)1_μ ⟶ 𝕍_{m,n}(W')1_μ` (target `μ'`)
generated as explained in the module docstring. -/
inductive PolyDiag : ∀ (μ μ' : WeakComp n m) (W W' : Word (Fin n)),
    (VW k m μ μ' W ⟶ VW k m μ μ' W') → Prop
  /-- the image of the dot `x_i` -/
  | dot (μ μ' : WeakComp n m) (i : Fin n) : PolyDiag μ μ' (.E i) (.E i) (VWmap (W := .E i) (W' := .E i) (xGlobal i) μ μ')
  /-- the image of the crossing `τ_ij` -/
  | cross (μ μ' : WeakComp n m) (i j : Fin n) :
      PolyDiag μ μ' (.comp (.E i) (.E j)) (.comp (.E j) (.E i)) (VWmap (W := .comp (.E i) (.E j)) (W' := .comp (.E j) (.E i))
        (τKL k n m i j) μ μ')
  /-- the image of the cup `η_i` -/
  | cup (μ μ' : WeakComp n m) (i : Fin n) :
      PolyDiag μ μ' .one (.comp (.F i) (.E i)) (VWmap (W := .one) (W' := .comp (.F i) (.E i)) (cupGlobal i) μ μ')
  /-- the image of the cap `ε_i` -/
  | cap (μ μ' : WeakComp n m) (i : Fin n) :
      PolyDiag μ μ' (.comp (.E i) (.F i)) .one (VWmap (W := .comp (.E i) (.F i)) (W' := .one) (capGlobal i) μ μ')
  /-- the image of `σ_ij⁻¹` (`i ≠ j`) -/
  | sigmaInv (μ μ' : WeakComp n m) (i j : Fin n) (hij : i ≠ j)
      (s : VW k m μ μ' (.comp (.F i) (.E j)) ⟶ VW k m μ μ' (.comp (.E j) (.F i)))
      (h₁ : sigmaV μ μ' i j ≫ s = 𝟙 _)
      (h₂ : s ≫ sigmaV μ μ' i j = 𝟙 _) :
      PolyDiag μ μ' (.comp (.F i) (.E j)) (.comp (.E j) (.F i)) s
  /-- the image of the entry `F_i E_i ⇒ E_i F_i` of `ρ_{i,μ}⁻¹`, `⟨μ, α_i^∨⟩ = c ≥ 0` -/
  | rhoPosInv (μ μ' : WeakComp n m) (i : Fin n) (c : ℕ) (hc : pairing (ofComp μ) i = c)
      (s : VW k m μ μ' (.comp (.F i) (.E i)) ⟶ VW k m μ μ' (.comp (.E i) (.F i)))
      (γ : Fin c → (VW k m μ μ' .one ⟶ VW k m μ μ' (.comp (.E i) (.F i))))
      (hinv : IsRhoPosInvV μ μ' i c s γ) :
      PolyDiag μ μ' (.comp (.F i) (.E i)) (.comp (.E i) (.F i)) s
  /-- the image of the entries `1 ⇒ E_i F_i` of `ρ_{i,μ}⁻¹`, `⟨μ, α_i^∨⟩ = c ≥ 0` -/
  | rhoPosInvDot (μ μ' : WeakComp n m) (i : Fin n) (c : ℕ) (hc : pairing (ofComp μ) i = c)
      (s : VW k m μ μ' (.comp (.F i) (.E i)) ⟶ VW k m μ μ' (.comp (.E i) (.F i)))
      (γ : Fin c → (VW k m μ μ' .one ⟶ VW k m μ μ' (.comp (.E i) (.F i))))
      (hinv : IsRhoPosInvV μ μ' i c s γ) (r : Fin c) :
      PolyDiag μ μ' .one (.comp (.E i) (.F i)) (γ r)
  /-- the image of the entry `F_i E_i ⇒ E_i F_i` of `ρ_{i,μ}⁻¹`, `⟨μ, α_i^∨⟩ = -c ≤ 0` -/
  | rhoNegInv (μ μ' : WeakComp n m) (i : Fin n) (c : ℕ) (hc : pairing (ofComp μ) i = -(c : ℤ))
      (s : VW k m μ μ' (.comp (.F i) (.E i)) ⟶ VW k m μ μ' (.comp (.E i) (.F i)))
      (δ : Fin c → (VW k m μ μ' (.comp (.F i) (.E i)) ⟶ VW k m μ μ' .one))
      (hinv : IsRhoNegInvV μ μ' i c s δ) :
      PolyDiag μ μ' (.comp (.F i) (.E i)) (.comp (.E i) (.F i)) s
  /-- the image of the entries `F_i E_i ⇒ 1` of `ρ_{i,μ}⁻¹`, `⟨μ, α_i^∨⟩ = -c ≤ 0` -/
  | rhoNegInvDot (μ μ' : WeakComp n m) (i : Fin n) (c : ℕ) (hc : pairing (ofComp μ) i = -(c : ℤ))
      (s : VW k m μ μ' (.comp (.F i) (.E i)) ⟶ VW k m μ μ' (.comp (.E i) (.F i)))
      (δ : Fin c → (VW k m μ μ' (.comp (.F i) (.E i)) ⟶ VW k m μ μ' .one))
      (hinv : IsRhoNegInvV μ μ' i c s δ) (r : Fin c) :
      PolyDiag μ μ' (.comp (.F i) (.E i)) .one (δ r)
  /-- a polynomial `p ∈ R^{L(μ)}` in the region of weight `μ` (multiplication by `p` on the
  identity bimodule `R^{L(μ)}`) -/
  | poly (μ μ' : WeakComp n m) (p : Rinv k m (L μ)) :
      PolyDiag μ μ' .one .one (VWmap (W := .one) (W' := .one) (polyG k m μ p) μ μ')
  /-- identities -/
  | id (μ μ' : WeakComp n m) (W : Word (Fin n)) : PolyDiag μ μ' W W (𝟙 _)
  /-- vertical composition -/
  | comp {μ μ' : WeakComp n m} {W W' W'' : Word (Fin n)} {a : VW k m μ μ' W ⟶ VW k m μ μ' W'}
      {b : VW k m μ μ' W' ⟶ VW k m μ μ' W''} :
      PolyDiag μ μ' W W' a → PolyDiag μ μ' W' W'' b → PolyDiag μ μ' W W'' (a ≫ b)
  /-- horizontal composition with `𝕍(U)` on the left -/
  | whiskerLeft {μ ν : WeakComp n m} {W W' : Word (Fin n)} (U : Word (Fin n))
      {h : VW k m μ ν W ⟶ VW k m μ ν W'} (μ' : WeakComp n m) :
      PolyDiag μ ν W W' h → PolyDiag μ μ' (.comp U W) (.comp U W') (whL U h μ')
  /-- horizontal composition with `𝕍(U)` on the right -/
  | whiskerRight {μ ν ρ : WeakComp n m} {W W' : Word (Fin n)} (U : Word (Fin n))
      {h : VW k m ν ρ W ⟶ VW k m ν ρ W'} (μ' : WeakComp n m) :
      PolyDiag ν ρ W W' h → PolyDiag μ μ' (.comp W U) (.comp W' U) (whR (μ := μ) U h μ')
  /-- re-bracketing `(A B) C → A (B C)` -/
  | assoc_hom (μ μ' : WeakComp n m) (A B C : Word (Fin n)) :
      PolyDiag μ μ' (.comp (.comp A B) C) (.comp A (.comp B C))
        (VWmap (W := .comp (.comp A B) C) (W' := .comp A (.comp B C))
          (α_ (wordB k m A) (wordB k m B) (wordB k m C)).hom μ μ')
  /-- re-bracketing `A (B C) → (A B) C` -/
  | assoc_inv (μ μ' : WeakComp n m) (A B C : Word (Fin n)) :
      PolyDiag μ μ' (.comp A (.comp B C)) (.comp (.comp A B) C)
        (VWmap (W := .comp A (.comp B C)) (W' := .comp (.comp A B) C)
          (α_ (wordB k m A) (wordB k m B) (wordB k m C)).inv μ μ')
  | leftUnit_hom (μ μ' : WeakComp n m) (W : Word (Fin n)) :
      PolyDiag μ μ' (.comp .one W) W
        (VWmap (W := .comp .one W) (W' := W) (λ_ (wordB k m W)).hom μ μ')
  | leftUnit_inv (μ μ' : WeakComp n m) (W : Word (Fin n)) :
      PolyDiag μ μ' W (.comp .one W)
        (VWmap (W := W) (W' := .comp .one W) (λ_ (wordB k m W)).inv μ μ')
  | rightUnit_hom (μ μ' : WeakComp n m) (W : Word (Fin n)) :
      PolyDiag μ μ' (.comp W .one) W
        (VWmap (W := .comp W .one) (W' := W) (ρ_ (wordB k m W)).hom μ μ')
  | rightUnit_inv (μ μ' : WeakComp n m) (W : Word (Fin n)) :
      PolyDiag μ μ' W (.comp W .one)
        (VWmap (W := W) (W' := .comp W .one) (ρ_ (wordB k m W)).inv μ μ')
  /-- zero -/
  | zero (μ μ' : WeakComp n m) (W W' : Word (Fin n)) : PolyDiag μ μ' W W' 0
  /-- sums -/
  | add {μ μ' : WeakComp n m} {W W' : Word (Fin n)} {a b : VW k m μ μ' W ⟶ VW k m μ μ' W'} :
      PolyDiag μ μ' W W' a → PolyDiag μ μ' W W' b → PolyDiag μ μ' W W' (a + b)
  /-- scalar multiples -/
  | smul {μ μ' : WeakComp n m} {W W' : Word (Fin n)} {a : VW k m μ μ' W ⟶ VW k m μ μ' W'}
      (c : k) : PolyDiag μ μ' W W' a → PolyDiag μ μ' W W' (c • a)

namespace PolyDiag

lemma sum {μ μ' : WeakComp n m} {W W' : Word (Fin n)} {ι : Type*} (t : Finset ι)
    {a : ι → (VW k m μ μ' W ⟶ VW k m μ μ' W')} (h : ∀ i ∈ t, PolyDiag k m μ μ' W W' (a i)) :
    PolyDiag k m μ μ' W W' (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PolyDiag.zero μ μ' W W'
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end PolyDiag

end Vmn

end CatSW

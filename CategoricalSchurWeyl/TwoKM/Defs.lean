/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.DoubleCentralizer.LocalFullness
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# The 2-Kac–Moody algebra `𝒜_{n+1}` (Definition 4.1 of the paper)

We construct the 2-Kac–Moody algebra `𝒜_{n+1} = 𝒜(𝔰𝔩_{n+1})` over a commutative ring `k` as a
bicategory `CatSW.TwoKM k n Λ α pairing` whose hom-categories are `k`-linear, by generators and
relations, following the pattern of Mathlib's `CategoryTheory.FreeBicategory`.

## Parameters

* `k` : the commutative ground ring;
* `n` : the Dynkin diagram is `A_n`, with vertex set `I = Fin n` (the paper's `{1, …, n}`,
  shifted by one), `j = i + 1` meaning `j.val = i.val + 1`;
* `Λ` : the weight lattice `P` (an additive commutative group), with simple roots
  `α : Fin n → Λ` and the pairing `pairing lam i = ⟨lam, α_i^∨⟩`.  These are the same parameters
  as in `CatSW.KMData.IsTwoRep` (Definition 4.2).  For the lattice used in the rest of the
  project (`Vmn.Wt n = ℤ^{n+1}`) see `TwoKM/Sl.lean`.

## The presentation

* **Objects**: the weights `lam : Λ`.
* **1-morphisms** `lam ⟶ mu`: words `W` in the letters `E_i`, `F_i` (`CatSW.Word`, bracketed)
  with `lam + W.shift α = mu`, where `E_i` shifts by `α_i` and `F_i` by `-α_i`.  As in
  `CatSW.Word`, the word `.comp W W'` is the paper's `W W'` (first `W'`, then `W`), so Mathlib's
  composition `f ≫ g` (first `f`) has word `.comp g f`.  The generating 1-morphisms
  `E_i 1_λ : λ → λ + α_i`, `F_i 1_λ : λ → λ - α_i` are `TwoKM.E i lam`, `TwoKM.F i lam`.
* **2-morphisms**: the quotient of the type `TwoKM.Pre` of formal expressions (built from
  identities, vertical composition, whiskerings, formal associators and unitors, `0`, `+`,
  scalar multiplication, and the generating 2-morphisms) by the relation `TwoKM.Rel`, which
  contains
  - the axioms of a bicategory (copied from `FreeBicategory.Rel`),
  - the axioms of a `k`-linear category with `k`-bilinear composition and `k`-linear
    whiskerings,
  - the relations of Definition 4.1: quiver Hecke relations, adjunction relations, and the
    inversion relations.

The generating 2-morphisms are those of Definition 4.1: the dot `x_i : E_i 1_λ ⇒ E_i 1_λ`, the
crossing `τ_ij : E_i E_j 1_λ ⇒ E_j E_i 1_λ`, the cup `η_i : 1_λ ⇒ F_i E_i 1_λ` and the cap
`ε_i : E_i F_i 1_λ ⇒ 1_λ`, together with — as the paper says, "we include among the
generating 2-morphisms the components of the inverses of the isomorphisms in the inversion
relations" — formal inverses:

* `sigmaInv i j lam` (`i ≠ j`), the inverse of `σ_ij : E_j F_i 1_λ ⇒ F_i E_j 1_λ`;
* `rhoInv i lam : F_i E_i 1_λ ⇒ E_i F_i 1_λ`, the `σ_ii`-component of `ρ_{i,λ}^{-1}`;
* `rhoInvPos i lam m : 1_λ ⇒ E_i F_i 1_λ` (`m < ⟨λ, α_i^∨⟩`), the other components of
  `ρ_{i,λ}^{-1}` when `⟨λ, α_i^∨⟩ ≥ 0`;
* `rhoInvNeg i lam m : F_i E_i 1_λ ⇒ 1_λ` (`m < -⟨λ, α_i^∨⟩`), the other components of
  `ρ_{i,λ}^{-1}` when `⟨λ, α_i^∨⟩ ≤ 0`.

"`ρ` is invertible" is then the set of relations saying that the matrix of these generators is a
two-sided inverse of the matrix `ρ_{i,λ}` (exactly as in `KMData.RhoPosInvertibleAt`,
`KMData.RhoNegInvertibleAt`).  When `⟨λ, α_i^∨⟩ = 0` both cases apply; they share the generator
`rhoInv i lam` (both say that it is the inverse of `σ_ii`, and inverses are unique, so this is
equivalent to the paper's presentation with two generators).

## Deviations from the paper, and why they are harmless

* **Bicategory instead of strict 2-category.** 1-morphisms are *bracketed* words, and the
  associators and unitors are formal invertible 2-cells, subject to the bicategory axioms (as
  in `FreeBicategory`).  By the coherence theorem (`Mathlib.CategoryTheory.Bicategory.Coherence`)
  this bicategory is biequivalent to the strict 2-category with 1-morphisms the unbracketed
  words; in particular a strict 2-functor out of the paper's `𝒜_{n+1}` is the same as a
  pseudofunctor out of `TwoKM` whose structure isomorphisms are identities (as for
  `CatSW.TwoKM.lift`, whose `mapId`, `mapComp` are identities).
* **No formal direct sums of 1-morphisms.** The paper's `𝒜_{n+1}` is "additive": its
  1-morphisms are formal direct sums of words.  We do not include these sums: a `k`-linear
  2-functor into a 2-category of additive `k`-linear categories extends uniquely (up to unique
  isomorphism) to the additive envelope (matrices of 2-morphisms), so 2-representations of the
  two versions are the same.  In the inversion relations, the direct sums
  `F_i E_i 1_λ ⊕ 1_λ^{⊕ c}` are replaced by the equivalent equations on the matrix entries.
* The weight lattice is an arbitrary additive group `Λ` with arbitrary `α`, `pairing` (the
  presentation does not need the Cartan matrix relations).

## Main definitions

* `CatSW.TwoKM k n Λ α pairing` : the type of objects (a type synonym for `Λ`);
* `CatSW.TwoKM.Pre`, `CatSW.TwoKM.Rel` : the formal 2-morphisms and the relations;
* `CatSW.TwoKM.bicategory` : the `Bicategory` instance;
* `CatSW.TwoKM.preadditive`, `CatSW.TwoKM.linear` : `Preadditive` and `Linear k` structures on
  the hom-categories, and `whiskerLeft_add`, `whiskerLeft_smul`, `whiskerRight_add`,
  `whiskerRight_smul` (linearity of whiskering);
* the generators `TwoKM.E`, `TwoKM.F`, `TwoKM.x`, `TwoKM.τ`, `TwoKM.η`, `TwoKM.ε`, `TwoKM.σInv`,
  `TwoKM.ρInv`, `TwoKM.ρInvPos`, `TwoKM.ρInvNeg` as 1- and 2-morphisms of the bicategory;
* `TwoKM.adjunction` : the adjunction `E_i 1_λ ⊣ F_i 1_{λ+α_i}` in `𝒜_{n+1}` (its triangle
  identities are the adjunction relations of Definition 4.1);
* `TwoKM.mk_eq_of_rel` : the relations hold in `𝒜_{n+1}`.

The 2-representation attached to a datum satisfying Definition 4.2 is constructed in
`TwoKM/Lift.lean`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory

universe w u

/-- The 2-Kac–Moody algebra `𝒜_{n+1}` (Definition 4.1): the type of objects, which are the
weights `lam : Λ`.  The bicategory structure is `CatSW.TwoKM.bicategory`. -/
@[nolint unusedArguments]
def TwoKM (k : Type w) [CommRing k] (n : ℕ) (Λ : Type u) [AddCommGroup Λ] (_α : Fin n → Λ)
    (_pairing : Λ → Fin n → ℤ) : Type u :=
  Λ

namespace TwoKM

variable {n : ℕ} {Λ : Type u} [AddCommGroup Λ]

@[simp] lemma shift_one (α : Fin n → Λ) : Word.shift α (.one : Word (Fin n)) = 0 := rfl
@[simp] lemma shift_E (α : Fin n → Λ) (i : Fin n) : Word.shift α (.E i : Word (Fin n)) = α i := rfl
@[simp] lemma shift_F (α : Fin n → Λ) (i : Fin n) :
    Word.shift α (.F i : Word (Fin n)) = -α i := rfl
@[simp] lemma shift_comp (α : Fin n → Λ) (W W' : Word (Fin n)) :
    Word.shift α (.comp W W') = W.shift α + W'.shift α := rfl

variable (k : Type w) [CommRing k] (α : Fin n → Λ) (pairing : Λ → Fin n → ℤ)

/-- Formal 2-morphisms of `𝒜_{n+1}`.  `Pre k α pairing lam W W'` is the type of formal
expressions for 2-morphisms `W 1_λ ⇒ W' 1_λ` (the source weight `lam` is the weight of the
rightmost region; the target weight `lam + W.shift α` is determined by it).

In Mathlib's notation (`f ≫ g` = first `f`):
`whiskerLeft U hU p` is `U ◁ p` (the paper's `p U`), `whiskerRight U p` is `p ▷ U` (the paper's
`U p`), `assoc lam f g h` is `(α_ f g h).hom : (f ≫ g) ≫ h ⟶ f ≫ (g ≫ h)`,
`leftUnitor lam f : 𝟙 ≫ f ⟶ f`, `rightUnitor lam f : f ≫ 𝟙 ⟶ f`. -/
inductive Pre : Λ → Word (Fin n) → Word (Fin n) → Type (max w u)
  /-- identity 2-morphism -/
  | id (a : Λ) (W : Word (Fin n)) : Pre a W W
  /-- vertical composition (first `p`, then `q`) -/
  | vcomp {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} (p : Pre a W₁ W₂) (q : Pre a W₂ W₃) : Pre a W₁ W₃
  /-- `U ◁ p` (paper: `p U`), where `U : a ⟶ b` -/
  | whiskerLeft {a b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b) {W W' : Word (Fin n)}
      (p : Pre b W W') : Pre a (.comp W U) (.comp W' U)
  /-- `p ▷ U` (paper: `U p`) -/
  | whiskerRight {a : Λ} {W W' : Word (Fin n)} (U : Word (Fin n)) (p : Pre a W W') :
      Pre a (.comp U W) (.comp U W')
  /-- formal associator `(f ≫ g) ≫ h ⟶ f ≫ (g ≫ h)` -/
  | assoc (a : Λ) (f g h : Word (Fin n)) : Pre a (.comp h (.comp g f)) (.comp (.comp h g) f)
  /-- formal inverse associator -/
  | assocInv (a : Λ) (f g h : Word (Fin n)) : Pre a (.comp (.comp h g) f) (.comp h (.comp g f))
  /-- formal left unitor `𝟙 ≫ f ⟶ f` -/
  | leftUnitor (a : Λ) (f : Word (Fin n)) : Pre a (.comp f .one) f
  /-- formal inverse left unitor -/
  | leftUnitorInv (a : Λ) (f : Word (Fin n)) : Pre a f (.comp f .one)
  /-- formal right unitor `f ≫ 𝟙 ⟶ f` -/
  | rightUnitor (a : Λ) (f : Word (Fin n)) : Pre a (.comp .one f) f
  /-- formal inverse right unitor -/
  | rightUnitorInv (a : Λ) (f : Word (Fin n)) : Pre a f (.comp .one f)
  /-- the zero 2-morphism -/
  | zero (a : Λ) (W W' : Word (Fin n)) : Pre a W W'
  /-- sum of 2-morphisms -/
  | add {a : Λ} {W W' : Word (Fin n)} (p q : Pre a W W') : Pre a W W'
  /-- scalar multiple of a 2-morphism -/
  | smul {a : Λ} {W W' : Word (Fin n)} (c : k) (p : Pre a W W') : Pre a W W'
  /-- the dot `x_i : E_i 1_λ ⇒ E_i 1_λ` -/
  | dot (i : Fin n) (a : Λ) : Pre a (.E i) (.E i)
  /-- the crossing `τ_ij : E_i E_j 1_λ ⇒ E_j E_i 1_λ` -/
  | cross (i j : Fin n) (a : Λ) : Pre a (.comp (.E i) (.E j)) (.comp (.E j) (.E i))
  /-- the cup `η_i : 1_λ ⇒ F_i E_i 1_λ` -/
  | cup (i : Fin n) (a : Λ) : Pre a .one (.comp (.F i) (.E i))
  /-- the cap `ε_i : E_i F_i 1_λ ⇒ 1_λ` -/
  | cap (i : Fin n) (a : Λ) : Pre a (.comp (.E i) (.F i)) .one
  /-- the formal inverse `F_i E_j 1_λ ⇒ E_j F_i 1_λ` of `σ_ij` (`i ≠ j`) -/
  | sigmaInv (i j : Fin n) (hij : i ≠ j) (a : Λ) : Pre a (.comp (.F i) (.E j)) (.comp (.E j) (.F i))
  /-- the `σ_ii`-component `F_i E_i 1_λ ⇒ E_i F_i 1_λ` of the formal inverse of `ρ_{i,λ}` -/
  | rhoInv (i : Fin n) (a : Λ) : Pre a (.comp (.F i) (.E i)) (.comp (.E i) (.F i))
  /-- the `m`-th component `1_λ ⇒ E_i F_i 1_λ` of the formal inverse of `ρ_{i,λ}`, when
  `⟨λ, α_i^∨⟩ ≥ 0` (`m < ⟨λ, α_i^∨⟩`) -/
  | rhoInvPos (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (pairing a i).toNat) :
      Pre a .one (.comp (.E i) (.F i))
  /-- the `m`-th component `F_i E_i 1_λ ⇒ 1_λ` of the formal inverse of `ρ_{i,λ}`, when
  `⟨λ, α_i^∨⟩ ≤ 0` (`m < -⟨λ, α_i^∨⟩`) -/
  | rhoInvNeg (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (-pairing a i).toNat) :
      Pre a (.comp (.F i) (.E i)) .one

namespace Pre

variable {k α pairing}

/-- Local notation for vertical composition of formal 2-morphisms (first `p`, then `q`). -/
local infixr:80 " ⊚ " => Pre.vcomp

/-- difference of formal 2-morphisms -/
def sub {a : Λ} {W W' : Word (Fin n)} (p q : Pre k α pairing a W W') : Pre k α pairing a W W' :=
  .add p (.smul (-1) q)

/-- `x_i 1_{E_j} : E_i E_j 1_λ ⇒ E_i E_j 1_λ` (the dot on the strand `i`, which is applied
last) -/
def xL (i j : Fin n) (a : Λ) : Pre k α pairing a (.comp (.E i) (.E j)) (.comp (.E i) (.E j)) :=
  .whiskerLeft (.E j) rfl (.dot i (a + α j))

/-- `1_{E_i} x_j : E_i E_j 1_λ ⇒ E_i E_j 1_λ` (the dot on the strand `j`, which is applied
first) -/
def xR (i j : Fin n) (a : Λ) : Pre k α pairing a (.comp (.E i) (.E j)) (.comp (.E i) (.E j)) :=
  .whiskerRight (.E i) (.dot j a)

/-- The left-hand side `τ_jk 1_{E_i} ∘ 1_{E_j} τ_ik ∘ τ_ij 1_{E_k}` of the braid relation
(R3)(3), as a formal 2-morphism `(E_i E_j) E_k 1_λ ⇒ (E_k E_j) E_i 1_λ`. -/
def braidL (i j l : Fin n) (a : Λ) :
    Pre k α pairing a (.comp (.comp (.E i) (.E j)) (.E l)) (.comp (.comp (.E l) (.E j)) (.E i)) :=
  .whiskerLeft (.E l) rfl (.cross i j (a + α l)) ⊚ .assocInv a (.E l) (.E i) (.E j) ⊚
    .whiskerRight (.E j) (.cross i l a) ⊚ .assoc a (.E i) (.E l) (.E j) ⊚
    .whiskerLeft (.E i) rfl (.cross j l (a + α i))

/-- The right-hand side `1_{E_k} τ_ij ∘ τ_ik 1_{E_j} ∘ 1_{E_i} τ_jk` of the braid relation
(R3)(3), as a formal 2-morphism `(E_i E_j) E_k 1_λ ⇒ (E_k E_j) E_i 1_λ`. -/
def braidR (i j l : Fin n) (a : Λ) :
    Pre k α pairing a (.comp (.comp (.E i) (.E j)) (.E l)) (.comp (.comp (.E l) (.E j)) (.E i)) :=
  .assocInv a (.E l) (.E j) (.E i) ⊚ .whiskerRight (.E i) (.cross j l a) ⊚
    .assoc a (.E j) (.E l) (.E i) ⊚ .whiskerLeft (.E j) rfl (.cross i l (a + α j)) ⊚
    .assocInv a (.E j) (.E i) (.E l) ⊚ .whiskerRight (.E l) (.cross i j a) ⊚
    .assoc a (.E i) (.E j) (.E l)

/-- The zigzag `(ε_i E_i) ∘ (E_i η_i) : E_i 1_λ ⇒ E_i 1_λ` (first adjunction relation); `b` is
the weight `λ + α_i` (any representative). -/
def zigzagE (i : Fin n) (a b : Λ) (h : a + α i = b) : Pre k α pairing a (.E i) (.E i) :=
  .leftUnitorInv a (.E i) ⊚ .whiskerRight (.E i) (.cup i a) ⊚ .assoc a (.E i) (.F i) (.E i) ⊚
    .whiskerLeft (.E i) h (.cap i b) ⊚ .rightUnitor a (.E i)

/-- The zigzag `(F_i ε_i) ∘ (η_i F_i) : F_i 1_λ ⇒ F_i 1_λ` (second adjunction relation); `b` is
the weight `λ - α_i` (any representative). -/
def zigzagF (i : Fin n) (a b : Λ) (h : a + -α i = b) : Pre k α pairing a (.F i) (.F i) :=
  .rightUnitorInv a (.F i) ⊚ .whiskerLeft (.F i) h (.cup i b) ⊚
    .assocInv a (.F i) (.E i) (.F i) ⊚ .whiskerRight (.F i) (.cap i a) ⊚ .leftUnitor a (.F i)

/-- `σ_ij := F_i E_j ε_i ∘ F_i τ_ij F_i ∘ η_i E_j F_i : E_j F_i 1_λ ⇒ F_i E_j 1_λ`
(Definition 4.1 / 4.2 (R4)), as a formal 2-morphism. -/
def sigma (i j : Fin n) (a : Λ) :
    Pre k α pairing a (.comp (.E j) (.F i)) (.comp (.F i) (.E j)) :=
  .rightUnitorInv a (.comp (.E j) (.F i)) ⊚
    .whiskerLeft (.comp (.E j) (.F i)) rfl (.cup i (a + (α j + -α i))) ⊚
    .assocInv a (.comp (.E j) (.F i)) (.E i) (.F i) ⊚
    .whiskerRight (.F i) (.assoc a (.F i) (.E j) (.E i)) ⊚
    .whiskerRight (.F i) (.whiskerLeft (.F i) rfl (.cross i j (a + -α i))) ⊚
    .whiskerRight (.F i) (.assocInv a (.F i) (.E i) (.E j)) ⊚
    .whiskerRight (.F i) (.whiskerRight (.E j) (.cap i a)) ⊚
    .whiskerRight (.F i) (.leftUnitor a (.E j))

/-- `ε_i ∘ (x_i F_i)^{∘ m} : E_i F_i 1_λ ⇒ 1_λ`, a cap with `m` dots. -/
def capDots (i : Fin n) (a : Λ) : ℕ → Pre k α pairing a (.comp (.E i) (.F i)) .one
  | 0 => .cap i a
  | m + 1 => .whiskerLeft (.F i) rfl (.dot i (a + -α i)) ⊚ capDots i a m

/-- `(F_i x_i)^{∘ m} ∘ η_i : 1_λ ⇒ F_i E_i 1_λ`, a cup with `m` dots. -/
def cupDots (i : Fin n) (a : Λ) : ℕ → Pre k α pairing a .one (.comp (.F i) (.E i))
  | 0 => .cup i a
  | m + 1 => cupDots i a m ⊚ .whiskerRight (.F i) (.dot i a)

/-- A finite sum `∑_{m < c} f m` of formal 2-morphisms. -/
def finSum {a : Λ} {W W' : Word (Fin n)} :
    (c : ℕ) → (Fin c → Pre k α pairing a W W') → Pre k α pairing a W W'
  | 0, _ => .zero a W W'
  | c + 1, f => .add (finSum c fun m => f m.castSucc) (f (Fin.last c))

/-- The Kronecker delta `δ_{m m'} 1_{1_λ}`. -/
def delta (a : Λ) (m m' : ℕ) : Pre k α pairing a .one .one :=
  if m = m' then .id a .one else .zero a .one .one

end Pre

/-- Local notation for vertical composition of formal 2-morphisms (first `p`, then `q`). -/
local infixr:80 " ⊚ " => Pre.vcomp

/-- The relations between formal 2-morphisms: the axioms of a bicategory, of `k`-linearity, and
the relations of Definition 4.1 (quiver Hecke, adjunction and inversion relations).  The
quotient by the equivalence relation generated by `Rel` gives the 2-morphisms of `𝒜_{n+1}`.

The names of the constructors of Definition 4.1 follow the fields of `KMData.IsTwoRep`. -/
inductive Rel : {a : Λ} → {W W' : Word (Fin n)} → Pre k α pairing a W W' →
    Pre k α pairing a W W' → Prop
  -- ### Congruence
  | vcomp_right {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} (p : Pre k α pairing a W₁ W₂)
      {q q' : Pre k α pairing a W₂ W₃} : Rel q q' → Rel (p ⊚ q) (p ⊚ q')
  | vcomp_left {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} {p p' : Pre k α pairing a W₁ W₂}
      (q : Pre k α pairing a W₂ W₃) : Rel p p' → Rel (p ⊚ q) (p' ⊚ q)
  | whiskerLeft_congr {a b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b) {W W' : Word (Fin n)}
      {p p' : Pre k α pairing b W W'} : Rel p p' → Rel (.whiskerLeft U hU p) (.whiskerLeft U hU p')
  | whiskerRight_congr {a : Λ} (U : Word (Fin n)) {W W' : Word (Fin n)}
      {p p' : Pre k α pairing a W W'} : Rel p p' → Rel (.whiskerRight U p) (.whiskerRight U p')
  | add_congr_left {a : Λ} {W W' : Word (Fin n)} {p p' : Pre k α pairing a W W'}
      (q : Pre k α pairing a W W') : Rel p p' → Rel (.add p q) (.add p' q)
  | add_congr_right {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W')
      {q q' : Pre k α pairing a W W'} : Rel q q' → Rel (.add p q) (.add p q')
  | smul_congr {a : Λ} {W W' : Word (Fin n)} (c : k) {p p' : Pre k α pairing a W W'} :
      Rel p p' → Rel (.smul c p) (.smul c p')
  -- ### Axioms of a bicategory (as in `FreeBicategory.Rel`)
  | id_comp {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') : Rel (.id a W ⊚ p) p
  | comp_id {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') : Rel (p ⊚ .id a W') p
  | assoc_comp {a : Λ} {W₁ W₂ W₃ W₄ : Word (Fin n)} (p : Pre k α pairing a W₁ W₂)
      (q : Pre k α pairing a W₂ W₃) (r : Pre k α pairing a W₃ W₄) :
      Rel ((p ⊚ q) ⊚ r) (p ⊚ (q ⊚ r))
  | whiskerLeft_id {a b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b) (W : Word (Fin n)) :
      Rel (.whiskerLeft U hU (.id b W)) (.id a (.comp W U))
  | whiskerLeft_comp {a b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b)
      {W₁ W₂ W₃ : Word (Fin n)} (p : Pre k α pairing b W₁ W₂) (q : Pre k α pairing b W₂ W₃) :
      Rel (.whiskerLeft U hU (p ⊚ q)) (.whiskerLeft U hU p ⊚ .whiskerLeft U hU q)
  | id_whiskerLeft {a : Λ} (h : a + Word.shift α .one = a) {W W' : Word (Fin n)}
      (p : Pre k α pairing a W W') :
      Rel (.whiskerLeft .one h p) (.leftUnitor a W ⊚ p ⊚ .leftUnitorInv a W')
  | comp_whiskerLeft {a b c : Λ} (f g : Word (Fin n)) (hf : a + f.shift α = b)
      (hg : b + g.shift α = c) (hfg : a + (Word.comp g f).shift α = c) {W W' : Word (Fin n)}
      (p : Pre k α pairing c W W') :
      Rel (.whiskerLeft (.comp g f) hfg p)
        (.assoc a f g W ⊚ .whiskerLeft f hf (.whiskerLeft g hg p) ⊚ .assocInv a f g W')
  | id_whiskerRight {a : Λ} (U W : Word (Fin n)) :
      Rel (.whiskerRight U (.id a W) : Pre k α pairing a _ _) (.id a (.comp U W))
  | comp_whiskerRight {a : Λ} (U : Word (Fin n)) {W₁ W₂ W₃ : Word (Fin n)}
      (p : Pre k α pairing a W₁ W₂) (q : Pre k α pairing a W₂ W₃) :
      Rel (.whiskerRight U (p ⊚ q)) (.whiskerRight U p ⊚ .whiskerRight U q)
  | whiskerRight_id {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') :
      Rel (.whiskerRight .one p) (.rightUnitor a W ⊚ p ⊚ .rightUnitorInv a W')
  | whiskerRight_comp {a : Λ} {f f' : Word (Fin n)} (g h : Word (Fin n))
      (p : Pre k α pairing a f f') :
      Rel (.whiskerRight (.comp h g) p)
        (.assocInv a f g h ⊚ .whiskerRight h (.whiskerRight g p) ⊚ .assoc a f' g h)
  | whisker_assoc {a b : Λ} (f : Word (Fin n)) (hf : a + f.shift α = b) {g g' : Word (Fin n)}
      (p : Pre k α pairing b g g') (h : Word (Fin n)) :
      Rel (.whiskerRight h (.whiskerLeft f hf p))
        (.assoc a f g h ⊚ .whiskerLeft f hf (.whiskerRight h p) ⊚ .assocInv a f g' h)
  | whisker_exchange {a b : Λ} {f g h i : Word (Fin n)} (hf : a + f.shift α = b)
      (hg : a + g.shift α = b) (p : Pre k α pairing a f g) (q : Pre k α pairing b h i) :
      Rel (.whiskerLeft f hf q ⊚ .whiskerRight i p) (.whiskerRight h p ⊚ .whiskerLeft g hg q)
  | assoc_hom_inv (a : Λ) (f g h : Word (Fin n)) :
      Rel (.assoc a f g h ⊚ .assocInv a f g h : Pre k α pairing a _ _) (.id a _)
  | assoc_inv_hom (a : Λ) (f g h : Word (Fin n)) :
      Rel (.assocInv a f g h ⊚ .assoc a f g h : Pre k α pairing a _ _) (.id a _)
  | leftUnitor_hom_inv (a : Λ) (f : Word (Fin n)) :
      Rel (.leftUnitor a f ⊚ .leftUnitorInv a f : Pre k α pairing a _ _) (.id a _)
  | leftUnitor_inv_hom (a : Λ) (f : Word (Fin n)) :
      Rel (.leftUnitorInv a f ⊚ .leftUnitor a f : Pre k α pairing a _ _) (.id a _)
  | rightUnitor_hom_inv (a : Λ) (f : Word (Fin n)) :
      Rel (.rightUnitor a f ⊚ .rightUnitorInv a f : Pre k α pairing a _ _) (.id a _)
  | rightUnitor_inv_hom (a : Λ) (f : Word (Fin n)) :
      Rel (.rightUnitorInv a f ⊚ .rightUnitor a f : Pre k α pairing a _ _) (.id a _)
  | pentagon {a b : Λ} (f : Word (Fin n)) (hf : a + f.shift α = b) (g h i : Word (Fin n)) :
      Rel (.whiskerRight i (.assoc a f g h) ⊚ .assoc a f (.comp h g) i ⊚
          .whiskerLeft f hf (.assoc b g h i) : Pre k α pairing a _ _)
        (.assoc a (.comp g f) h i ⊚ .assoc a f g (.comp i h))
  | triangle {a b : Λ} (f : Word (Fin n)) (hf : a + f.shift α = b) (g : Word (Fin n)) :
      Rel (.assoc a f .one g ⊚ .whiskerLeft f hf (.leftUnitor b g) : Pre k α pairing a _ _)
        (.whiskerRight g (.rightUnitor a f))
  -- ### `k`-linearity
  | add_assoc {a : Λ} {W W' : Word (Fin n)} (p q r : Pre k α pairing a W W') :
      Rel (.add (.add p q) r) (.add p (.add q r))
  | add_comm {a : Λ} {W W' : Word (Fin n)} (p q : Pre k α pairing a W W') :
      Rel (.add p q) (.add q p)
  | zero_add {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') :
      Rel (.add (.zero a W W') p) p
  | one_smul {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') : Rel (.smul 1 p) p
  | mul_smul {a : Λ} {W W' : Word (Fin n)} (c d : k) (p : Pre k α pairing a W W') :
      Rel (.smul (c * d) p) (.smul c (.smul d p))
  | smul_add {a : Λ} {W W' : Word (Fin n)} (c : k) (p q : Pre k α pairing a W W') :
      Rel (.smul c (.add p q)) (.add (.smul c p) (.smul c q))
  | add_smul {a : Λ} {W W' : Word (Fin n)} (c d : k) (p : Pre k α pairing a W W') :
      Rel (.smul (c + d) p) (.add (.smul c p) (.smul d p))
  | zero_smul {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') :
      Rel (.smul 0 p) (.zero a W W')
  | add_comp {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} (p p' : Pre k α pairing a W₁ W₂)
      (q : Pre k α pairing a W₂ W₃) : Rel (.add p p' ⊚ q) (.add (p ⊚ q) (p' ⊚ q))
  | comp_add {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} (p : Pre k α pairing a W₁ W₂)
      (q q' : Pre k α pairing a W₂ W₃) : Rel (p ⊚ .add q q') (.add (p ⊚ q) (p ⊚ q'))
  | smul_comp {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} (c : k) (p : Pre k α pairing a W₁ W₂)
      (q : Pre k α pairing a W₂ W₃) : Rel (.smul c p ⊚ q) (.smul c (p ⊚ q))
  | comp_smul {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} (c : k) (p : Pre k α pairing a W₁ W₂)
      (q : Pre k α pairing a W₂ W₃) : Rel (p ⊚ .smul c q) (.smul c (p ⊚ q))
  | whiskerLeft_add {a b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b) {W W' : Word (Fin n)}
      (p q : Pre k α pairing b W W') :
      Rel (.whiskerLeft U hU (.add p q)) (.add (.whiskerLeft U hU p) (.whiskerLeft U hU q))
  | whiskerLeft_smul {a b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b) {W W' : Word (Fin n)}
      (c : k) (p : Pre k α pairing b W W') :
      Rel (.whiskerLeft U hU (.smul c p)) (.smul c (.whiskerLeft U hU p))
  | whiskerRight_add {a : Λ} (U : Word (Fin n)) {W W' : Word (Fin n)}
      (p q : Pre k α pairing a W W') :
      Rel (.whiskerRight U (.add p q)) (.add (.whiskerRight U p) (.whiskerRight U q))
  | whiskerRight_smul {a : Λ} (U : Word (Fin n)) {W W' : Word (Fin n)} (c : k)
      (p : Pre k α pairing a W W') :
      Rel (.whiskerRight U (.smul c p)) (.smul c (.whiskerRight U p))
  -- ### Quiver Hecke relations (Definition 4.1; Definition 4.2 (R3))
  /-- `τ_ij ∘ x_i 1_{E_j} - 1_{E_j} x_i ∘ τ_ij = 0` for `i ≠ j` -/
  | dot_cross_left (i j : Fin n) (hij : i ≠ j) (a : Λ) :
      Rel (.sub (.xL i j a ⊚ .cross i j a) (.cross i j a ⊚ .xR j i a)) (.zero a _ _)
  /-- `τ_ii ∘ x_i 1_{E_i} - 1_{E_i} x_i ∘ τ_ii = 1` -/
  | dot_cross_left_self (i : Fin n) (a : Λ) :
      Rel (.sub (.xL i i a ⊚ .cross i i a) (.cross i i a ⊚ .xR i i a)) (.id a _)
  /-- `x_j 1_{E_i} ∘ τ_ij - τ_ij ∘ 1_{E_i} x_j = 0` for `i ≠ j` -/
  | dot_cross_right (i j : Fin n) (hij : i ≠ j) (a : Λ) :
      Rel (.sub (.cross i j a ⊚ .xL j i a) (.xR i j a ⊚ .cross i j a)) (.zero a _ _)
  /-- `x_i 1_{E_i} ∘ τ_ii - τ_ii ∘ 1_{E_i} x_i = 1` -/
  | dot_cross_right_self (i : Fin n) (a : Λ) :
      Rel (.sub (.cross i i a ⊚ .xL i i a) (.xR i i a ⊚ .cross i i a)) (.id a _)
  /-- `τ_ii ∘ τ_ii = 0` -/
  | cross_sq_self (i : Fin n) (a : Λ) : Rel (.cross i i a ⊚ .cross i i a) (.zero a _ _)
  /-- `τ_ji ∘ τ_ij = x_i 1_{E_j} - 1_{E_i} x_j` if `j = i + 1` -/
  | cross_sq_succ (i j : Fin n) (h : j.val = i.val + 1) (a : Λ) :
      Rel (.cross i j a ⊚ .cross j i a) (.sub (.xL i j a) (.xR i j a))
  /-- `τ_ji ∘ τ_ij = 1_{E_i} x_j - x_i 1_{E_j}` if `j = i - 1` -/
  | cross_sq_pred (i j : Fin n) (h : i.val = j.val + 1) (a : Λ) :
      Rel (.cross i j a ⊚ .cross j i a) (.sub (.xR i j a) (.xL i j a))
  /-- `τ_ji ∘ τ_ij = 1` if `|i - j| > 1` -/
  | cross_sq_far (i j : Fin n) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) (a : Λ) :
      Rel (.cross i j a ⊚ .cross j i a) (.id a _)
  /-- braid relation, `i = k ≠ j = i + 1`: `braidL - braidR = 1` -/
  | braid_succ (i j : Fin n) (h : j.val = i.val + 1) (a : Λ) :
      Rel (.sub (.braidL i j i a) (.braidR i j i a)) (.id a _)
  /-- braid relation, `i = k ≠ j = i - 1`: `braidL - braidR = -1` -/
  | braid_pred (i j : Fin n) (h : i.val = j.val + 1) (a : Λ) :
      Rel (.sub (.braidL i j i a) (.braidR i j i a)) (.smul (-1) (.id a _))
  /-- braid relation, all other cases: `braidL - braidR = 0` -/
  | braid_zero (i j l : Fin n) (h : ¬ (i = l ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)))
      (a : Λ) : Rel (.sub (.braidL i j l a) (.braidR i j l a)) (.zero a _ _)
  -- ### Adjunction relations (Definition 4.1)
  /-- `(ε_i E_i) ∘ (E_i η_i) = 1_{E_i 1_λ}` -/
  | zigzagE (i : Fin n) (a b : Λ) (h : a + α i = b) : Rel (.zigzagE i a b h) (.id a (.E i))
  /-- `(F_i ε_i) ∘ (η_i F_i) = 1_{F_i 1_λ}` -/
  | zigzagF (i : Fin n) (a b : Λ) (h : a + -α i = b) : Rel (.zigzagF i a b h) (.id a (.F i))
  -- ### Inversion relations (Definition 4.1; Definition 4.2 (R4))
  /-- `σ_ij⁻¹ ∘ σ_ij = 1` for `i ≠ j` -/
  | sigma_hom_inv (i j : Fin n) (hij : i ≠ j) (a : Λ) :
      Rel (.sigma i j a ⊚ .sigmaInv i j hij a) (.id a _)
  /-- `σ_ij ∘ σ_ij⁻¹ = 1` for `i ≠ j` -/
  | sigma_inv_hom (i j : Fin n) (hij : i ≠ j) (a : Λ) :
      Rel (.sigmaInv i j hij a ⊚ .sigma i j a) (.id a _)
  /-- `⟨λ, α_i^∨⟩ ≥ 0`: `ρ⁻¹ ∘ ρ = 1` on `E_i F_i 1_λ` -/
  | rhoPos_1 (i : Fin n) (a : Λ) (h : 0 ≤ pairing a i) :
      Rel (.add (.sigma i i a ⊚ .rhoInv i a)
          (.finSum _ fun m => .capDots i a m ⊚ .rhoInvPos i a m m.2)) (.id a _)
  /-- `⟨λ, α_i^∨⟩ ≥ 0`: `ρ ∘ ρ⁻¹ = 1`, entry `(σ, σ)` -/
  | rhoPos_2 (i : Fin n) (a : Λ) (h : 0 ≤ pairing a i) :
      Rel (.rhoInv i a ⊚ .sigma i i a) (.id a _)
  /-- `⟨λ, α_i^∨⟩ ≥ 0`: `ρ ∘ ρ⁻¹ = 1`, entries `(σ, m)` -/
  | rhoPos_3 (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (pairing a i).toNat) :
      Rel (.rhoInv i a ⊚ .capDots i a m) (.zero a _ _)
  /-- `⟨λ, α_i^∨⟩ ≥ 0`: `ρ ∘ ρ⁻¹ = 1`, entries `(m, σ)` -/
  | rhoPos_4 (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (pairing a i).toNat) :
      Rel (.rhoInvPos i a m hm ⊚ .sigma i i a) (.zero a _ _)
  /-- `⟨λ, α_i^∨⟩ ≥ 0`: `ρ ∘ ρ⁻¹ = 1`, entries `(m, m')` -/
  | rhoPos_5 (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (pairing a i).toNat) (m' : ℕ)
      (hm' : m' < (pairing a i).toNat) :
      Rel (.rhoInvPos i a m hm ⊚ .capDots i a m') (.delta a m m')
  /-- `⟨λ, α_i^∨⟩ ≤ 0`: `ρ ∘ ρ⁻¹ = 1` on `F_i E_i 1_λ` -/
  | rhoNeg_1 (i : Fin n) (a : Λ) (h : pairing a i ≤ 0) :
      Rel (.add (.rhoInv i a ⊚ .sigma i i a)
          (.finSum _ fun m => .rhoInvNeg i a m m.2 ⊚ .cupDots i a m)) (.id a _)
  /-- `⟨λ, α_i^∨⟩ ≤ 0`: `ρ⁻¹ ∘ ρ = 1`, entry `(σ, σ)` -/
  | rhoNeg_2 (i : Fin n) (a : Λ) (h : pairing a i ≤ 0) :
      Rel (.sigma i i a ⊚ .rhoInv i a) (.id a _)
  /-- `⟨λ, α_i^∨⟩ ≤ 0`: `ρ⁻¹ ∘ ρ = 1`, entries `(σ, m)` -/
  | rhoNeg_3 (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (-pairing a i).toNat) :
      Rel (.sigma i i a ⊚ .rhoInvNeg i a m hm) (.zero a _ _)
  /-- `⟨λ, α_i^∨⟩ ≤ 0`: `ρ⁻¹ ∘ ρ = 1`, entries `(m, σ)` -/
  | rhoNeg_4 (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (-pairing a i).toNat) :
      Rel (.cupDots i a m ⊚ .rhoInv i a) (.zero a _ _)
  /-- `⟨λ, α_i^∨⟩ ≤ 0`: `ρ⁻¹ ∘ ρ = 1`, entries `(m, m')` -/
  | rhoNeg_5 (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (-pairing a i).toNat) (m' : ℕ)
      (hm' : m' < (-pairing a i).toNat) :
      Rel (.cupDots i a m ⊚ .rhoInvNeg i a m' hm') (.delta a m m')

/-! ### 1-morphisms -/

/-- 1-morphisms `a ⟶ b` of `𝒜_{n+1}`: words `W` in the `E_i`, `F_i` with `a + W.shift α = b`. -/
@[ext]
structure Hom1 (α : Fin n → Λ) (a b : Λ) where
  /-- the underlying word (`.comp W W'` is the paper's `W W'`: first `W'`, then `W`) -/
  word : Word (Fin n)
  /-- the word goes from `a` to `b` -/
  wt_eq : a + word.shift α = b

/-- The identity 1-morphism (the empty word). -/
def Hom1.id (a : Λ) : Hom1 α a a := ⟨.one, add_zero a⟩

/-- Composition of 1-morphisms (first `f`, then `g`): the word `g f`. -/
def Hom1.comp {a b c : Λ} (f : Hom1 α a b) (g : Hom1 α b c) : Hom1 α a c :=
  ⟨.comp g.word f.word, by
    obtain ⟨fw, rfl⟩ := f
    obtain ⟨gw, rfl⟩ := g
    simp only [shift_comp]
    abel⟩

instance quiver : Quiver (TwoKM k n Λ α pairing) where
  Hom a b := Hom1 α a b

variable {k α pairing}

/-- The weight underlying an object of `𝒜_{n+1}`. -/
abbrev weight (a : TwoKM k n Λ α pairing) : Λ := a

/-- The word of a 1-morphism. -/
abbrev word {a b : TwoKM k n Λ α pairing} (f : a ⟶ b) : Word (Fin n) := Hom1.word f

lemma wt_eq {a b : TwoKM k n Λ α pairing} (f : a ⟶ b) :
    weight a + (word f).shift α = weight b := Hom1.wt_eq f

variable (k α pairing)

instance categoryStruct : CategoryStruct (TwoKM k n Λ α pairing) where
  id a := Hom1.id α (weight a)
  comp f g := Hom1.comp α f g

variable {k α pairing}

@[simp] lemma word_id (a : TwoKM k n Λ α pairing) : word (𝟙 a) = .one := rfl
@[simp] lemma word_comp {a b c : TwoKM k n Λ α pairing} (f : a ⟶ b) (g : b ⟶ c) :
    word (f ≫ g) = .comp (word g) (word f) := rfl

variable (k α pairing)

/-! ### 2-morphisms -/

/-- 2-morphisms `W 1_a ⇒ W' 1_a`: formal 2-morphisms modulo the relations. -/
abbrev Hom2 (a : Λ) (W W' : Word (Fin n)) : Type (max w u) :=
  Quot (Rel k α pairing : Pre k α pairing a W W' → Pre k α pairing a W W' → Prop)

instance homCategory (a b : TwoKM k n Λ α pairing) : Category (a ⟶ b) where
  Hom f g := Hom2 k α pairing (weight a) (word f) (word g)
  id f := Quot.mk _ (Pre.id (weight a) (word f))
  comp := @fun _ _ _ => Quot.map₂ Pre.vcomp (fun _ _ _ => Rel.vcomp_right _)
    (fun _ _ _ => Rel.vcomp_left _)
  id_comp := by
    rintro f g ⟨η⟩
    exact Quot.sound (Rel.id_comp η)
  comp_id := by
    rintro f g ⟨η⟩
    exact Quot.sound (Rel.comp_id η)
  assoc := by
    rintro f g h i ⟨η⟩ ⟨θ⟩ ⟨ι⟩
    exact Quot.sound (Rel.assoc_comp η θ ι)

/-- **The 2-Kac–Moody algebra `𝒜_{n+1}`** (Definition 4.1) as a bicategory. -/
instance bicategory : Bicategory (TwoKM k n Λ α pairing) where
  homCategory a b := homCategory k α pairing a b
  whiskerLeft f _ _ η := Quot.map (Pre.whiskerLeft (word f) (wt_eq f))
    (fun _ _ => Rel.whiskerLeft_congr _ _) η
  whiskerRight η h := Quot.map (Pre.whiskerRight (word h)) (fun _ _ => Rel.whiskerRight_congr _) η
  associator f g h :=
    { hom := Quot.mk _ (Pre.assoc _ (word f) (word g) (word h))
      inv := Quot.mk _ (Pre.assocInv _ (word f) (word g) (word h))
      hom_inv_id := Quot.sound (Rel.assoc_hom_inv _ _ _ _)
      inv_hom_id := Quot.sound (Rel.assoc_inv_hom _ _ _ _) }
  leftUnitor f :=
    { hom := Quot.mk _ (Pre.leftUnitor _ (word f))
      inv := Quot.mk _ (Pre.leftUnitorInv _ (word f))
      hom_inv_id := Quot.sound (Rel.leftUnitor_hom_inv _ _)
      inv_hom_id := Quot.sound (Rel.leftUnitor_inv_hom _ _) }
  rightUnitor f :=
    { hom := Quot.mk _ (Pre.rightUnitor _ (word f))
      inv := Quot.mk _ (Pre.rightUnitorInv _ (word f))
      hom_inv_id := Quot.sound (Rel.rightUnitor_hom_inv _ _)
      inv_hom_id := Quot.sound (Rel.rightUnitor_inv_hom _ _) }
  whiskerLeft_id f g := Quot.sound (Rel.whiskerLeft_id _ _ _)
  whiskerLeft_comp := by
    rintro a b c f g h i ⟨η⟩ ⟨θ⟩
    exact Quot.sound (Rel.whiskerLeft_comp _ _ η θ)
  id_whiskerLeft := by
    rintro a b f g ⟨η⟩
    exact Quot.sound (Rel.id_whiskerLeft _ η)
  comp_whiskerLeft := by
    rintro a b c d f g h h' ⟨η⟩
    exact Quot.sound (Rel.comp_whiskerLeft _ _ (wt_eq f) (wt_eq g) _ η)
  id_whiskerRight f g := Quot.sound (Rel.id_whiskerRight _ _)
  comp_whiskerRight := by
    rintro a b c f g h ⟨η⟩ ⟨θ⟩ i
    exact Quot.sound (Rel.comp_whiskerRight _ η θ)
  whiskerRight_id := by
    rintro a b f g ⟨η⟩
    exact Quot.sound (Rel.whiskerRight_id η)
  whiskerRight_comp := by
    rintro a b c d f f' ⟨η⟩ g h
    exact Quot.sound (Rel.whiskerRight_comp _ _ η)
  whisker_assoc := by
    rintro a b c d f g g' ⟨η⟩ h
    exact Quot.sound (Rel.whisker_assoc _ _ η _)
  whisker_exchange := by
    rintro a b c f g h i ⟨η⟩ ⟨θ⟩
    exact Quot.sound (Rel.whisker_exchange _ _ η θ)
  pentagon f g h i := Quot.sound (Rel.pentagon _ (wt_eq f) _ _ _)
  triangle f g := Quot.sound (Rel.triangle _ (wt_eq f) _)

variable {k α pairing}

/-- The class of a formal 2-morphism. -/
abbrev mk {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b} (p : Pre k α pairing a (word f) (word g)) :
    f ⟶ g :=
  Quot.mk _ p

@[simp] lemma mk_id {a b : TwoKM k n Λ α pairing} (f : a ⟶ b) : mk (Pre.id (weight a) (word f)) = 𝟙 f :=
  rfl

@[simp] lemma mk_vcomp {a b : TwoKM k n Λ α pairing} {f g h : a ⟶ b}
    (p : Pre k α pairing a (word f) (word g)) (q : Pre k α pairing a (word g) (word h)) :
    (mk (p.vcomp q) : f ⟶ h) = mk p ≫ mk q := rfl

@[simp] lemma mk_whiskerLeft {a b c : TwoKM k n Λ α pairing} (f : a ⟶ b) {g h : b ⟶ c}
    (p : Pre k α pairing b (word g) (word h)) :
    (mk (Pre.whiskerLeft (word f) (wt_eq f) p) : f ≫ g ⟶ f ≫ h) = f ◁ mk p := rfl

@[simp] lemma mk_whiskerRight {a b c : TwoKM k n Λ α pairing} {f g : a ⟶ b}
    (p : Pre k α pairing a (word f) (word g)) (h : b ⟶ c) :
    (mk (Pre.whiskerRight (word h) p) : f ≫ h ⟶ g ≫ h) = mk p ▷ h := rfl

/-! ### The `k`-linear structure on the hom-categories -/

section Linear

variable {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b}

instance : Zero (f ⟶ g) := ⟨Quot.mk _ (Pre.zero (weight a) _ _)⟩

instance : Add (f ⟶ g) :=
  ⟨Quot.map₂ Pre.add (fun _ _ _ => Rel.add_congr_right _) (fun _ _ _ => Rel.add_congr_left _)⟩

instance : SMul k (f ⟶ g) := ⟨fun c => Quot.map (Pre.smul c) (fun _ _ => Rel.smul_congr c)⟩

instance : Neg (f ⟶ g) := ⟨fun η => (-1 : k) • η⟩

instance : Sub (f ⟶ g) := ⟨fun η θ => η + -θ⟩

lemma zero_def : (0 : f ⟶ g) = mk (Pre.zero (weight a) _ _) := rfl
@[simp] lemma mk_add (p q : Pre k α pairing a (word f) (word g)) :
    (mk (p.add q) : f ⟶ g) = mk p + mk q := rfl
@[simp] lemma mk_smul (c : k) (p : Pre k α pairing a (word f) (word g)) :
    (mk (p.smul c) : f ⟶ g) = c • mk p := rfl
@[simp] lemma mk_zero : (mk (Pre.zero (weight a) _ _) : f ⟶ g) = 0 := rfl
lemma neg_def (η : f ⟶ g) : -η = (-1 : k) • η := rfl
lemma sub_def (η θ : f ⟶ g) : η - θ = η + (-1 : k) • θ := rfl
@[simp] lemma mk_sub (p q : Pre k α pairing a (word f) (word g)) :
    (mk (p.sub q) : f ⟶ g) = mk p - mk q := rfl

lemma add_assoc_aux (η θ ι : f ⟶ g) : η + θ + ι = η + (θ + ι) := by
  rcases η with ⟨η⟩; rcases θ with ⟨θ⟩; rcases ι with ⟨ι⟩
  exact Quot.sound (Rel.add_assoc η θ ι)

lemma add_comm_aux (η θ : f ⟶ g) : η + θ = θ + η := by
  rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
  exact Quot.sound (Rel.add_comm η θ)

lemma zero_add_aux (η : f ⟶ g) : 0 + η = η := by
  rcases η with ⟨η⟩
  exact Quot.sound (Rel.zero_add η)

lemma one_smul_aux (η : f ⟶ g) : (1 : k) • η = η := by
  rcases η with ⟨η⟩
  exact Quot.sound (Rel.one_smul η)

lemma mul_smul_aux (c d : k) (η : f ⟶ g) : (c * d) • η = c • d • η := by
  rcases η with ⟨η⟩
  exact Quot.sound (Rel.mul_smul c d η)

lemma smul_add_aux (c : k) (η θ : f ⟶ g) : c • (η + θ) = c • η + c • θ := by
  rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
  exact Quot.sound (Rel.smul_add c η θ)

lemma add_smul_aux (c d : k) (η : f ⟶ g) : (c + d) • η = c • η + d • η := by
  rcases η with ⟨η⟩
  exact Quot.sound (Rel.add_smul c d η)

lemma zero_smul_aux (η : f ⟶ g) : (0 : k) • η = 0 := by
  rcases η with ⟨η⟩
  exact Quot.sound (Rel.zero_smul η)

lemma smul_zero_aux (c : k) : c • (0 : f ⟶ g) = 0 := by
  rw [← zero_smul_aux (0 : f ⟶ g), ← mul_smul_aux, mul_zero]

lemma neg_add_cancel_aux (η : f ⟶ g) : -η + η = 0 := by
  conv_lhs => rw [neg_def, ← one_smul_aux η, ← mul_smul_aux, mul_one, ← add_smul_aux, neg_add_cancel,
    zero_smul_aux]

instance addCommGroup : AddCommGroup (f ⟶ g) where
  add_assoc := add_assoc_aux
  zero_add := zero_add_aux
  add_zero η := (add_comm_aux η 0).trans (zero_add_aux η)
  add_comm := add_comm_aux
  neg_add_cancel := neg_add_cancel_aux
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance module : Module k (f ⟶ g) where
  one_smul := one_smul_aux
  mul_smul := mul_smul_aux
  smul_zero := smul_zero_aux
  smul_add := smul_add_aux
  add_smul := add_smul_aux
  zero_smul := zero_smul_aux

end Linear

/-- The hom-categories of `𝒜_{n+1}` are preadditive. -/
instance preadditive (a b : TwoKM k n Λ α pairing) : Preadditive (a ⟶ b) where
  homGroup _ _ := addCommGroup
  add_comp := by
    rintro f g h ⟨η⟩ ⟨η'⟩ ⟨θ⟩
    exact Quot.sound (Rel.add_comp η η' θ)
  comp_add := by
    rintro f g h ⟨η⟩ ⟨θ⟩ ⟨θ'⟩
    exact Quot.sound (Rel.comp_add η θ θ')

/-- The hom-categories of `𝒜_{n+1}` are `k`-linear. -/
instance linear (a b : TwoKM k n Λ α pairing) : Linear k (a ⟶ b) where
  homModule _ _ := module
  smul_comp := by
    rintro f g h c ⟨η⟩ ⟨θ⟩
    exact Quot.sound (Rel.smul_comp c η θ)
  comp_smul := by
    rintro f g h ⟨η⟩ c ⟨θ⟩
    exact Quot.sound (Rel.comp_smul c η θ)

section Whisker

variable {a b c : TwoKM k n Λ α pairing}

@[simp] lemma whiskerLeft_add (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ := by
  rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
  exact Quot.sound (Rel.whiskerLeft_add _ _ η θ)

@[simp] lemma whiskerLeft_smul (f : a ⟶ b) {g h : b ⟶ c} (r : k) (η : g ⟶ h) :
    f ◁ (r • η) = r • (f ◁ η) := by
  rcases η with ⟨η⟩
  exact Quot.sound (Rel.whiskerLeft_smul _ _ r η)

@[simp] lemma whiskerRight_add {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h := by
  rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
  exact Quot.sound (Rel.whiskerRight_add _ η θ)

@[simp] lemma whiskerRight_smul {f g : a ⟶ b} (r : k) (η : f ⟶ g) (h : b ⟶ c) :
    (r • η) ▷ h = r • (η ▷ h) := by
  rcases η with ⟨η⟩
  exact Quot.sound (Rel.whiskerRight_smul _ r η)

@[simp] lemma whiskerLeft_zero (f : a ⟶ b) {g h : b ⟶ c} : f ◁ (0 : g ⟶ h) = 0 := by
  rw [← zero_smul k (0 : g ⟶ h), whiskerLeft_smul, zero_smul]

@[simp] lemma zero_whiskerRight {f g : a ⟶ b} (h : b ⟶ c) : (0 : f ⟶ g) ▷ h = 0 := by
  rw [← zero_smul k (0 : f ⟶ g), whiskerRight_smul, zero_smul]

@[simp] lemma whiskerLeft_neg (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : f ◁ (-η) = -(f ◁ η) := by
  rw [neg_def, neg_def, whiskerLeft_smul]

@[simp] lemma neg_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : (-η) ▷ h = -(η ▷ h) := by
  rw [neg_def, neg_def, whiskerRight_smul]

@[simp] lemma whiskerLeft_sub (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) :
    f ◁ (η - θ) = f ◁ η - f ◁ θ := by
  rw [sub_eq_add_neg, whiskerLeft_add, whiskerLeft_neg, ← sub_eq_add_neg]

@[simp] lemma sub_whiskerRight {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c) :
    (η - θ) ▷ h = η ▷ h - θ ▷ h := by
  rw [sub_eq_add_neg, whiskerRight_add, neg_whiskerRight, ← sub_eq_add_neg]

end Whisker

/-! ### The generators as 1- and 2-morphisms of the bicategory -/

section Generators

/-- The generating 1-morphism `E_i 1_a : a ⟶ b` (where `b = a + α_i`). -/
def E (i : Fin n) (a b : TwoKM k n Λ α pairing) (h : weight a + α i = weight b) : a ⟶ b :=
  (⟨.E i, h⟩ : Hom1 α a b)

/-- The generating 1-morphism `F_i 1_a : a ⟶ b` (where `b = a - α_i`). -/
def F (i : Fin n) (a b : TwoKM k n Λ α pairing) (h : weight a - α i = weight b) : a ⟶ b :=
  (⟨.F i, (sub_eq_add_neg (weight a) (α i)).symm.trans h⟩ : Hom1 α a b)

@[simp] lemma word_E (i : Fin n) (a b : TwoKM k n Λ α pairing) (h) : word (E i a b h) = .E i := rfl
@[simp] lemma word_F (i : Fin n) (a b : TwoKM k n Λ α pairing) (h) : word (F i a b h) = .F i := rfl

variable {a b b' c : TwoKM k n Λ α pairing}

/-- The dot `x_i : E_i 1_a ⇒ E_i 1_a`. -/
def x (i : Fin n) (h : weight a + α i = weight b) : E i a b h ⟶ E i a b h :=
  mk (Pre.dot i (weight a))

/-- The crossing `τ_ij : E_i E_j 1_a ⇒ E_j E_i 1_a`. -/
def τ (i j : Fin n) (h₁ : weight a + α j = weight b) (h₂ : weight b + α i = weight c)
    (h₃ : weight a + α i = weight b') (h₄ : weight b' + α j = weight c) :
    E j a b h₁ ≫ E i b c h₂ ⟶ E i a b' h₃ ≫ E j b' c h₄ :=
  mk (Pre.cross i j (weight a))

/-- The cup `η_i : 1_a ⇒ F_i E_i 1_a`. -/
def η (i : Fin n) (h₁ : weight a + α i = weight b) (h₂ : weight b - α i = weight a) :
    𝟙 a ⟶ E i a b h₁ ≫ F i b a h₂ :=
  mk (Pre.cup i (weight a))

/-- The cap `ε_i : E_i F_i 1_a ⇒ 1_a`. -/
def ε (i : Fin n) (h₁ : weight a - α i = weight b) (h₂ : weight b + α i = weight a) :
    F i a b h₁ ≫ E i b a h₂ ⟶ 𝟙 a :=
  mk (Pre.cap i (weight a))

/-- The formal inverse `F_i E_j 1_a ⇒ E_j F_i 1_a` of `σ_ij` (`i ≠ j`). -/
def σInv (i j : Fin n) (hij : i ≠ j) (h₁ : weight a + α j = weight b)
    (h₂ : weight b - α i = weight c) (h₃ : weight a - α i = weight b')
    (h₄ : weight b' + α j = weight c) :
    E j a b h₁ ≫ F i b c h₂ ⟶ F i a b' h₃ ≫ E j b' c h₄ :=
  mk (Pre.sigmaInv i j hij (weight a))

/-- The `σ_ii`-component `F_i E_i 1_a ⇒ E_i F_i 1_a` of the formal inverse of `ρ_{i,a}`. -/
def ρInv (i : Fin n) (h₁ : weight a + α i = weight b) (h₂ : weight b - α i = weight a)
    (h₃ : weight a - α i = weight b') (h₄ : weight b' + α i = weight a) :
    E i a b h₁ ≫ F i b a h₂ ⟶ F i a b' h₃ ≫ E i b' a h₄ :=
  mk (Pre.rhoInv i (weight a))

/-- The `m`-th component `1_a ⇒ E_i F_i 1_a` of the formal inverse of `ρ_{i,a}`
(`0 ≤ m < ⟨a, α_i^∨⟩`). -/
def ρInvPos (i : Fin n) (m : ℕ) (hm : m < (pairing (weight a) i).toNat)
    (h₁ : weight a - α i = weight b) (h₂ : weight b + α i = weight a) :
    𝟙 a ⟶ F i a b h₁ ≫ E i b a h₂ :=
  mk (Pre.rhoInvPos i (weight a) m hm)

/-- The `m`-th component `F_i E_i 1_a ⇒ 1_a` of the formal inverse of `ρ_{i,a}`
(`0 ≤ m < -⟨a, α_i^∨⟩`). -/
def ρInvNeg (i : Fin n) (m : ℕ) (hm : m < (-pairing (weight a) i).toNat)
    (h₁ : weight a + α i = weight b) (h₂ : weight b - α i = weight a) :
    E i a b h₁ ≫ F i b a h₂ ⟶ 𝟙 a :=
  mk (Pre.rhoInvNeg i (weight a) m hm)

/-! ### The adjunction relations as an adjunction `E_i ⊣ F_i` in `𝒜_{n+1}` -/

/-- The first adjunction relation of Definition 4.1, in the bicategory:
`ρ_E ∘ (ε_i E_i) ∘ α ∘ (E_i η_i) ∘ λ_E⁻¹ = 1_{E_i 1_a}`. -/
lemma zigzagE_eq (i : Fin n) {a b : TwoKM k n Λ α pairing} (h₁ : weight a + α i = weight b)
    (h₂ : weight b - α i = weight a) :
    (λ_ (E i a b h₁)).inv ≫ η i h₁ h₂ ▷ E i a b h₁ ≫ (α_ _ _ _).hom ≫
      E i a b h₁ ◁ ε i h₂ h₁ ≫ (ρ_ _).hom = 𝟙 _ :=
  Quot.sound (Rel.zigzagE i _ _ h₁)

/-- The second adjunction relation of Definition 4.1, in the bicategory:
`λ_F ∘ (F_i ε_i) ∘ α⁻¹ ∘ (η_i F_i) ∘ ρ_F⁻¹ = 1_{F_i 1_b}`. -/
lemma zigzagF_eq (i : Fin n) {a b : TwoKM k n Λ α pairing} (h₁ : weight a + α i = weight b)
    (h₂ : weight b - α i = weight a) :
    (ρ_ (F i b a h₂)).inv ≫ F i b a h₂ ◁ η i h₁ h₂ ≫ (α_ _ _ _).inv ≫
      ε i h₂ h₁ ▷ F i b a h₂ ≫ (λ_ _).hom = 𝟙 _ :=
  Quot.sound (Rel.zigzagF i _ _ _)

/-- The adjunction `E_i 1_a ⊣ F_i 1_{a + α_i}` in `𝒜_{n+1}`, with unit `η_i` and counit `ε_i`
(the adjunction relations of Definition 4.1 are exactly its triangle identities). -/
def adjunction (i : Fin n) {a b : TwoKM k n Λ α pairing} (h₁ : weight a + α i = weight b)
    (h₂ : weight b - α i = weight a) : E i a b h₁ ⊣ F i b a h₂ where
  unit := η i h₁ h₂
  counit := ε i h₂ h₁
  left_triangle := by
    have h := zigzagE_eq i h₁ h₂
    simp only [leftZigzag, bicategoricalComp]
    rw [← cancel_epi (λ_ _).inv, ← cancel_mono (ρ_ _).hom]
    simpa using h
  right_triangle := by
    have h := zigzagF_eq i h₁ h₂
    simp only [rightZigzag, bicategoricalComp]
    rw [← cancel_epi (ρ_ _).inv, ← cancel_mono (λ_ _).hom]
    simpa using h

/-- The relations of Definition 4.1 hold in `𝒜_{n+1}`: related formal 2-morphisms define the same
2-morphism. -/
lemma mk_eq_of_rel {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b}
    {p q : Pre k α pairing (weight a) (word f) (word g)} (r : Rel k α pairing p q) :
    (mk p : f ⟶ g) = mk q :=
  Quot.sound r

end Generators

end TwoKM

end CatSW

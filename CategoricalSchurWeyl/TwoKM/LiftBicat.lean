/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.Defs
public import CategoricalSchurWeyl.TwoKM.LiftBicatSimp
public import CategoricalSchurWeyl.DoubleCentralizer.Bicategory
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The universal property of `𝒜_{n+1}` in an arbitrary `k`-linear bicategory, part 1: data

Definition 4.1 of the paper presents the 2-Kac–Moody algebra `𝒜_{n+1}` by generators and
relations.  Its universal property says: a `k`-linear 2-functor `𝒜_{n+1} → 𝔅` into a `k`-linear
bicategory `𝔅` is the same as the images of the generators satisfying the relations.  Here we set
up the data (`CatSW.TwoKM.KLData`, "Khovanov–Lauda data in `𝔅`") and the interpretation of the
formal 2-morphisms (`CatSW.TwoKM.KLData.interp`); the relations and the pseudofunctor are in
`TwoKM/LiftBicat2.lean`.

## Conventions

* Directions are those of `TwoKM/Defs.lean`: `E_i 1_λ : λ ⟶ λ + α_i`, `F_i 1_λ : λ ⟶ λ - α_i`,
  Mathlib's composition `f ≫ g` is "first `f`, then `g`" (the paper's `g f`); in the bicategory of
  bimodules `GrAlg k` it is `f ⊗ g`.
* The generators are given for **all** source and target weights related by a proof, e.g.
  `E i a b (h : a + α i = b)`.  Since the 1-morphisms `E_i 1_λ` of `𝒜_{n+1}` carry such a
  proof, this is what makes the simp lemmas on generators hold on the nose.
* The image of a word `W` starting at the weight `a` passes through the intermediate weights
  `act α W' a` (`W'` the suffixes of `W`), where `act α` computes `a + W.shift α` letter by
  letter; with this choice, re-bracketing and units do not change the intermediate weights up to
  definitional equality, and the associators/left unitors of `𝒜_{n+1}` go to those of `𝔅`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory

universe w u w₁ v₁ u₁

namespace TwoKM

variable {n : ℕ} {Λ : Type u} [AddCommGroup Λ]

/-- The action of a word on weights, letter by letter: `act α W a = a + W.shift α`
(`act_eq`), with `act α (.comp U W) a = act α U (act α W a)` by definition. -/
def act (α : Fin n → Λ) : Word (Fin n) → Λ → Λ
  | .one, a => a
  | .E i, a => a + α i
  | .F i, a => a + -α i
  | .comp U W, a => act α U (act α W a)

@[simp] lemma act_one (α : Fin n → Λ) (a : Λ) : act α .one a = a := rfl
@[simp] lemma act_E (α : Fin n → Λ) (i : Fin n) (a : Λ) : act α (.E i) a = a + α i := rfl
@[simp] lemma act_F (α : Fin n → Λ) (i : Fin n) (a : Λ) : act α (.F i) a = a + -α i := rfl
@[simp] lemma act_comp (α : Fin n → Λ) (U W : Word (Fin n)) (a : Λ) :
    act α (.comp U W) a = act α U (act α W a) := rfl

lemma act_eq (α : Fin n → Λ) (W : Word (Fin n)) (a : Λ) : act α W a = a + W.shift α := by
  induction W generalizing a with
  | one => simp
  | E i => rfl
  | F i => rfl
  | comp U W ihU ihW => rw [act_comp, ihU, ihW, shift_comp]; abel

lemma act_cancel (α : Fin n → Λ) (U : Word (Fin n)) {x y c : Λ} (h : act α U x = c)
    (h' : act α U y = c) : y = x := by
  rw [act_eq] at h h'
  exact add_right_cancel (h'.trans h.symm)

variable (α : Fin n → Λ) (pairing : Λ → Fin n → ℤ)

/-- **Khovanov–Lauda data in a bicategory `𝔅`**: the images of the generators of the
2-Kac–Moody algebra `𝒜_{n+1}` of Definition 4.1 (`TwoKM/Defs.lean`):
objects `X λ`, 1-morphisms `E_i 1_λ : X λ ⟶ X (λ + α_i)`, `F_i 1_λ : X λ ⟶ X (λ - α_i)`, the dot,
crossing, cup and cap, and the generators that the paper adds for the inversion relations (the
components of the inverses of `σ_ij` and `ρ_{i,λ}`).  All of them are given for arbitrary weights
related by proofs (see the module docstring).  The relations are `KLData.IsKL`. -/
structure KLData (B : Type u₁) [Bicategory.{w₁, v₁} B] where
  /-- the object attached to the weight `λ` -/
  X : Λ → B
  /-- `E_i 1_a : X a ⟶ X b`, `b = a + α_i` -/
  E (i : Fin n) (a b : Λ) (h : a + α i = b) : X a ⟶ X b
  /-- `F_i 1_a : X a ⟶ X b`, `b = a - α_i` -/
  F (i : Fin n) (a b : Λ) (h : a + -α i = b) : X a ⟶ X b
  /-- the dot `x_i : E_i 1_a ⇒ E_i 1_a` -/
  x (i : Fin n) {a b : Λ} (h : a + α i = b) : E i a b h ⟶ E i a b h
  /-- the crossing `τ_ij : E_i E_j 1_a ⇒ E_j E_i 1_a` -/
  τ (i j : Fin n) {a b b' c : Λ} (h₁ : a + α j = b) (h₂ : b + α i = c) (h₃ : a + α i = b')
    (h₄ : b' + α j = c) : E j a b h₁ ≫ E i b c h₂ ⟶ E i a b' h₃ ≫ E j b' c h₄
  /-- the cup `η_i : 1_a ⇒ F_i E_i 1_a` -/
  η (i : Fin n) {a b : Λ} (h₁ : a + α i = b) (h₂ : b + -α i = a) : 𝟙 (X a) ⟶ E i a b h₁ ≫ F i b a h₂
  /-- the cap `ε_i : E_i F_i 1_a ⇒ 1_a` -/
  ε (i : Fin n) {a b : Λ} (h₁ : a + -α i = b) (h₂ : b + α i = a) : F i a b h₁ ≫ E i b a h₂ ⟶ 𝟙 (X a)
  /-- the generator `σ_ij^{-1} : F_i E_j 1_a ⇒ E_j F_i 1_a` (`i ≠ j`) -/
  σInv (i j : Fin n) (hij : i ≠ j) {a b b' c : Λ} (h₁ : a + α j = b) (h₂ : b + -α i = c)
    (h₃ : a + -α i = b') (h₄ : b' + α j = c) : E j a b h₁ ≫ F i b c h₂ ⟶ F i a b' h₃ ≫ E j b' c h₄
  /-- the `σ_ii`-component `F_i E_i 1_a ⇒ E_i F_i 1_a` of the inverse of `ρ_{i,a}` -/
  ρInv (i : Fin n) {a b b' c : Λ} (h₁ : a + α i = b) (h₂ : b + -α i = c) (h₃ : a + -α i = b')
    (h₄ : b' + α i = c) : E i a b h₁ ≫ F i b c h₂ ⟶ F i a b' h₃ ≫ E i b' c h₄
  /-- the `m`-th component `1_a ⇒ E_i F_i 1_a` of the inverse of `ρ_{i,a}` (`m < ⟨a, α_i^∨⟩`) -/
  ρInvPos (i : Fin n) {a b : Λ} (m : ℕ) (hm : m < (pairing a i).toNat) (h₁ : a + -α i = b)
    (h₂ : b + α i = a) : 𝟙 (X a) ⟶ F i a b h₁ ≫ E i b a h₂
  /-- the `m`-th component `F_i E_i 1_a ⇒ 1_a` of the inverse of `ρ_{i,a}` (`m < -⟨a, α_i^∨⟩`) -/
  ρInvNeg (i : Fin n) {a b : Λ} (m : ℕ) (hm : m < (-pairing a i).toNat) (h₁ : a + α i = b)
    (h₂ : b + -α i = a) : E i a b h₁ ≫ F i b a h₂ ⟶ 𝟙 (X a)

namespace KLData

variable {α pairing} {B : Type u₁} [Bicategory.{w₁, v₁} B] (G : KLData α pairing B)

/-! ### Images of words -/

/-- The identity 1-morphism, transported along an equality of weights. -/
def idOfEq {a b : Λ} (h : a = b) : G.X a ⟶ G.X b :=
  Eq.rec (motive := fun b _ => G.X a ⟶ G.X b) (𝟙 (G.X a)) h

@[simp] lemma idOfEq_rfl (a : Λ) : G.idOfEq (rfl : a = a) = 𝟙 _ := rfl

/-- The 1-morphism `X a ⟶ X b` attached to a word `W` (`b = act α W a`). -/
def wordHom : (W : Word (Fin n)) → (a b : Λ) → act α W a = b → (G.X a ⟶ G.X b)
  | .one, _, _, h => G.idOfEq h
  | .E i, a, b, h => G.E i a b h
  | .F i, a, b, h => G.F i a b h
  | .comp U W, a, b, h => wordHom W a (act α W a) rfl ≫ wordHom U (act α W a) b h

@[simp] lemma wordHom_one (a b : Λ) (h : act α .one a = b) : G.wordHom .one a b h = G.idOfEq h :=
  rfl
@[simp] lemma wordHom_E (i : Fin n) (a b : Λ) (h : act α (.E i) a = b) :
    G.wordHom (.E i) a b h = G.E i a b h := rfl
@[simp] lemma wordHom_F (i : Fin n) (a b : Λ) (h : act α (.F i) a = b) :
    G.wordHom (.F i) a b h = G.F i a b h := rfl

/-- The image of `.comp U W` through an arbitrary intermediate weight. -/
lemma wordHom_comp (U W : Word (Fin n)) (a m b : Λ) (h : act α (.comp U W) a = b)
    (h₁ : act α W a = m) (h₂ : act α U m = b) :
    G.wordHom (.comp U W) a b h = G.wordHom W a m h₁ ≫ G.wordHom U m b h₂ := by
  subst h₁; rfl

lemma wordHom_mid (U W : Word (Fin n)) {a m m' c : Λ} (e : m = m') (h₁ : act α W a = m)
    (h₂ : act α U m = c) (h₁' : act α W a = m') (h₂' : act α U m' = c) :
    G.wordHom W a m h₁ ≫ G.wordHom U m c h₂ = G.wordHom W a m' h₁' ≫ G.wordHom U m' c h₂' := by
  subst e; rfl

lemma rightUnit_eq (W : Word (Fin n)) {a d : Λ} (h : act α W a = d) (h' : act α W a = d) :
    G.wordHom W a (act α W a) rfl ≫ G.idOfEq h = G.wordHom W a d h' ≫ 𝟙 _ := by
  subst h; rfl

/-! ### Generators at weights where the identity word appears -/

/-- The cup, as a 2-morphism out of the image of the empty word. -/
def cupAt (i : Fin n) (a b : Λ) (h : a = b) (h' : a + α i + -α i = b) :
    G.idOfEq h ⟶ G.E i a (a + α i) rfl ≫ G.F i (a + α i) b h' := by
  subst h; exact G.η i rfl h'

/-- The cap, as a 2-morphism into the image of the empty word. -/
def capAt (i : Fin n) (a b : Λ) (h : a + -α i + α i = b) (h' : a = b) :
    G.F i a (a + -α i) rfl ≫ G.E i (a + -α i) b h ⟶ G.idOfEq h' := by
  subst h'; exact G.ε i rfl h

/-- The generator `ρInvPos`, as a 2-morphism out of the image of the empty word. -/
def ρInvPosAt (i : Fin n) (a b : Λ) (m : ℕ) (hm : m < (pairing a i).toNat) (h : a = b)
    (h' : a + -α i + α i = b) :
    G.idOfEq h ⟶ G.F i a (a + -α i) rfl ≫ G.E i (a + -α i) b h' := by
  subst h; exact G.ρInvPos i m hm rfl h'

/-- The generator `ρInvNeg`, as a 2-morphism into the image of the empty word. -/
def ρInvNegAt (i : Fin n) (a b : Λ) (m : ℕ) (hm : m < (-pairing a i).toNat)
    (h : a + α i + -α i = b) (h' : a = b) :
    G.E i a (a + α i) rfl ≫ G.F i (a + α i) b h ⟶ G.idOfEq h' := by
  subst h'; exact G.ρInvNeg i m hm rfl h

/-! ### Interpretation of formal 2-morphisms -/

variable (k : Type w) [CommRing k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- The 2-morphism of `𝔅` attached to a formal 2-morphism `p : W 1_a ⇒ W' 1_a` of `𝒜_{n+1}`,
evaluated at the base weight `a'` (equal to `a`) and the target weight `b`.  The proofs `h`, `h'`
say that both words go from `a'` to `b`.  (A formal vertical composite through a word that does
not go to `b` is sent to `0`: such a composite contains a zero 2-morphism between words with
different weights.) -/
@[nolint unusedArguments]
noncomputable def interp : {a : Λ} → {W W' : Word (Fin n)} → Pre k α pairing a W W' →
    (a' b : Λ) → a = a' → (h : act α W a' = b) → (h' : act α W' a' = b) →
    (G.wordHom W a' b h ⟶ G.wordHom W' a' b h')
  | _, _, _, .id _ _, _, _, _, _, _ => 𝟙 _
  | _, _, _, .vcomp (W₂ := W₂) p q, a', b, ha, h, h' =>
      haveI := Classical.propDecidable (act α W₂ a' = b)
      if h₂ : act α W₂ a' = b then interp p a' b ha h h₂ ≫ interp q a' b ha h₂ h' else 0
  | _, _, _, .whiskerLeft U hU p, a', c, ha, h, h' =>
      G.wordHom U a' (act α U a') rfl ◁
        interp p (act α U a') c (by subst ha; rw [act_eq]; exact hU.symm) h h'
  | _, _, _, .whiskerRight (W := W) (W' := W') U p, a', c, ha, h, h' =>
      (interp p a' (act α W a') ha rfl (act_cancel α U h h') ▷ G.wordHom U (act α W a') c h) ≫
        eqToHom (G.wordHom_mid U W' (act_cancel α U h h').symm _ _ rfl h')
  | _, _, _, .assoc _ f g h, a', d, _, hd, hd' =>
      (α_ (G.wordHom f a' _ rfl) (G.wordHom g _ _ rfl) (G.wordHom h _ d hd)).hom
  | _, _, _, .assocInv _ f g h, a', d, _, hd, hd' =>
      (α_ (G.wordHom f a' _ rfl) (G.wordHom g _ _ rfl) (G.wordHom h _ d hd)).inv
  | _, _, _, .leftUnitor _ f, a', d, _, h, _ => (λ_ (G.wordHom f a' d h)).hom
  | _, _, _, .leftUnitorInv _ f, a', d, _, h, _ => (λ_ (G.wordHom f a' d h)).inv
  | _, _, _, .rightUnitor _ f, a', d, _, h, h' =>
      eqToHom (G.rightUnit_eq f h h') ≫ (ρ_ (G.wordHom f a' d h')).hom
  | _, _, _, .rightUnitorInv _ f, a', d, _, h, h' =>
      (ρ_ (G.wordHom f a' d h)).inv ≫ eqToHom (G.rightUnit_eq f h' h).symm
  | _, _, _, .zero _ _ _, _, _, _, _, _ => 0
  | _, _, _, .add p q, a', b, ha, h, h' => interp p a' b ha h h' + interp q a' b ha h h'
  | _, _, _, .smul c p, a', b, ha, h, h' => c • interp p a' b ha h h'
  | _, _, _, .dot i _, _, _, _, h, _ => G.x i h
  | _, _, _, .cross i j _, _, _, _, h, h' => G.τ i j rfl h rfl h'
  | _, _, _, .cup i _, a', b, _, h, h' => G.cupAt i a' b h h'
  | _, _, _, .cap i _, a', b, _, h, h' => G.capAt i a' b h h'
  | _, _, _, .sigmaInv i j hij _, _, _, _, h, h' => G.σInv i j hij rfl h rfl h'
  | _, _, _, .rhoInv i _, _, _, _, h, h' => G.ρInv i rfl h rfl h'
  | _, _, _, .rhoInvPos i _ m hm, a', b, ha, h, h' => G.ρInvPosAt i a' b m (ha ▸ hm) h h'
  | _, _, _, .rhoInvNeg i _ m hm, a', b, ha, h, h' => G.ρInvNegAt i a' b m (ha ▸ hm) h h'

/-! ### Unfolding `interp` at chosen intermediate weights

Each lemma describes the value of `interp` on a constructor of `Pre` with the intermediate
weights chosen freely (and related by proofs), up to the `eqToHom`s that identify the two
descriptions of the same 1-morphism. -/

section Unfold

open LiftBicatSimp

/-- Unfold `interp` and remove the trivial `eqToHom`s. -/
local macro "unfold_interp" : tactic =>
  `(tactic| first
    | (simp only [interp, idCompDefeq]; done)
    | (simp only [interp, idCompDefeq]; rfl)
    | rfl)

variable {G k}

@[simp] lemma interp_id (a : Λ) (W : Word (Fin n)) (a' b : Λ) (ha : a = a') (h : act α W a' = b)
    (h' : act α W a' = b) :
    G.interp k (.id a W : Pre k α pairing a W W) a' b ha h h' = 𝟙 _ := rfl

lemma interp_vcomp_of {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} (p : Pre k α pairing a W₁ W₂)
    (q : Pre k α pairing a W₂ W₃) (a' b : Λ) (ha : a = a') (h : act α W₁ a' = b)
    (h₂ : act α W₂ a' = b) (h' : act α W₃ a' = b) :
    G.interp k (p.vcomp q) a' b ha h h' = G.interp k p a' b ha h h₂ ≫ G.interp k q a' b ha h₂ h' := by
  simp only [interp]; split_ifs; rfl

lemma interp_vcomp_of_not {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} (p : Pre k α pairing a W₁ W₂)
    (q : Pre k α pairing a W₂ W₃) (a' b : Λ) (ha : a = a') (h : act α W₁ a' = b)
    (h₂ : ¬ act α W₂ a' = b) (h' : act α W₃ a' = b) :
    G.interp k (p.vcomp q) a' b ha h h' = 0 := by
  simp only [interp]; split_ifs; rfl

@[simp] lemma interp_zero (a : Λ) (W W' : Word (Fin n)) (a' b : Λ) (ha : a = a')
    (h : act α W a' = b) (h' : act α W' a' = b) :
    G.interp k (.zero a W W' : Pre k α pairing a W W') a' b ha h h' = 0 := rfl

@[simp] lemma interp_add {a : Λ} {W W' : Word (Fin n)} (p q : Pre k α pairing a W W') (a' b : Λ)
    (ha : a = a') (h : act α W a' = b) (h' : act α W' a' = b) :
    G.interp k (p.add q) a' b ha h h' = G.interp k p a' b ha h h' + G.interp k q a' b ha h h' := rfl

@[simp] lemma interp_smul {a : Λ} {W W' : Word (Fin n)} (c : k) (p : Pre k α pairing a W W')
    (a' b : Λ) (ha : a = a') (h : act α W a' = b) (h' : act α W' a' = b) :
    G.interp k (p.smul c) a' b ha h h' = c • G.interp k p a' b ha h h' := rfl

lemma interp_whiskerLeft_of {a b₀ : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b₀)
    {W W' : Word (Fin n)} (p : Pre k α pairing b₀ W W') (a' c : Λ) (ha : a = a')
    (h : act α (.comp W U) a' = c) (h' : act α (.comp W' U) a' = c) (m : Λ)
    (hm : act α U a' = m) (hb : b₀ = m) (h₁ : act α W m = c) (h₁' : act α W' m = c) :
    G.interp k (.whiskerLeft U hU p) a' c ha h h' =
      eqToHom (G.wordHom_comp W U a' m c h hm h₁) ≫
        (G.wordHom U a' m hm ◁ G.interp k p m c hb h₁ h₁') ≫
          eqToHom (G.wordHom_comp W' U a' m c h' hm h₁').symm := by
  subst hm
  unfold_interp

lemma interp_whiskerRight_of {a : Λ} (U : Word (Fin n)) {W W' : Word (Fin n)}
    (p : Pre k α pairing a W W') (a' c : Λ) (ha : a = a') (h : act α (.comp U W) a' = c)
    (h' : act α (.comp U W') a' = c) (m : Λ) (hm : act α W a' = m) (hm' : act α W' a' = m)
    (h₂ : act α U m = c) :
    G.interp k (.whiskerRight U p) a' c ha h h' =
      eqToHom (G.wordHom_comp U W a' m c h hm h₂) ≫
        (G.interp k p a' m ha hm hm' ▷ G.wordHom U m c h₂) ≫
          eqToHom (G.wordHom_comp U W' a' m c h' hm' h₂).symm := by
  subst hm
  unfold_interp

lemma interp_assoc_of (a : Λ) (f g h : Word (Fin n)) (a' d : Λ) (ha : a = a')
    (hd : act α (.comp h (.comp g f)) a' = d) (hd' : act α (.comp (.comp h g) f) a' = d)
    (m₁ m₂ : Λ) (h₁ : act α f a' = m₁) (h₂ : act α g m₁ = m₂) (h₃ : act α h m₂ = d) :
    G.interp k (.assoc a f g h : Pre k α pairing a _ _) a' d ha hd hd' =
      eqToHom (by subst h₁ h₂; rfl) ≫
        (α_ (G.wordHom f a' m₁ h₁) (G.wordHom g m₁ m₂ h₂) (G.wordHom h m₂ d h₃)).hom ≫
          eqToHom (by subst h₁ h₂; rfl) := by
  subst h₁ h₂
  unfold_interp

lemma interp_assocInv_of (a : Λ) (f g h : Word (Fin n)) (a' d : Λ) (ha : a = a')
    (hd : act α (.comp (.comp h g) f) a' = d) (hd' : act α (.comp h (.comp g f)) a' = d)
    (m₁ m₂ : Λ) (h₁ : act α f a' = m₁) (h₂ : act α g m₁ = m₂) (h₃ : act α h m₂ = d) :
    G.interp k (.assocInv a f g h : Pre k α pairing a _ _) a' d ha hd hd' =
      eqToHom (by subst h₁ h₂; rfl) ≫
        (α_ (G.wordHom f a' m₁ h₁) (G.wordHom g m₁ m₂ h₂) (G.wordHom h m₂ d h₃)).inv ≫
          eqToHom (by subst h₁ h₂; rfl) := by
  subst h₁ h₂
  unfold_interp

lemma interp_leftUnitor (a : Λ) (f : Word (Fin n)) (a' d : Λ) (ha : a = a')
    (h : act α (.comp f .one) a' = d) (h' : act α f a' = d) :
    G.interp k (.leftUnitor a f : Pre k α pairing a _ _) a' d ha h h' =
      (λ_ (G.wordHom f a' d h')).hom := rfl

lemma interp_leftUnitorInv (a : Λ) (f : Word (Fin n)) (a' d : Λ) (ha : a = a')
    (h : act α f a' = d) (h' : act α (.comp f .one) a' = d) :
    G.interp k (.leftUnitorInv a f : Pre k α pairing a _ _) a' d ha h h' =
      (λ_ (G.wordHom f a' d h)).inv := rfl

lemma interp_rightUnitor_of (a : Λ) (f : Word (Fin n)) (a' d : Λ) (ha : a = a')
    (h : act α (.comp .one f) a' = d) (h' : act α f a' = d) (hd : d = d) :
    G.interp k (.rightUnitor a f : Pre k α pairing a _ _) a' d ha h h' =
      eqToHom (by subst h; rfl) ≫ (ρ_ (G.wordHom f a' d h')).hom := by
  subst h
  unfold_interp

lemma interp_rightUnitorInv_of (a : Λ) (f : Word (Fin n)) (a' d : Λ) (ha : a = a')
    (h : act α f a' = d) (h' : act α (.comp .one f) a' = d) :
    G.interp k (.rightUnitorInv a f : Pre k α pairing a _ _) a' d ha h h' =
      (ρ_ (G.wordHom f a' d h)).inv ≫ eqToHom (by subst h'; rfl) := by
  subst h'
  unfold_interp

@[simp] lemma interp_dot (i : Fin n) (a a' b : Λ) (ha : a = a') (h : act α (.E i) a' = b)
    (h' : act α (.E i) a' = b) :
    G.interp k (.dot i a : Pre k α pairing a _ _) a' b ha h h' = G.x i h := rfl

lemma interp_cross_of (i j : Fin n) (a a' c : Λ) (ha : a = a') (h : act α (.comp (.E i) (.E j)) a' = c)
    (h' : act α (.comp (.E j) (.E i)) a' = c) {b b' : Λ} (h₁ : a' + α j = b) (h₂ : b + α i = c)
    (h₃ : a' + α i = b') (h₄ : b' + α j = c) :
    G.interp k (.cross i j a : Pre k α pairing a _ _) a' c ha h h' =
      eqToHom (by subst h₁; rfl) ≫ G.τ i j h₁ h₂ h₃ h₄ ≫ eqToHom (by subst h₃; rfl) := by
  subst h₁ h₃
  unfold_interp

lemma interp_cup_of (i : Fin n) (a a' : Λ) (ha : a = a') (h : act α .one a' = a')
    (h' : act α (.comp (.F i) (.E i)) a' = a') {b : Λ} (h₁ : a' + α i = b) (h₂ : b + -α i = a') :
    G.interp k (.cup i a : Pre k α pairing a _ _) a' a' ha h h' =
      eqToHom rfl ≫ G.η i h₁ h₂ ≫ eqToHom (by subst h₁; rfl) := by
  subst h₁
  unfold_interp

lemma interp_cap_of (i : Fin n) (a a' : Λ) (ha : a = a') (h : act α (.comp (.E i) (.F i)) a' = a')
    (h' : act α .one a' = a') {b : Λ} (h₁ : a' + -α i = b) (h₂ : b + α i = a') :
    G.interp k (.cap i a : Pre k α pairing a _ _) a' a' ha h h' =
      eqToHom (by subst h₁; rfl) ≫ G.ε i h₁ h₂ ≫ eqToHom rfl := by
  subst h₁
  unfold_interp

lemma interp_sigmaInv_of (i j : Fin n) (hij : i ≠ j) (a a' c : Λ) (ha : a = a')
    (h : act α (.comp (.F i) (.E j)) a' = c) (h' : act α (.comp (.E j) (.F i)) a' = c) {b b' : Λ}
    (h₁ : a' + α j = b) (h₂ : b + -α i = c) (h₃ : a' + -α i = b') (h₄ : b' + α j = c) :
    G.interp k (.sigmaInv i j hij a : Pre k α pairing a _ _) a' c ha h h' =
      eqToHom (by subst h₁; rfl) ≫ G.σInv i j hij h₁ h₂ h₃ h₄ ≫ eqToHom (by subst h₃; rfl) := by
  subst h₁ h₃
  unfold_interp

lemma interp_rhoInv_of (i : Fin n) (a a' c : Λ) (ha : a = a')
    (h : act α (.comp (.F i) (.E i)) a' = c) (h' : act α (.comp (.E i) (.F i)) a' = c) {b b' : Λ}
    (h₁ : a' + α i = b) (h₂ : b + -α i = c) (h₃ : a' + -α i = b') (h₄ : b' + α i = c) :
    G.interp k (.rhoInv i a : Pre k α pairing a _ _) a' c ha h h' =
      eqToHom (by subst h₁; rfl) ≫ G.ρInv i h₁ h₂ h₃ h₄ ≫ eqToHom (by subst h₃; rfl) := by
  subst h₁ h₃
  unfold_interp

lemma interp_rhoInvPos_of (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (pairing a i).toNat) (a' : Λ)
    (ha : a = a') (h : act α .one a' = a') (h' : act α (.comp (.E i) (.F i)) a' = a') {b : Λ}
    (h₁ : a' + -α i = b) (h₂ : b + α i = a') :
    G.interp k (.rhoInvPos i a m hm : Pre k α pairing a _ _) a' a' ha h h' =
      eqToHom rfl ≫ G.ρInvPos i m (ha ▸ hm) h₁ h₂ ≫ eqToHom (by subst h₁; rfl) := by
  subst h₁
  unfold_interp

lemma interp_rhoInvNeg_of (i : Fin n) (a : Λ) (m : ℕ) (hm : m < (-pairing a i).toNat) (a' : Λ)
    (ha : a = a') (h : act α (.comp (.F i) (.E i)) a' = a') (h' : act α .one a' = a') {b : Λ}
    (h₁ : a' + α i = b) (h₂ : b + -α i = a') :
    G.interp k (.rhoInvNeg i a m hm : Pre k α pairing a _ _) a' a' ha h h' =
      eqToHom (by subst h₁; rfl) ≫ G.ρInvNeg i m (ha ▸ hm) h₁ h₂ ≫ eqToHom rfl := by
  subst h₁
  unfold_interp

end Unfold

end KLData

end TwoKM

end CatSW

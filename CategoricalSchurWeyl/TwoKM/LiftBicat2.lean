/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.LiftBicatNorm

/-!
# The universal property of `𝒜_{n+1}`, part 2: the relations of Definition 4.1 in `𝔅`

For Khovanov–Lauda data `G : KLData α pairing 𝔅` in a `k`-linear bicategory `𝔅` we write the
relations of Definition 4.1 (`thm`/`defi` `2KM-alg` of the paper, formalized as the
non-structural constructors of `CatSW.TwoKM.Rel`) as equations between 2-morphisms of `𝔅`:
`CatSW.TwoKM.KLData.IsKL G` has **one field per defining relation**, named as the constructor of
`TwoKM.Rel`.  All weights are arbitrary, related by proofs.

The auxiliary 2-morphisms (the paper's `σ_ij`, the caps and cups with dots, and the two sides of
the braid relation) are defined in `𝔅` exactly as their formal versions `Pre.sigma`,
`Pre.capDots`, `Pre.cupDots`, `Pre.braidL`, `Pre.braidR` of `TwoKM/Defs.lean`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory

universe w u w₁ v₁ u₁

namespace TwoKM

namespace KLData

variable {n : ℕ} {Λ : Type u} [AddCommGroup Λ] {α : Fin n → Λ} {pairing : Λ → Fin n → ℤ}
  {B : Type u₁} [Bicategory.{w₁, v₁} B] (G : KLData α pairing B)

/-- `σ_ij = F_i E_j ε_i ∘ F_i τ_ij F_i ∘ η_i E_j F_i : E_j F_i 1_a ⇒ F_i E_j 1_a` in `𝔅`
(Definition 4.1), as `Pre.sigma`: the source is `F_i 1_a` (`a → p`) followed by `E_j` (`p → c`),
the cup lives at `c` (`c → q → c`), the target is `E_j 1_a` (`a → q`) followed by `F_i`
(`q → c`). -/
def sigma (i j : Fin n) {a p c q : Λ} (h₁ : a + -α i = p) (h₂ : p + α j = c) (h₃ : c + α i = q)
    (h₄ : q + -α i = c) (h₅ : p + α i = a) (h₆ : a + α j = q) :
    G.F i a p h₁ ≫ G.E j p c h₂ ⟶ G.E j a q h₆ ≫ G.F i q c h₄ :=
  (ρ_ _).inv ≫ (G.F i a p h₁ ≫ G.E j p c h₂) ◁ G.η i h₃ h₄ ≫ (α_ _ _ _).inv ≫
    (α_ _ _ _).hom ▷ G.F i q c h₄ ≫ (G.F i a p h₁ ◁ G.τ i j h₂ h₃ h₅ h₆) ▷ G.F i q c h₄ ≫
    (α_ _ _ _).inv ▷ G.F i q c h₄ ≫ (G.ε i h₁ h₅ ▷ G.E j a q h₆) ▷ G.F i q c h₄ ≫
    (λ_ _).hom ▷ G.F i q c h₄

/-- `ε_i ∘ (x_i F_i)^m : E_i F_i 1_a ⇒ 1_a` in `𝔅` (as `Pre.capDots`). -/
def capDots (i : Fin n) {a p : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) :
    ℕ → (G.F i a p h₁ ≫ G.E i p a h₂ ⟶ 𝟙 (G.X a))
  | 0 => G.ε i h₁ h₂
  | m + 1 => G.F i a p h₁ ◁ G.x i h₂ ≫ capDots i h₁ h₂ m

/-- `(F_i x_i)^m ∘ η_i : 1_a ⇒ F_i E_i 1_a` in `𝔅` (as `Pre.cupDots`). -/
def cupDots (i : Fin n) {a q : Λ} (h₁ : a + α i = q) (h₂ : q + -α i = a) :
    ℕ → (𝟙 (G.X a) ⟶ G.E i a q h₁ ≫ G.F i q a h₂)
  | 0 => G.η i h₁ h₂
  | m + 1 => cupDots i h₁ h₂ m ≫ G.x i h₁ ▷ G.F i q a h₂

/-- The left-hand side `τ_jl 1_{E_i} ∘ 1_{E_j} τ_il ∘ τ_ij 1_{E_l}` of the braid relation, as
`Pre.braidL i j l`: source `E_l` (`a → p`), `E_j` (`p → q`), `E_i` (`q → d`); target `E_i`
(`a → r`), `E_j` (`r → s`), `E_l` (`s → d`); intermediate weight `t`. -/
def braidL (i j l : Fin n) {a p q d t r s : Λ} (hl₁ : a + α l = p) (hj₁ : p + α j = q)
    (hi₁ : q + α i = d) (hi₂ : p + α i = t) (hj₂ : t + α j = d) (hi₃ : a + α i = r)
    (hl₂ : r + α l = t) (hj₃ : r + α j = s) (hl₃ : s + α l = d) :
    G.E l a p hl₁ ≫ G.E j p q hj₁ ≫ G.E i q d hi₁ ⟶ G.E i a r hi₃ ≫ G.E j r s hj₃ ≫ G.E l s d hl₃ :=
  G.E l a p hl₁ ◁ G.τ i j hj₁ hi₁ hi₂ hj₂ ≫ (α_ _ _ _).inv ≫
    G.τ i l hl₁ hi₂ hi₃ hl₂ ▷ G.E j t d hj₂ ≫ (α_ _ _ _).hom ≫
    G.E i a r hi₃ ◁ G.τ j l hl₂ hj₂ hj₃ hl₃

/-- The right-hand side `1_{E_l} τ_ij ∘ τ_il 1_{E_j} ∘ 1_{E_i} τ_jl` of the braid relation, as
`Pre.braidR i j l` (same source and target as `braidL`; intermediate weight `u`). -/
def braidR (i j l : Fin n) {a p q d r s u : Λ} (hl₁ : a + α l = p) (hj₁ : p + α j = q)
    (hi₁ : q + α i = d) (hj₄ : a + α j = u) (hl₄ : u + α l = q) (hi₄ : u + α i = s)
    (hi₃ : a + α i = r) (hj₃ : r + α j = s) (hl₃ : s + α l = d) :
    G.E l a p hl₁ ≫ G.E j p q hj₁ ≫ G.E i q d hi₁ ⟶ G.E i a r hi₃ ≫ G.E j r s hj₃ ≫ G.E l s d hl₃ :=
  (α_ _ _ _).inv ≫ G.τ j l hl₁ hj₁ hj₄ hl₄ ▷ G.E i q d hi₁ ≫ (α_ _ _ _).hom ≫
    G.E j a u hj₄ ◁ G.τ i l hl₄ hi₁ hi₄ hl₃ ≫ (α_ _ _ _).inv ≫
    G.τ i j hj₄ hi₄ hi₃ hj₃ ▷ G.E l s d hl₃ ≫ (α_ _ _ _).hom

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- **The relations of Definition 4.1 in `𝔅`.**  One field per non-structural constructor of
`CatSW.TwoKM.Rel` (same names): the quiver Hecke relations, the adjunction relations and the
inversion relations.  In Mathlib's notation, `f ≫ g` is "first `f`" and `f ◁ θ`, `θ ▷ g` are the
whiskerings (the paper's `θ f` and `g θ`). -/
structure IsKL : Prop where
  /-- `τ_ij ∘ x_i 1_{E_j} - 1_{E_j} x_i ∘ τ_ij = 0` (`i ≠ j`) -/
  dot_cross_left (i j : Fin n) (hij : i ≠ j) {a b b' c : Λ} (h₁ : a + α j = b) (h₂ : b + α i = c)
    (h₃ : a + α i = b') (h₄ : b' + α j = c) :
    (G.E j a b h₁ ◁ G.x i h₂) ≫ G.τ i j h₁ h₂ h₃ h₄ - G.τ i j h₁ h₂ h₃ h₄ ≫ (G.x i h₃ ▷ G.E j b' c h₄)
      = 0
  /-- `τ_ii ∘ x_i 1_{E_i} - 1_{E_i} x_i ∘ τ_ii = 1` -/
  dot_cross_left_self (i : Fin n) {a b c : Λ} (h₁ : a + α i = b) (h₂ : b + α i = c) :
    (G.E i a b h₁ ◁ G.x i h₂) ≫ G.τ i i h₁ h₂ h₁ h₂ - G.τ i i h₁ h₂ h₁ h₂ ≫ (G.x i h₁ ▷ G.E i b c h₂)
      = 𝟙 _
  /-- `x_j 1_{E_i} ∘ τ_ij - τ_ij ∘ 1_{E_i} x_j = 0` (`i ≠ j`) -/
  dot_cross_right (i j : Fin n) (hij : i ≠ j) {a b b' c : Λ} (h₁ : a + α j = b) (h₂ : b + α i = c)
    (h₃ : a + α i = b') (h₄ : b' + α j = c) :
    G.τ i j h₁ h₂ h₃ h₄ ≫ (G.E i a b' h₃ ◁ G.x j h₄) - (G.x j h₁ ▷ G.E i b c h₂) ≫ G.τ i j h₁ h₂ h₃ h₄
      = 0
  /-- `x_i 1_{E_i} ∘ τ_ii - τ_ii ∘ 1_{E_i} x_i = 1` -/
  dot_cross_right_self (i : Fin n) {a b c : Λ} (h₁ : a + α i = b) (h₂ : b + α i = c) :
    G.τ i i h₁ h₂ h₁ h₂ ≫ (G.E i a b h₁ ◁ G.x i h₂) - (G.x i h₁ ▷ G.E i b c h₂) ≫ G.τ i i h₁ h₂ h₁ h₂
      = 𝟙 _
  /-- `τ_ii ∘ τ_ii = 0` -/
  cross_sq_self (i : Fin n) {a b c : Λ} (h₁ : a + α i = b) (h₂ : b + α i = c) :
    G.τ i i h₁ h₂ h₁ h₂ ≫ G.τ i i h₁ h₂ h₁ h₂ = 0
  /-- `τ_ji ∘ τ_ij = x_i 1_{E_j} - 1_{E_i} x_j` if `j = i + 1` -/
  cross_sq_succ (i j : Fin n) (h : j.val = i.val + 1) {a b b' c : Λ} (h₁ : a + α j = b)
    (h₂ : b + α i = c) (h₃ : a + α i = b') (h₄ : b' + α j = c) :
    G.τ i j h₁ h₂ h₃ h₄ ≫ G.τ j i h₃ h₄ h₁ h₂ = G.E j a b h₁ ◁ G.x i h₂ - G.x j h₁ ▷ G.E i b c h₂
  /-- `τ_ji ∘ τ_ij = 1_{E_i} x_j - x_i 1_{E_j}` if `j = i - 1` -/
  cross_sq_pred (i j : Fin n) (h : i.val = j.val + 1) {a b b' c : Λ} (h₁ : a + α j = b)
    (h₂ : b + α i = c) (h₃ : a + α i = b') (h₄ : b' + α j = c) :
    G.τ i j h₁ h₂ h₃ h₄ ≫ G.τ j i h₃ h₄ h₁ h₂ = G.x j h₁ ▷ G.E i b c h₂ - G.E j a b h₁ ◁ G.x i h₂
  /-- `τ_ji ∘ τ_ij = 1` if `|i - j| > 1` -/
  cross_sq_far (i j : Fin n) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) {a b b' c : Λ}
    (h₁ : a + α j = b) (h₂ : b + α i = c) (h₃ : a + α i = b') (h₄ : b' + α j = c) :
    G.τ i j h₁ h₂ h₃ h₄ ≫ G.τ j i h₃ h₄ h₁ h₂ = 𝟙 _
  /-- braid relation, `l = i`, `j = i + 1`: `braidL - braidR = 1` (here source and target coincide) -/
  braid_succ (i j : Fin n) (h : j.val = i.val + 1) {a p q d t u : Λ} (hl₁ : a + α i = p)
    (hj₁ : p + α j = q) (hi₁ : q + α i = d) (hi₂ : p + α i = t) (hj₂ : t + α j = d)
    (hj₄ : a + α j = u) (hl₄ : u + α i = q) :
    G.braidL i j i hl₁ hj₁ hi₁ hi₂ hj₂ hl₁ hi₂ hj₁ hi₁ -
      G.braidR i j i hl₁ hj₁ hi₁ hj₄ hl₄ hl₄ hl₁ hj₁ hi₁ = 𝟙 _
  /-- braid relation, `l = i`, `j = i - 1`: `braidL - braidR = -1` -/
  braid_pred (i j : Fin n) (h : i.val = j.val + 1) {a p q d t u : Λ} (hl₁ : a + α i = p)
    (hj₁ : p + α j = q) (hi₁ : q + α i = d) (hi₂ : p + α i = t) (hj₂ : t + α j = d)
    (hj₄ : a + α j = u) (hl₄ : u + α i = q) :
    G.braidL i j i hl₁ hj₁ hi₁ hi₂ hj₂ hl₁ hi₂ hj₁ hi₁ -
      G.braidR i j i hl₁ hj₁ hi₁ hj₄ hl₄ hl₄ hl₁ hj₁ hi₁ = -𝟙 _
  /-- braid relation, all other cases: `braidL - braidR = 0` -/
  braid_zero (i j l : Fin n) (h : ¬ (i = l ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)))
    {a p q d t r s u : Λ} (hl₁ : a + α l = p)
    (hj₁ : p + α j = q) (hi₁ : q + α i = d) (hi₂ : p + α i = t) (hj₂ : t + α j = d)
    (hi₃ : a + α i = r) (hl₂ : r + α l = t) (hj₃ : r + α j = s) (hl₃ : s + α l = d)
    (hj₄ : a + α j = u) (hl₄ : u + α l = q) (hi₄ : u + α i = s) :
    G.braidL i j l hl₁ hj₁ hi₁ hi₂ hj₂ hi₃ hl₂ hj₃ hl₃ -
      G.braidR i j l hl₁ hj₁ hi₁ hj₄ hl₄ hi₄ hi₃ hj₃ hl₃ = 0
  /-- `(ε_i E_i) ∘ (E_i η_i) = 1_{E_i 1_a}` -/
  zigzagE (i : Fin n) {a b : Λ} (h₁ : a + α i = b) (h₂ : b + -α i = a) :
    (λ_ (G.E i a b h₁)).inv ≫ G.η i h₁ h₂ ▷ G.E i a b h₁ ≫ (α_ _ _ _).hom ≫
      G.E i a b h₁ ◁ G.ε i h₂ h₁ ≫ (ρ_ _).hom = 𝟙 _
  /-- `(F_i ε_i) ∘ (η_i F_i) = 1_{F_i 1_a}` -/
  zigzagF (i : Fin n) {a b : Λ} (h₁ : a + -α i = b) (h₂ : b + α i = a) :
    (ρ_ (G.F i a b h₁)).inv ≫ G.F i a b h₁ ◁ G.η i h₂ h₁ ≫ (α_ _ _ _).inv ≫
      G.ε i h₁ h₂ ▷ G.F i a b h₁ ≫ (λ_ _).hom = 𝟙 _
  /-- `σ_ij^{-1} ∘ σ_ij = 1` (`i ≠ j`) -/
  sigma_hom_inv (i j : Fin n) (hij : i ≠ j) {a p c q : Λ} (h₁ : a + -α i = p) (h₂ : p + α j = c)
    (h₃ : c + α i = q) (h₄ : q + -α i = c) (h₅ : p + α i = a) (h₆ : a + α j = q) :
    G.sigma i j h₁ h₂ h₃ h₄ h₅ h₆ ≫ G.σInv i j hij h₆ h₄ h₁ h₂ = 𝟙 _
  /-- `σ_ij ∘ σ_ij^{-1} = 1` (`i ≠ j`) -/
  sigma_inv_hom (i j : Fin n) (hij : i ≠ j) {a p c q : Λ} (h₁ : a + -α i = p) (h₂ : p + α j = c)
    (h₃ : c + α i = q) (h₄ : q + -α i = c) (h₅ : p + α i = a) (h₆ : a + α j = q) :
    G.σInv i j hij h₆ h₄ h₁ h₂ ≫ G.sigma i j h₁ h₂ h₃ h₄ h₅ h₆ = 𝟙 _
  /-- `⟨a, α_i^∨⟩ ≥ 0`: `ρ⁻¹ ∘ ρ = 1` on `E_i F_i 1_a` -/
  rhoPos_1 (i : Fin n) {a p q : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) (h₃ : a + α i = q)
    (h₄ : q + -α i = a) (h0 : 0 ≤ pairing a i) :
    G.sigma i i h₁ h₂ h₃ h₄ h₂ h₃ ≫ G.ρInv i h₃ h₄ h₁ h₂ +
      ∑ m : Fin (pairing a i).toNat, G.capDots i h₁ h₂ m ≫ G.ρInvPos i m m.2 h₁ h₂ = 𝟙 _
  /-- `⟨a, α_i^∨⟩ ≥ 0`: `ρ ∘ ρ⁻¹ = 1`, entry `(σ, σ)` -/
  rhoPos_2 (i : Fin n) {a p q : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) (h₃ : a + α i = q)
    (h₄ : q + -α i = a) (h0 : 0 ≤ pairing a i) :
    G.ρInv i h₃ h₄ h₁ h₂ ≫ G.sigma i i h₁ h₂ h₃ h₄ h₂ h₃ = 𝟙 _
  /-- `⟨a, α_i^∨⟩ ≥ 0`: `ρ ∘ ρ⁻¹ = 1`, entries `(σ, m)` -/
  rhoPos_3 (i : Fin n) {a p q : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) (h₃ : a + α i = q)
    (h₄ : q + -α i = a) (m : ℕ) (hm : m < (pairing a i).toNat) :
    G.ρInv i h₃ h₄ h₁ h₂ ≫ G.capDots i h₁ h₂ m = 0
  /-- `⟨a, α_i^∨⟩ ≥ 0`: `ρ ∘ ρ⁻¹ = 1`, entries `(m, σ)` -/
  rhoPos_4 (i : Fin n) {a p q : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) (h₃ : a + α i = q)
    (h₄ : q + -α i = a) (m : ℕ) (hm : m < (pairing a i).toNat) :
    G.ρInvPos i m hm h₁ h₂ ≫ G.sigma i i h₁ h₂ h₃ h₄ h₂ h₃ = 0
  /-- `⟨a, α_i^∨⟩ ≥ 0`: `ρ ∘ ρ⁻¹ = 1`, entries `(m, m')` -/
  rhoPos_5 (i : Fin n) {a p : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) (m : ℕ)
    (hm : m < (pairing a i).toNat) (m' : ℕ) (hm' : m' < (pairing a i).toNat) :
    G.ρInvPos i m hm h₁ h₂ ≫ G.capDots i h₁ h₂ m' = if m = m' then 𝟙 _ else 0
  /-- `⟨a, α_i^∨⟩ ≤ 0`: `ρ ∘ ρ⁻¹ = 1` on `F_i E_i 1_a` -/
  rhoNeg_1 (i : Fin n) {a p q : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) (h₃ : a + α i = q)
    (h₄ : q + -α i = a) (h0 : pairing a i ≤ 0) :
    G.ρInv i h₃ h₄ h₁ h₂ ≫ G.sigma i i h₁ h₂ h₃ h₄ h₂ h₃ +
      ∑ m : Fin (-pairing a i).toNat, G.ρInvNeg i m m.2 h₃ h₄ ≫ G.cupDots i h₃ h₄ m = 𝟙 _
  /-- `⟨a, α_i^∨⟩ ≤ 0`: `ρ⁻¹ ∘ ρ = 1`, entry `(σ, σ)` -/
  rhoNeg_2 (i : Fin n) {a p q : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) (h₃ : a + α i = q)
    (h₄ : q + -α i = a) (h0 : pairing a i ≤ 0) :
    G.sigma i i h₁ h₂ h₃ h₄ h₂ h₃ ≫ G.ρInv i h₃ h₄ h₁ h₂ = 𝟙 _
  /-- `⟨a, α_i^∨⟩ ≤ 0`: `ρ⁻¹ ∘ ρ = 1`, entries `(σ, m)` -/
  rhoNeg_3 (i : Fin n) {a p q : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) (h₃ : a + α i = q)
    (h₄ : q + -α i = a) (m : ℕ) (hm : m < (-pairing a i).toNat) :
    G.sigma i i h₁ h₂ h₃ h₄ h₂ h₃ ≫ G.ρInvNeg i m hm h₃ h₄ = 0
  /-- `⟨a, α_i^∨⟩ ≤ 0`: `ρ⁻¹ ∘ ρ = 1`, entries `(m, σ)` -/
  rhoNeg_4 (i : Fin n) {a p q : Λ} (h₁ : a + -α i = p) (h₂ : p + α i = a) (h₃ : a + α i = q)
    (h₄ : q + -α i = a) (m : ℕ) (hm : m < (-pairing a i).toNat) :
    G.cupDots i h₃ h₄ m ≫ G.ρInv i h₃ h₄ h₁ h₂ = 0
  /-- `⟨a, α_i^∨⟩ ≤ 0`: `ρ⁻¹ ∘ ρ = 1`, entries `(m, m')` -/
  rhoNeg_5 (i : Fin n) {a q : Λ} (h₃ : a + α i = q) (h₄ : q + -α i = a) (m : ℕ)
    (hm : m < (-pairing a i).toNat) (m' : ℕ) (hm' : m' < (-pairing a i).toNat) :
    G.cupDots i h₃ h₄ m ≫ G.ρInvNeg i m' hm' h₃ h₄ = if m = m' then 𝟙 _ else 0

end KLData

end TwoKM

end CatSW

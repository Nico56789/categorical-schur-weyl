/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoRep.Data
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The relations of a 2-representation of `𝒜_{n+1}` (Definition 4.2, (R1)–(R4))

`CatSW.KMData` (file `Data.lean`) records the data of Definition 4.2.  Here we state the
relations, for the Cartan datum of `𝔰𝔩_{n+1}`:

* `I = Fin n` (the paper's `{1, …, n}`, shifted by one), with `j = i + 1` meaning
  `j.val = i.val + 1`;
* a weight lattice: an additive commutative group `Λ` with simple roots `α : Fin n → Λ` and
  the pairing with simple coroots `pairing lam i = ⟨lam, α_i^∨⟩`.

The predicate `CatSW.KMData.IsTwoRep` consists of

* (R1)/(R2) `E_i 𝒱_λ ⊆ 𝒱_{λ+α_i}`, `F_i 𝒱_λ ⊆ 𝒱_{λ-α_i}` (the adjunction `E_i ⊣ F_i` is part of
  the data);
* (R3) the quiver Hecke relations (1), (2), (3);
* (R4) the inversion relations: `σ_ij` (`i ≠ j`) and `ρ_{i,λ}` are invertible.

Since `𝒱` is not assumed to have direct sums, invertibility of the row/column matrices
`ρ_{i,λ}` is expressed by the existence of an inverse matrix.

All equations are componentwise; see `Data.lean` for the dictionary between the paper's
right-to-left composition and Mathlib's `≫`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe w v u

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

namespace KMData

variable (D : KMData k I Λ V)

/-- The mixed crossing `σ_ij := F_i E_j ε_i ∘ F_i τ_ij F_i ∘ η_i E_j F_i : E_j F_i ⇒ F_i E_j`
of Definition 4.2 (R4). -/
def σ (i j : I) : D.F i ⋙ D.E j ⟶ D.E j ⋙ D.F i where
  app M :=
    (D.η i).app ((D.E j).obj ((D.F i).obj M)) ≫
      (D.F i).map ((D.τ i j).app ((D.F i).obj M)) ≫
        (D.F i).map ((D.E j).map ((D.ε i).app M))
  naturality M N f := by
    have h1 := (D.η i).naturality ((D.E j).map ((D.F i).map f))
    have h2 := (D.τ i j).naturality ((D.F i).map f)
    have h3 := (D.ε i).naturality f
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h1 h2 h3 ⊢
    rw [reassoc_of% h1, ← Functor.map_comp_assoc, h2, Functor.map_comp_assoc, Category.assoc,
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      h3]
    simp only [Functor.map_comp]

/-- The component of the crossing `τ_ij` at `M`, as a morphism `E_i E_j M ⟶ E_j E_i M`. -/
abbrev τapp (i j : I) (M : V) :
    (D.E i).obj ((D.E j).obj M) ⟶ (D.E j).obj ((D.E i).obj M) := (D.τ i j).app M

/-- `ε_i ∘ (x_i F_i)^{∘ m} : E_i F_i ⇒ 1`, a cap with `m` dots (Definition 4.2 (R4)). -/
def capDots (i : I) : ℕ → (D.F i ⋙ D.E i ⟶ 𝟭 V)
  | 0 => D.ε i
  | m + 1 => Functor.whiskerLeft (D.F i) (D.x i) ≫ capDots i m

/-- `(F_i x_i)^{∘ m} ∘ η_i : 1 ⇒ F_i E_i`, a cup with `m` dots (Definition 4.2 (R4)). -/
def cupDots (i : I) : ℕ → (𝟭 V ⟶ D.E i ⋙ D.F i)
  | 0 => D.η i
  | m + 1 => cupDots i m ≫ Functor.whiskerRight (D.x i) (D.F i)

/-- `(σ', γ)` is a two-sided inverse of
`ρ_{i,λ} = σ_ii ⊕ ⨁_{m < c} ε_i ∘ (x_i F_i)^m : E_i F_i ⟶ F_i E_i ⊕ 1^{⊕ c}` at the object `M`
(case `⟨λ, α_i^∨⟩ = c ≥ 0` of (R4)): `σ' : F_i E_i M ⟶ E_i F_i M` and `γ_m : M ⟶ E_i F_i M`
are the entries of the inverse (row) matrix. -/
abbrev IsRhoPosInverseAt (i : I) (c : ℕ) (M : V)
    (σ' : (D.F i).obj ((D.E i).obj M) ⟶ (D.E i).obj ((D.F i).obj M))
    (γ : Fin c → (M ⟶ (D.E i).obj ((D.F i).obj M))) : Prop :=
  -- `ρ⁻¹ ∘ ρ = 1` on `E_i F_i M`
  (D.σ i i).app M ≫ σ' + ∑ m : Fin c, (D.capDots i m).app M ≫ γ m = 𝟙 _ ∧
  -- `ρ ∘ ρ⁻¹ = 1` on `F_i E_i M ⊕ M^{⊕ c}`
  σ' ≫ (D.σ i i).app M = 𝟙 _ ∧
  (∀ m : Fin c, σ' ≫ (D.capDots i m).app M = 0) ∧
  (∀ m : Fin c, γ m ≫ (D.σ i i).app M = 0) ∧
  (∀ m m' : Fin c, γ m ≫ (D.capDots i m').app M = if m = m' then 𝟙 M else 0)

/-- Invertibility of `ρ_{i,λ} = σ_ii ⊕ ⨁_{m < c} ε_i ∘ (x_i F_i)^m :
E_i F_i ⟶ F_i E_i ⊕ 1^{⊕ c}` at the object `M` (case `⟨λ, α_i^∨⟩ = c ≥ 0` of (R4)):
there are `σ' : F_i E_i M ⟶ E_i F_i M` and `γ_m : M ⟶ E_i F_i M` forming a two-sided inverse. -/
def RhoPosInvertibleAt (i : I) (c : ℕ) (M : V) : Prop :=
  ∃ (σ' : (D.F i).obj ((D.E i).obj M) ⟶ (D.E i).obj ((D.F i).obj M))
    (γ : Fin c → (M ⟶ (D.E i).obj ((D.F i).obj M))), D.IsRhoPosInverseAt i c M σ' γ

/-- `(σ', δ)` is a two-sided inverse of
`ρ_{i,λ} = σ_ii ⊕ ⨁_{m < c} (F_i x_i)^m ∘ η_i : E_i F_i ⊕ 1^{⊕ c} ⟶ F_i E_i` at the object `M`
(case `⟨λ, α_i^∨⟩ = -c ≤ 0` of (R4)): `σ' : F_i E_i M ⟶ E_i F_i M` and `δ_m : F_i E_i M ⟶ M`
are the entries of the inverse (column) matrix. -/
abbrev IsRhoNegInverseAt (i : I) (c : ℕ) (M : V)
    (σ' : (D.F i).obj ((D.E i).obj M) ⟶ (D.E i).obj ((D.F i).obj M))
    (δ : Fin c → ((D.F i).obj ((D.E i).obj M) ⟶ M)) : Prop :=
  -- `ρ ∘ ρ⁻¹ = 1` on `F_i E_i M`
  σ' ≫ (D.σ i i).app M + ∑ m : Fin c, δ m ≫ (D.cupDots i m).app M = 𝟙 _ ∧
  -- `ρ⁻¹ ∘ ρ = 1` on `E_i F_i M ⊕ M^{⊕ c}`
  (D.σ i i).app M ≫ σ' = 𝟙 _ ∧
  (∀ m : Fin c, (D.σ i i).app M ≫ δ m = 0) ∧
  (∀ m : Fin c, (D.cupDots i m).app M ≫ σ' = 0) ∧
  (∀ m m' : Fin c, (D.cupDots i m).app M ≫ δ m' = if m = m' then 𝟙 M else 0)

/-- Invertibility of `ρ_{i,λ} = σ_ii ⊕ ⨁_{m < c} (F_i x_i)^m ∘ η_i :
E_i F_i ⊕ 1^{⊕ c} ⟶ F_i E_i` at the object `M` (case `⟨λ, α_i^∨⟩ = -c ≤ 0` of (R4)):
there are `σ' : F_i E_i M ⟶ E_i F_i M` and `δ_m : F_i E_i M ⟶ M` forming a two-sided inverse. -/
def RhoNegInvertibleAt (i : I) (c : ℕ) (M : V) : Prop :=
  ∃ (σ' : (D.F i).obj ((D.E i).obj M) ⟶ (D.E i).obj ((D.F i).obj M))
    (δ : Fin c → ((D.F i).obj ((D.E i).obj M) ⟶ M)), D.IsRhoNegInverseAt i c M σ' δ

end KMData

/-- **Definition 4.2**: the datum `D` (for `I = Fin n`, the Dynkin diagram of `𝔰𝔩_{n+1}`) is a
2-representation of `𝒜_{n+1}`, with respect to simple roots `α : Fin n → Λ` and the pairing
`pairing lam i = ⟨lam, α_i^∨⟩`. -/
structure KMData.IsTwoRep {n : ℕ} {Λ : Type*} [AddCommGroup Λ] (D : KMData k (Fin n) Λ V)
    (α : Fin n → Λ) (pairing : Λ → Fin n → ℤ) : Prop where
  /-- (R2) `E_i` maps `𝒱_λ` to `𝒱_{λ + α_i}` -/
  E_wt : ∀ (i : Fin n) (lam : Λ) (M : V), D.wt lam M → D.wt (lam + α i) ((D.E i).obj M)
  /-- (R2) `F_i` maps `𝒱_λ` to `𝒱_{λ - α_i}` -/
  F_wt : ∀ (i : Fin n) (lam : Λ) (M : V), D.wt lam M → D.wt (lam - α i) ((D.F i).obj M)
  /-- (R3)(1), first equality, `i ≠ j`: `τ_ij ∘ x_i E_j - E_j x_i ∘ τ_ij = 0` -/
  dot_cross_left : ∀ (i j : Fin n), i ≠ j → ∀ M : V,
    (D.x i).app ((D.E j).obj M) ≫ D.τapp i j M -
      D.τapp i j M ≫ (D.E j).map ((D.x i).app M) = 0
  /-- (R3)(1), first equality, `i = j`: `τ_ii ∘ x_i E_i - E_i x_i ∘ τ_ii = 1` -/
  dot_cross_left_self : ∀ (i : Fin n) (M : V),
    (D.x i).app ((D.E i).obj M) ≫ D.τapp i i M -
      D.τapp i i M ≫ (D.E i).map ((D.x i).app M) = 𝟙 _
  /-- (R3)(1), second equality, `i ≠ j`: `x_j E_i ∘ τ_ij - τ_ij ∘ E_i x_j = 0` -/
  dot_cross_right : ∀ (i j : Fin n), i ≠ j → ∀ M : V,
    D.τapp i j M ≫ (D.x j).app ((D.E i).obj M) -
      (D.E i).map ((D.x j).app M) ≫ D.τapp i j M = 0
  /-- (R3)(1), second equality, `i = j`: `x_i E_i ∘ τ_ii - τ_ii ∘ E_i x_i = 1` -/
  dot_cross_right_self : ∀ (i : Fin n) (M : V),
    D.τapp i i M ≫ (D.x i).app ((D.E i).obj M) -
      (D.E i).map ((D.x i).app M) ≫ D.τapp i i M = 𝟙 _
  /-- (R3)(2): `τ_ii² = 0` -/
  cross_sq_self : ∀ (i : Fin n) (M : V), D.τapp i i M ≫ D.τapp i i M = 0
  /-- (R3)(2): `τ_ji ∘ τ_ij = x_i E_j - E_i x_j` if `j = i + 1` -/
  cross_sq_succ : ∀ (i j : Fin n), j.val = i.val + 1 → ∀ M : V,
    D.τapp i j M ≫ D.τapp j i M =
      (D.x i).app ((D.E j).obj M) - (D.E i).map ((D.x j).app M)
  /-- (R3)(2): `τ_ji ∘ τ_ij = E_i x_j - x_i E_j` if `j = i - 1` -/
  cross_sq_pred : ∀ (i j : Fin n), i.val = j.val + 1 → ∀ M : V,
    D.τapp i j M ≫ D.τapp j i M =
      (D.E i).map ((D.x j).app M) - (D.x i).app ((D.E j).obj M)
  /-- (R3)(2): `τ_ji ∘ τ_ij = 1` if `|i - j| > 1` -/
  cross_sq_far : ∀ (i j : Fin n), i.val + 1 < j.val ∨ j.val + 1 < i.val → ∀ M : V,
    D.τapp i j M ≫ D.τapp j i M = 𝟙 _
  /-- (R3)(3), `i = k ≠ j = i + 1`:
  `τ_ji E_i ∘ E_j τ_ii ∘ τ_ij E_i - E_i τ_ij ∘ τ_ii E_j ∘ E_i τ_ji = 1` -/
  braid_succ : ∀ (i j : Fin n), j.val = i.val + 1 → ∀ M : V,
    D.τapp i j ((D.E i).obj M) ≫ (D.E j).map (D.τapp i i M) ≫
        D.τapp j i ((D.E i).obj M) -
      (D.E i).map (D.τapp j i M) ≫ D.τapp i i ((D.E j).obj M) ≫
        (D.E i).map (D.τapp i j M) = 𝟙 _
  /-- (R3)(3), `i = k ≠ j = i - 1`:
  `τ_ji E_i ∘ E_j τ_ii ∘ τ_ij E_i - E_i τ_ij ∘ τ_ii E_j ∘ E_i τ_ji = -1` -/
  braid_pred : ∀ (i j : Fin n), i.val = j.val + 1 → ∀ M : V,
    D.τapp i j ((D.E i).obj M) ≫ (D.E j).map (D.τapp i i M) ≫
        D.τapp j i ((D.E i).obj M) -
      (D.E i).map (D.τapp j i M) ≫ D.τapp i i ((D.E j).obj M) ≫
        (D.E i).map (D.τapp i j M) = -𝟙 _
  /-- (R3)(3), all other cases:
  `τ_jk E_i ∘ E_j τ_ik ∘ τ_ij E_k - E_k τ_ij ∘ τ_ik E_j ∘ E_i τ_jk = 0`
  unless `i = k` and `|i - j| = 1`. -/
  braid_zero : ∀ (i j l : Fin n), ¬ (i = l ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)) → ∀ M : V,
    D.τapp i j ((D.E l).obj M) ≫ (D.E j).map (D.τapp i l M) ≫
        D.τapp j l ((D.E i).obj M) -
      (D.E i).map (D.τapp j l M) ≫ D.τapp i l ((D.E j).obj M) ≫
        (D.E l).map (D.τapp i j M) = 0
  /-- (R4): `σ_ij : E_j F_i ⇒ F_i E_j` is invertible for `i ≠ j` -/
  sigma_iso : ∀ (i j : Fin n), i ≠ j → IsIso (D.σ i j)
  /-- (R4): `ρ_{i,λ}` is invertible on `𝒱_λ` when `⟨λ, α_i^∨⟩ ≥ 0` -/
  rho_pos : ∀ (i : Fin n) (lam : Λ) (c : ℕ), pairing lam i = c → ∀ M : V, D.wt lam M →
    D.RhoPosInvertibleAt i c M
  /-- (R4): `ρ_{i,λ}` is invertible on `𝒱_λ` when `⟨λ, α_i^∨⟩ ≤ 0` -/
  rho_neg : ∀ (i : Fin n) (lam : Λ) (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M : V, D.wt lam M →
    D.RhoNegInvertibleAt i c M

end CatSW

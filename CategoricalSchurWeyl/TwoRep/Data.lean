/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# 2-representation data and strongly equivariant functors (paper, Section 4)

This file formalizes the *data* underlying a 2-representation of the 2-Kac–Moody algebra
(Definition 4.2 of the paper, items (R1)–(R3) without the relations), and, for such data,

* strongly equivariant endofunctors (Definition 4.3, `CatSW.StrEquivEnd`),
* strongly equivariant natural transformations (Definition 4.4, `CatSW.StrEquivEnd.Hom`),
* the category `End_𝒜(𝒱)` they form.

## Conventions (composition order)

The paper composes functors from right to left: `E_i G` means "first `G`, then `E_i`".
Mathlib's `⋙` is diagrammatic: `G ⋙ E` means "first `G`, then `E`".  Hence

| paper                | Lean                          |
|----------------------|-------------------------------|
| `E_i G`              | `G ⋙ E i`                     |
| `G E_i`              | `E i ⋙ G`                     |
| `E_i E_j`            | `E j ⋙ E i`                   |
| `η_i : 1 ⇒ F_i E_i`  | `(adj i).unit : 𝟭 ⟶ E i ⋙ F i` |
| `ε_i : E_i F_i ⇒ 1`  | `(adj i).counit : F i ⋙ E i ⟶ 𝟭` |
| `τ_ij : E_i E_j ⇒ E_j E_i` | `τ i j : E j ⋙ E i ⟶ E i ⋙ E j` |
| `ζ_i : E_i G ⇒ G E_i` | `ζ i : G ⋙ E i ≅ E i ⋙ G`    |

All identities between natural transformations are stated componentwise.

## Single-category formulation

As in Definition 4.2 (R1), the 2-representation lives on one `k`-linear category
`𝒱 = ⨁_λ 𝒱_λ`; the weight subcategories `𝒱_λ` are recorded as object properties `wt lam`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe w v u

/-- The data of Definition 4.2, (R1)–(R3), *without* the quiver Hecke and inversion relations:
a `k`-linear category `V` with weight subcategories `wt lam`, `k`-linear endofunctors `E i`, `F i`,
adjunctions `E i ⊣ F i` (whose unit and counit are the `η_i`, `ε_i` of the paper),
dots `x i : E_i ⇒ E_i` and crossings `τ i j : E_i E_j ⇒ E_j E_i`.

Only this data (and the triangle identities contained in `adj`) is needed to define strongly
equivariant functors; the relations (R3), (R4) are the predicate `KMData.IsTwoRep`. -/
structure KMData (k : Type w) [CommRing k] (I : Type*) (Λ : Type*)
    (V : Type u) [Category.{v} V] [Preadditive V] [Linear k V] where
  /-- the weight subcategories `𝒱_λ` -/
  wt : Λ → ObjectProperty V
  wt_iso : ∀ lam, (wt lam).IsClosedUnderIsomorphisms
  /-- the functors `E_i` -/
  E : I → V ⥤ V
  /-- the functors `F_i` -/
  F : I → V ⥤ V
  E_additive : ∀ i, (E i).Additive
  F_additive : ∀ i, (F i).Additive
  E_linear : ∀ i, (E i).Linear k
  F_linear : ∀ i, (F i).Linear k
  /-- the adjunction `E_i ⊣ F_i`, with unit `η_i : 1 ⇒ F_i E_i` and counit `ε_i : E_i F_i ⇒ 1` -/
  adj : ∀ i, E i ⊣ F i
  /-- the dot `x_i : E_i ⇒ E_i` -/
  x : ∀ i, E i ⟶ E i
  /-- the crossing `τ_ij : E_i E_j ⇒ E_j E_i` -/
  τ : ∀ i j, E j ⋙ E i ⟶ E i ⋙ E j

namespace KMData

attribute [instance] wt_iso E_additive F_additive E_linear F_linear

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V] (D : KMData k I Λ V)

/-- the unit `η_i : 1 ⇒ F_i E_i` -/
abbrev η (i : I) : 𝟭 V ⟶ D.E i ⋙ D.F i := (D.adj i).unit

/-- the counit `ε_i : E_i F_i ⇒ 1` -/
abbrev ε (i : I) : D.F i ⋙ D.E i ⟶ 𝟭 V := (D.adj i).counit

end KMData

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

/-- **Definition 4.3** (strongly equivariant endofunctor).  A `k`-linear endofunctor `G` of `𝒱`
preserving the weight subcategories, together with natural isomorphisms
`ζ_i : E_i G ⇒ G E_i`, such that

* (E1) the mate `ζ̄_i = (F_i G ε_i) ∘ (F_i ζ_i F_i) ∘ (η_i G F_i) : G F_i ⇒ F_i G` is invertible,
* (E2) `G x_i ∘ ζ_i = ζ_i ∘ x_i G`,
* (E3) `G τ_ij ∘ ζ_i E_j ∘ E_i ζ_j = ζ_j E_i ∘ E_j ζ_i ∘ τ_ij G`. -/
structure StrEquivEnd (D : KMData k I Λ V) where
  /-- the underlying functor -/
  G : V ⥤ V
  additive : G.Additive
  linear : G.Linear k
  /-- `G` restricts to `𝒱_λ → 𝒱_λ` for every weight `λ` -/
  map_wt : ∀ (lam : Λ) (M : V), D.wt lam M → D.wt lam (G.obj M)
  /-- the natural isomorphisms `ζ_i : E_i G ⇒ G E_i` -/
  ζ : ∀ i, G ⋙ D.E i ≅ D.E i ⋙ G
  /-- (E1): the mate of `ζ_i` under the adjunction `E_i ⊣ F_i` is invertible -/
  isIso_mate : ∀ i, IsIso (mateEquiv (D.adj i) (D.adj i) (ζ i).hom)
  /-- (E2): compatibility with dots -/
  dot : ∀ (i : I) (M : V),
    (ζ i).hom.app M ≫ G.map ((D.x i).app M) = (D.x i).app (G.obj M) ≫ (ζ i).hom.app M
  /-- (E3): compatibility with crossings -/
  cross : ∀ (i j : I) (M : V),
    (D.E i).map ((ζ j).hom.app M) ≫ (ζ i).hom.app ((D.E j).obj M) ≫ G.map ((D.τ i j).app M) =
      (D.τ i j).app (G.obj M) ≫ (D.E j).map ((ζ i).hom.app M) ≫ (ζ j).hom.app ((D.E i).obj M)

namespace StrEquivEnd

attribute [instance] additive linear isIso_mate

variable {D : KMData k I Λ V}

/-- The mate `ζ̄_i : G F_i ⇒ F_i G` of axiom (E1). -/
def mate (G : StrEquivEnd D) (i : I) : D.F i ⋙ G.G ⟶ G.G ⋙ D.F i :=
  mateEquiv (D.adj i) (D.adj i) (G.ζ i).hom

instance (G : StrEquivEnd D) (i : I) : IsIso (G.mate i) := G.isIso_mate i

/-- The formula for `ζ̄_i` displayed in Definition 4.3 (E1):
`ζ̄_i = (F_i G ε_i) ∘ (F_i ζ_i F_i) ∘ (η_i G F_i)`. -/
lemma mate_app (G : StrEquivEnd D) (i : I) (M : V) :
    (G.mate i).app M =
      (D.η i).app (G.G.obj ((D.F i).obj M)) ≫
        (D.F i).map ((G.ζ i).hom.app ((D.F i).obj M)) ≫
          (D.F i).map (G.G.map ((D.ε i).app M)) := by
  simp [mate, mateEquiv]

/-- `ζ'_i := ζ̄_i⁻¹ : F_i G ⇒ G F_i` (Definition 4.3 (E1)). -/
noncomputable def ζ' (G : StrEquivEnd D) (i : I) : G.G ⋙ D.F i ≅ D.F i ⋙ G.G :=
  (asIso (G.mate i)).symm

/-- **Definition 4.4** (strongly equivariant natural transformation):
a natural transformation `θ : G ⇒ H` with `θ E_i ∘ ζ_{G,i} = ζ_{H,i} ∘ E_i θ`. -/
@[ext]
structure Hom (G H : StrEquivEnd D) where
  /-- the underlying natural transformation -/
  nat : G.G ⟶ H.G
  comm : ∀ (i : I) (M : V),
    (G.ζ i).hom.app M ≫ nat.app ((D.E i).obj M) =
      (D.E i).map (nat.app M) ≫ (H.ζ i).hom.app M

attribute [reassoc] Hom.comm

/-- The category `End_𝒜(𝒱)` of strongly equivariant endofunctors and strongly equivariant
natural transformations. -/
instance : Category (StrEquivEnd D) where
  Hom := Hom
  id G := ⟨𝟙 G.G, fun i M => by simp⟩
  comp {G H K} α β := ⟨α.nat ≫ β.nat, fun i M => by
    simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc]
    rw [α.comm_assoc, β.comm]⟩

@[ext]
lemma hom_ext {G H : StrEquivEnd D} {α β : G ⟶ H} (h : α.nat = β.nat) : α = β :=
  Hom.ext h

@[simp] lemma id_nat (G : StrEquivEnd D) : (𝟙 G : G ⟶ G).nat = 𝟙 G.G := rfl

@[simp, reassoc] lemma comp_nat {G H K : StrEquivEnd D} (α : G ⟶ H) (β : H ⟶ K) :
    (α ≫ β).nat = α.nat ≫ β.nat := rfl

/-- The forgetful functor `End_𝒜(𝒱) ⥤ (𝒱 ⥤ 𝒱)`. -/
@[simps]
def forget (D : KMData k I Λ V) : StrEquivEnd D ⥤ (V ⥤ V) where
  obj G := G.G
  map α := α.nat

instance : (forget D).Faithful where
  map_injective h := hom_ext h

end StrEquivEnd

end CatSW

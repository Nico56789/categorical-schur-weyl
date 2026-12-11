/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.DoubleCentralizer.Main
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Left and right tensoring in a bicategory (setting of Section 6 of the paper)

In Section 6 of the paper, the 2-representation lives on a category of bimodules
`𝒱 = Hom(T, pt)`, the functors `E_i`, `F_i` are "tensor on the left with a `(T, T)`-bimodule",
and Soergel bimodules `ℬ ⊆ End(pt)` act by tensoring on the right.  Lemmas 6.2, 6.3 and
Proposition 6.4 (`StrEq`, `NatStrEq`, `prop:right-monoidal`) say that this yields a monoidal
functor `ℬ ⥤ End_𝒜(𝒱)^rev`; "both proofs boil down to the fact that `𝒜` acts by tensoring on
the left while `ℬ` acts by tensoring on the right".  This file formalizes this in an arbitrary
`k`-linear bicategory `𝔖`, by producing the input of `CommutingAction`
(`DoubleCentralizer/Action.lean`).

## Convention

We use Mathlib's diagrammatic composition of 1-morphisms: a 1-morphism `a ⟶ b` plays the role
of an `(a, b)`-bimodule and `≫` the role of `⊗`.  For `E : T ⟶ T`, `M : T ⟶ pt`,
`B : pt ⟶ pt`, the composite `E ≫ M` is the paper's `E ⊗ M` (left tensoring) and `M ≫ B` the
paper's `M ⊗ B` (right tensoring).

## Main declarations

* `PreadditiveBicategory 𝔖`, `LinearBicategory k 𝔖`: whiskering is additive / `k`-linear
  (Mathlib has no such class).
* `RegularData 𝔖 T pt I Λ`: 1-morphisms `E i, F i : T ⟶ T`, a bicategorical adjunction with unit
  `η_i : 𝟙 ⟶ F_i ≫ E_i` and counit `ε_i : E_i ≫ F_i ⟶ 𝟙`, dots, crossings, full subcategories
  `PV ⊆ (T ⟶ pt)`, `Pℬ ⊆ (pt ⟶ pt)` (monoidal) and weights.
* `RegularData.kmData : KMData k I Λ R.V` on `R.V := R.PV.FullSubcategory`, with
  `E_i = (E i ≫ -)`, `F_i = (F i ≫ -)`.
* `MonoidalRightAction R.ℬ R.V` with `M ⊙ᵣ B = M ≫ B` (on objects), action associator and
  unitor given by the associator and right unitor of `𝔖`.
* `(R.kmData.E i).RightLinear R.ℬ`, `(R.kmData.F i).RightLinear R.ℬ`, lineators the associators.
* `RegularData.commutingAction : CommutingAction R.kmData R.ℬ`.
* `RegularData.functor k : R.ℬ ⥤ StrEquivEnd R.kmData` (the paper's `F : ℬ ⥤ End_𝒜(𝒱)^rev`),
  monoidal, with simp lemmas for its components, and `RegularData.isEquivalence` (Theorem 6.12
  in this setting).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory

universe w w' v u

/-- A bicategory whose hom-categories are preadditive is *preadditive* if whiskering is additive,
i.e. horizontal composition of 2-morphisms is biadditive. -/
class PreadditiveBicategory (𝔖 : Type u) [Bicategory.{w', v} 𝔖]
    [∀ a b : 𝔖, Preadditive (a ⟶ b)] : Prop where
  whiskerLeft_add : ∀ {a b c : 𝔖} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h),
    f ◁ (η + θ) = f ◁ η + f ◁ θ
  add_whiskerRight : ∀ {a b c : 𝔖} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c),
    (η + θ) ▷ h = η ▷ h + θ ▷ h

/-- A bicategory whose hom-categories are `k`-linear is *`k`-linear* if whiskering is additive and
`k`-linear, i.e. horizontal composition of 2-morphisms is `k`-bilinear.  (Mathlib has no such
class.) -/
class LinearBicategory (k : Type w) [CommRing k] (𝔖 : Type u) [Bicategory.{w', v} 𝔖]
    [∀ a b : 𝔖, Preadditive (a ⟶ b)] [∀ a b : 𝔖, Linear k (a ⟶ b)] : Prop
    extends PreadditiveBicategory 𝔖 where
  whiskerLeft_smul : ∀ {a b c : 𝔖} (f : a ⟶ b) {g h : b ⟶ c} (r : k) (η : g ⟶ h),
    f ◁ (r • η) = r • (f ◁ η)
  smul_whiskerRight : ∀ {a b c : 𝔖} {f g : a ⟶ b} (r : k) (η : f ⟶ g) (h : b ⟶ c),
    (r • η) ▷ h = r • (η ▷ h)

section FullSub

variable {C : Type*} [Category* C] {P : ObjectProperty C}

/-- Addition of morphisms in a full subcategory. -/
lemma _root_.CategoryTheory.ObjectProperty.FullSubcategory.add_hom' [Preadditive C]
    {X Y : P.FullSubcategory} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

/-- Scalar multiplication of morphisms in a full subcategory. -/
lemma _root_.CategoryTheory.ObjectProperty.FullSubcategory.smul_hom' {k : Type*} [Semiring k]
    [Preadditive C] [Linear k C] {X Y : P.FullSubcategory} (r : k) (f : X ⟶ Y) :
    (r • f).hom = r • f.hom := rfl

end FullSub

/-- The data of a 2-representation "by left tensoring" in a bicategory `𝔖`, commuting with the
right tensoring by a monoidal full subcategory of `pt ⟶ pt` (setting of Section 6 of the paper:
`𝒱 = Hom(T, pt)` is a category of `(T, R)`-bimodules, `ℬ` are Soergel bimodules).

The adjunction `adj i` is a bicategorical adjunction `F i ⊣ E i` in Mathlib's sense, i.e. its
unit is `η_i : 𝟙 T ⟶ F i ≫ E i` and its counit is `ε_i : E i ≫ F i ⟶ 𝟙 T` (the paper's
`η_i : 1 ⇒ F_i E_i`, `ε_i : E_i F_i ⇒ 1`); it induces the adjunction
`(E i ≫ -) ⊣ (F i ≫ -)` on `T ⟶ pt` (`RegularData.adjFun`). -/
structure RegularData (𝔖 : Type u) [Bicategory.{w', v} 𝔖] (T pt : 𝔖) (I : Type*) (Λ : Type*)
    where
  /-- the objects of `𝒱 ⊆ (T ⟶ pt)` -/
  PV : ObjectProperty (T ⟶ pt)
  /-- the objects of `ℬ ⊆ (pt ⟶ pt)` -/
  Pℬ : ObjectProperty (pt ⟶ pt)
  /-- `ℬ` is a monoidal subcategory of `pt ⟶ pt` (for `f ⊗ g = f ≫ g`) -/
  Pℬ_monoidal : Pℬ.IsMonoidal
  /-- the weight subcategories -/
  wt : Λ → ObjectProperty (T ⟶ pt)
  wt_iso : ∀ lam, (wt lam).IsClosedUnderIsomorphisms
  /-- the 1-morphisms `E_i` -/
  E : I → (T ⟶ T)
  /-- the 1-morphisms `F_i` -/
  F : I → (T ⟶ T)
  /-- the adjunction, with unit `η_i : 𝟙 ⟶ F_i ≫ E_i` and counit `ε_i : E_i ≫ F_i ⟶ 𝟙` -/
  adj : ∀ i, Bicategory.Adjunction (F i) (E i)
  /-- the dots `x_i : E_i ⟶ E_i` -/
  x : ∀ i, E i ⟶ E i
  /-- the crossings `τ_ij : E_i E_j ⇒ E_j E_i` -/
  τ : ∀ i j, E i ≫ E j ⟶ E j ≫ E i
  PV_E : ∀ i M, PV M → PV (E i ≫ M)
  PV_F : ∀ i M, PV M → PV (F i ≫ M)
  PV_action : ∀ M B, PV M → Pℬ B → PV (M ≫ B)
  wt_action : ∀ lam M B, wt lam M → Pℬ B → wt lam (M ≫ B)

namespace RegularData

attribute [instance] Pℬ_monoidal

variable {𝔖 : Type u} [Bicategory.{w', v} 𝔖] {T pt : 𝔖} {I : Type*} {Λ : Type*}
  (R : RegularData 𝔖 T pt I Λ)

/-- `η_i : 1 ⇒ F_i E_i` -/
abbrev η (i : I) : 𝟙 T ⟶ R.F i ≫ R.E i := (R.adj i).unit

/-- `ε_i : E_i F_i ⇒ 1` -/
abbrev ε (i : I) : R.E i ≫ R.F i ⟶ 𝟙 T := (R.adj i).counit

/-- The category `𝒱`, a full subcategory of `T ⟶ pt`. -/
abbrev V := R.PV.FullSubcategory

/-- The monoidal category `ℬ`, a full monoidal subcategory of `pt ⟶ pt`. -/
abbrev ℬ := R.Pℬ.FullSubcategory

/-- Left tensoring `M ↦ X ≫ M` by a 1-morphism `X : T ⟶ T` preserving `𝒱`, as an endofunctor
of `𝒱`. -/
@[simps, implicit_reducible]
def leftFun (X : T ⟶ T) (hX : ∀ M, R.PV M → R.PV (X ≫ M)) : R.V ⥤ R.V where
  obj M := ⟨X ≫ M.obj, hX _ M.property⟩
  map f := ObjectProperty.homMk (X ◁ f.hom)

/-- Left tensoring by a 2-morphism `θ : X ⟶ Y`, components `θ ▷ M`. -/
@[simps]
def leftNat {X Y : T ⟶ T} (θ : X ⟶ Y) (hX : ∀ M, R.PV M → R.PV (X ≫ M))
    (hY : ∀ M, R.PV M → R.PV (Y ≫ M)) : R.leftFun X hX ⟶ R.leftFun Y hY where
  app M := ObjectProperty.homMk (θ ▷ M.obj)
  naturality M N f := by
    ext
    simp [whisker_exchange]

/-! ### The 2-representation data on `𝒱` -/

/-- The adjunction `(E_i ≫ -) ⊣ (F_i ≫ -)` on `𝒱` induced by the bicategorical adjunction
`R.adj i`: unit `M ⟶ F_i ≫ E_i ≫ M` and counit `E_i ≫ F_i ≫ M ⟶ M` are obtained from `η_i`,
`ε_i` by whiskering with `M` (and unitors/associators); the triangle identities are the zigzag
identities of `R.adj i`, whiskered by `M`. -/
@[simps]
def adjFun (i : I) : R.leftFun (R.E i) (R.PV_E i) ⊣ R.leftFun (R.F i) (R.PV_F i) where
  unit :=
    { app M := ObjectProperty.homMk
        (X := M) (Y := (R.leftFun (R.F i) (R.PV_F i)).obj ((R.leftFun (R.E i) (R.PV_E i)).obj M))
        ((λ_ M.obj).inv ≫ R.η i ▷ M.obj ≫ (α_ _ _ _).hom)
      naturality M N f := by
        ext
        simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, leftFun_map]
        simp only [Category.assoc]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right] }
  counit :=
    { app M := ObjectProperty.homMk
        (X := (R.leftFun (R.E i) (R.PV_E i)).obj ((R.leftFun (R.F i) (R.PV_F i)).obj M)) (Y := M)
        ((α_ _ _ _).inv ≫ R.ε i ▷ M.obj ≫ (λ_ M.obj).hom)
      naturality M N f := by
        ext
        simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, leftFun_map]
        simp only [Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality] }
  left_triangle_components M := by
    ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, leftFun_map,
      ObjectProperty.FullSubcategory.id_hom, leftFun_obj_obj]
    have h := (R.adj i).right_triangle
    calc _ = 𝟙 _ ⊗≫ (rightZigzag (R.η i) (R.ε i)) ▷ M.obj ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [h]; bicategory
  right_triangle_components M := by
    ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, leftFun_map,
      ObjectProperty.FullSubcategory.id_hom, leftFun_obj_obj]
    have h := (R.adj i).left_triangle
    calc _ = 𝟙 _ ⊗≫ (leftZigzag (R.η i) (R.ε i)) ▷ M.obj ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [h]; bicategory

/-- The crossing `τ_ij` on `𝒱`: components `E_i ≫ E_j ≫ M ⟶ E_j ≫ E_i ≫ M` given by
`τ i j ▷ M` (up to associators). -/
@[simps]
def τFun (i j : I) : R.leftFun (R.E j) (R.PV_E j) ⋙ R.leftFun (R.E i) (R.PV_E i) ⟶
    R.leftFun (R.E i) (R.PV_E i) ⋙ R.leftFun (R.E j) (R.PV_E j) where
  app M := ObjectProperty.homMk
    (X := (R.leftFun (R.E i) (R.PV_E i)).obj ((R.leftFun (R.E j) (R.PV_E j)).obj M))
    (Y := (R.leftFun (R.E j) (R.PV_E j)).obj ((R.leftFun (R.E i) (R.PV_E i)).obj M))
    ((α_ _ _ _).inv ≫ R.τ i j ▷ M.obj ≫ (α_ _ _ _).hom)
  naturality M N f := by
    ext
    simp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk_hom, leftFun_map, leftFun_obj_obj, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]

/-- The weight subcategories of `𝒱`. -/
def wtV (lam : Λ) : ObjectProperty R.V := fun M => R.wt lam M.obj

instance (lam : Λ) : (R.wtV lam).IsClosedUnderIsomorphisms :=
  ⟨fun e h => (R.wt_iso lam).of_iso (R.PV.ι.mapIso e) h⟩

/-! ### The right action of `ℬ` on `𝒱` -/

/-- The right action of `ℬ` on `𝒱` by right tensoring, `M ⊙ᵣ B = M ≫ B`; the action associator
`M ⊙ᵣ (B ⊗ B') ≅ (M ⊙ᵣ B) ⊙ᵣ B'` is the inverse associator of `𝔖`, the action unitor is the right
unitor of `𝔖`. -/
instance : MonoidalCategory.MonoidalRightAction R.ℬ R.V where
  actionObj M B := ⟨M.obj ≫ B.obj, R.PV_action _ _ M.property B.property⟩
  actionHomLeft f B := ObjectProperty.homMk (f.hom ▷ B.obj)
  actionHomRight M _ _ g := ObjectProperty.homMk (M.obj ◁ g.hom)
  actionAssocIso M B B' := R.PV.isoMk (α_ M.obj B.obj B'.obj).symm
  actionUnitIso M := R.PV.isoMk (ρ_ M.obj)
  actionHom_def f g := rfl
  actionHomRight_id := by intros; ext; simp
  id_actionHomLeft := by intros; ext; simp
  actionHom_comp := by intros; ext; simp [whisker_exchange_assoc]
  actionAssocIso_hom_naturality := by intros; ext; simp
  actionUnitIso_hom_naturality := by intros; ext; simp
  actionHomRight_whiskerRight := by intros; ext; simp
  whiskerRight_actionHomLeft := by intros; ext; simp
  actionHom_associator := by intros; ext; simp
  actionHom_leftUnitor := by intros; ext; simp
  actionHom_rightUnitor := by intros; ext; simp

open MonoidalCategory.MonoidalRightAction

@[simp] lemma actionObj_obj (M : R.V) (B : R.ℬ) : (M ⊙ᵣ B).obj = M.obj ≫ B.obj := rfl

@[simp] lemma actionHomLeft_hom {M N : R.V} (f : M ⟶ N) (B : R.ℬ) :
    (f ⊵ᵣ B).hom = f.hom ▷ B.obj := rfl

@[simp] lemma actionHomRight_hom (M : R.V) {B B' : R.ℬ} (g : B ⟶ B') :
    (M ⊴ᵣ g).hom = M.obj ◁ g.hom := rfl

@[simp] lemma actionAssocIso_hom_hom (M : R.V) (B B' : R.ℬ) :
    (αᵣ M B B').hom.hom = (α_ M.obj B.obj B'.obj).inv := rfl

@[simp] lemma actionAssocIso_inv_hom (M : R.V) (B B' : R.ℬ) :
    (αᵣ M B B').inv.hom = (α_ M.obj B.obj B'.obj).hom := rfl

@[simp] lemma actionUnitIso_hom_hom (M : R.V) : (ρᵣ[R.ℬ] M).hom.hom = (ρ_ M.obj).hom := rfl

@[simp] lemma actionUnitIso_inv_hom (M : R.V) : (ρᵣ[R.ℬ] M).inv.hom = (ρ_ M.obj).inv := rfl

/-- Left tensoring is a module functor for the right action ("left and right tensoring commute"):
the lineator `μᵣ : (X ≫ M) ≫ B ⟶ X ≫ (M ≫ B)` is the associator. -/
instance (X : T ⟶ T) (hX : ∀ M, R.PV M → R.PV (X ≫ M)) : (R.leftFun X hX).RightLinear R.ℬ where
  μᵣ M B := ObjectProperty.homMk (X := (R.leftFun X hX).obj M ⊙ᵣ B)
    (Y := (R.leftFun X hX).obj (M ⊙ᵣ B)) (α_ X M.obj B.obj).hom
  δᵣ M B := ObjectProperty.homMk (X := (R.leftFun X hX).obj (M ⊙ᵣ B))
    (Y := (R.leftFun X hX).obj M ⊙ᵣ B) (α_ X M.obj B.obj).inv
  μᵣ_naturality_right := by intros; ext; simp
  μᵣ_naturality_left := by intros; ext; simp
  μᵣ_associativity := by intros; ext; simp
  μᵣ_unitality := by intros; ext; simp
  δᵣ_naturality_right := by intros; ext; simp
  δᵣ_naturality_left := by intros; ext; simp
  δᵣ_associativity := by intros; ext; simp
  δᵣ_unitality_inv := by intros; ext; simp
  μᵣ_comp_δᵣ := by intros; ext; simp
  δᵣ_comp_μᵣ := by intros; ext; simp

open Functor.LaxRightLinear Functor.OplaxRightLinear in
@[simp] lemma leftFun_μᵣ_hom (X : T ⟶ T) (hX : ∀ M, R.PV M → R.PV (X ≫ M)) (M : R.V)
    (B : R.ℬ) :
    (μᵣ (R.leftFun X hX) M B).hom = (α_ X M.obj B.obj).hom := rfl

open Functor.LaxRightLinear Functor.OplaxRightLinear in
@[simp] lemma leftFun_δᵣ_hom (X : T ⟶ T) (hX : ∀ M, R.PV M → R.PV (X ≫ M)) (M : R.V)
    (B : R.ℬ) :
    (δᵣ (R.leftFun X hX) M B).hom = (α_ X M.obj B.obj).inv := rfl

section Additive

variable [∀ a b : 𝔖, Preadditive (a ⟶ b)] [PreadditiveBicategory 𝔖]

instance (X : T ⟶ T) (hX : ∀ M, R.PV M → R.PV (X ≫ M)) : (R.leftFun X hX).Additive where
  map_add {M N f g} := by
    ext
    simp [ObjectProperty.FullSubcategory.add_hom', PreadditiveBicategory.whiskerLeft_add]

end Additive

section Linear

variable {k : Type w} [CommRing k] [∀ a b : 𝔖, Preadditive (a ⟶ b)] [∀ a b : 𝔖, Linear k (a ⟶ b)]
  [LinearBicategory k 𝔖] {pairing : Λ → I → ℤ}

instance (X : T ⟶ T) (hX : ∀ M, R.PV M → R.PV (X ≫ M)) : (R.leftFun X hX).Linear k where
  map_smul {M N} f r := by
    ext
    simp [ObjectProperty.FullSubcategory.smul_hom', LinearBicategory.whiskerLeft_smul]

/-- The 2-representation data on `𝒱`: `E_i = (E i ≫ -)`, `F_i = (F i ≫ -)`, adjunctions
`R.adjFun i`, dots `x i ▷ -`, crossings `R.τFun i j`, weights `R.wtV`. -/
def kmData : KMData k I Λ R.V where
  wt := R.wtV
  wt_iso _ := inferInstance
  E i := R.leftFun (R.E i) (R.PV_E i)
  F i := R.leftFun (R.F i) (R.PV_F i)
  E_additive _ := inferInstance
  F_additive _ := inferInstance
  E_linear _ := inferInstance
  F_linear _ := inferInstance
  adj := R.adjFun
  x i := R.leftNat (R.x i) (R.PV_E i) (R.PV_E i)
  τ := R.τFun

section simpLemmas

variable (i j : I) (lam : Λ) (M : R.V)

@[simp] lemma kmData_wt : (R.kmData (k := k)).wt lam M ↔ R.wt lam M.obj := Iff.rfl

@[simp] lemma kmData_E_obj_obj : (((R.kmData (k := k)).E i).obj M).obj = R.E i ≫ M.obj := rfl

@[simp] lemma kmData_F_obj_obj : (((R.kmData (k := k)).F i).obj M).obj = R.F i ≫ M.obj := rfl

@[simp] lemma kmData_E_map_hom {M N : R.V} (f : M ⟶ N) :
    (((R.kmData (k := k)).E i).map f).hom = R.E i ◁ f.hom := rfl

@[simp] lemma kmData_F_map_hom {M N : R.V} (f : M ⟶ N) :
    (((R.kmData (k := k)).F i).map f).hom = R.F i ◁ f.hom := rfl

@[simp] lemma kmData_x_app_hom : (((R.kmData (k := k)).x i).app M).hom = R.x i ▷ M.obj := rfl

@[simp] lemma kmData_τ_app_hom : (((R.kmData (k := k)).τ i j).app M).hom =
    (α_ (R.E i) (R.E j) M.obj).inv ≫ R.τ i j ▷ M.obj ≫ (α_ (R.E j) (R.E i) M.obj).hom := rfl

@[simp] lemma kmData_η_app_hom : (((R.kmData (k := k)).η i).app M).hom =
    (λ_ M.obj).inv ≫ R.η i ▷ M.obj ≫ (α_ (R.F i) (R.E i) M.obj).hom := rfl

@[simp] lemma kmData_ε_app_hom : (((R.kmData (k := k)).ε i).app M).hom =
    (α_ (R.E i) (R.F i) M.obj).inv ≫ R.ε i ▷ M.obj ≫ (λ_ M.obj).hom := rfl

end simpLemmas

instance (i : I) : ((R.kmData (k := k)).E i).RightLinear R.ℬ :=
  inferInstanceAs ((R.leftFun (R.E i) (R.PV_E i)).RightLinear R.ℬ)

instance (i : I) : ((R.kmData (k := k)).F i).RightLinear R.ℬ :=
  inferInstanceAs ((R.leftFun (R.F i) (R.PV_F i)).RightLinear R.ℬ)

open Functor.LaxRightLinear Functor.OplaxRightLinear in
@[simp] lemma kmData_E_μᵣ_hom (i : I) (M : R.V) (B : R.ℬ) :
    (μᵣ ((R.kmData (k := k)).E i) M B).hom = (α_ (R.E i) M.obj B.obj).hom := rfl

open Functor.LaxRightLinear Functor.OplaxRightLinear in
@[simp] lemma kmData_E_δᵣ_hom (i : I) (M : R.V) (B : R.ℬ) :
    (δᵣ ((R.kmData (k := k)).E i) M B).hom = (α_ (R.E i) M.obj B.obj).inv := rfl

open Functor.LaxRightLinear Functor.OplaxRightLinear in
@[simp] lemma kmData_F_μᵣ_hom (i : I) (M : R.V) (B : R.ℬ) :
    (μᵣ ((R.kmData (k := k)).F i) M B).hom = (α_ (R.F i) M.obj B.obj).hom := rfl

open Functor.LaxRightLinear Functor.OplaxRightLinear in
@[simp] lemma kmData_F_δᵣ_hom (i : I) (M : R.V) (B : R.ℬ) :
    (δᵣ ((R.kmData (k := k)).F i) M B).hom = (α_ (R.F i) M.obj B.obj).inv := rfl

/-- The right action of `ℬ` on `𝒱` commutes with the 2-representation `R.kmData`: the
compatibilities of the lineators (associators) with `x_i`, `τ_ij`, `ε_i` are naturality of the
associator; additivity and linearity of `- ≫ B` is `LinearBicategory`. -/
theorem commutingAction : CommutingAction (R.kmData (k := k)) R.ℬ where
  actionRight_additive B := ⟨fun {M N} f g => by
    ext
    exact PreadditiveBicategory.add_whiskerRight f.hom g.hom B.obj⟩
  actionRight_linear B := ⟨fun {M N} f r => by
    ext
    exact LinearBicategory.smul_whiskerRight r f.hom B.obj⟩
  action_wt lam M B h := R.wt_action lam M.obj B.obj h B.property
  x_linear i M B := by ext; simp
  τ_linear i j M B := by ext; simp
  ε_linear i M B := by ext; simp

/-! ### The monoidal functor `Φ : ℬ ⥤ End_𝒜(𝒱)^rev` -/

variable (k) in
/-- The functor `Φ : ℬ ⥤ End_𝒜(𝒱)^rev`, `B ↦ (- ≫ B, ζ^B)` (paper: `F(B) = (- ⊗_R B, ζ^B)`). -/
abbrev functor : R.ℬ ⥤ StrEquivEnd (R.kmData (k := k)) := (R.commutingAction (k := k)).functor

variable (k) in
/-- **Proposition 6.4** in the bicategorical setting: `Φ` is monoidal. -/
instance : (R.functor k).Monoidal := (R.commutingAction (k := k)).functorMonoidal

section functorSimp

variable (B B' : R.ℬ) (M : R.V)

@[simp] lemma functor_obj_G_obj_obj : (((R.functor k).obj B).G.obj M).obj = M.obj ≫ B.obj := rfl

@[simp] lemma functor_obj_G_map_hom {M N : R.V} (f : M ⟶ N) :
    (((R.functor k).obj B).G.map f).hom = f.hom ▷ B.obj := rfl

@[simp] lemma functor_map_nat_app_hom {B B' : R.ℬ} (g : B ⟶ B') :
    (((R.functor k).map g).nat.app M).hom = M.obj ◁ g.hom := rfl

@[simp] lemma functor_obj_ζ_hom_app_hom (i : I) :
    ((((R.functor k).obj B).ζ i).hom.app M).hom = (α_ (R.E i) M.obj B.obj).inv := rfl

@[simp] lemma functor_obj_ζ_inv_app_hom (i : I) :
    ((((R.functor k).obj B).ζ i).inv.app M).hom = (α_ (R.E i) M.obj B.obj).hom := rfl

open Functor.LaxMonoidal Functor.OplaxMonoidal

@[simp] lemma functor_μ_nat_app_hom :
    ((μ (R.functor k) B B').nat.app M).hom = (α_ M.obj B.obj B'.obj).hom := rfl

@[simp] lemma functor_δ_nat_app_hom :
    ((δ (R.functor k) B B').nat.app M).hom = (α_ M.obj B.obj B'.obj).inv := rfl

@[simp] lemma functor_ε_nat_app_hom :
    ((Functor.LaxMonoidal.ε (R.functor k)).nat.app M).hom = (ρ_ M.obj).inv := rfl

@[simp] lemma functor_η_nat_app_hom :
    ((Functor.OplaxMonoidal.η (R.functor k)).nat.app M).hom = (ρ_ M.obj).hom := rfl

end functorSimp

/-! ### The main theorem in the bicategorical setting -/

/-- **Theorem 6.12** (abstract form, `CommutingAction.isEquivalence`) for the bicategorical
setting: under the hypotheses of the abstract Propositions 6.6 and 6.11 (copied verbatim, for
`D := R.kmData` and `h.functor := R.functor k`), the functor `Φ : ℬ ⥤ End_𝒜(𝒱)^rev`,
`B ↦ (- ≫ B, ζ^B)`, is an equivalence of categories (and it is monoidal, see the instance above).
-/
theorem isEquivalence
    -- hypotheses of the abstract Proposition 6.6 (`faithful_of_generator`, `full_of_generator`)
    (om : Λ) (Rω : R.V)
    (h_inj : ∀ {B B' : R.ℬ} (f g : B ⟶ B'),
      ((R.functor k).map f).nat.app Rω = ((R.functor k).map g).nat.app Rω → f = g)
    (h_lift : ∀ {B B' : R.ℬ}
      (φ : ((R.functor k).obj B).G.obj Rω ⟶ ((R.functor k).obj B').G.obj Rω),
      (∀ a : Rω ⟶ Rω, ((R.functor k).obj B).G.map a ≫ φ = φ ≫ ((R.functor k).obj B').G.map a) →
        ∃ g : B ⟶ B', ((R.functor k).map g).nat.app Rω = φ)
    (h_genω : ∀ (M : R.V), (R.kmData (k := k)).wt om M → ∀ (B : R.ℬ) {X : R.V}
      (u v : ((R.functor k).obj B).G.obj M ⟶ X),
      (∀ f : Rω ⟶ M, ((R.functor k).obj B).G.map f ≫ u = ((R.functor k).obj B).G.map f ≫ v) →
        u = v)
    (h_reach : ∀ M : R.V, Reach (R.kmData (k := k)) ((R.kmData (k := k)).wt om) M)
    -- hypotheses of the abstract Proposition 6.11 (`essSurj_of_generator`)
    (Z : CentralSystem (R.kmData (k := k))) (hZnat : Z.IsNatural)
    (hZ : ∀ G : StrEquivEnd (R.kmData (k := k)), G.RespectsCentral Z)
    (mu0 : Λ) (R₀ : R.V) (hR₀ : (R.kmData (k := k)).wt mu0 R₀)
    (h_img : ∀ M : R.V, (R.kmData (k := k)).wt mu0 M →
      ∃ B : R.ℬ, Nonempty (((R.functor k).obj B).G.obj R₀ ≅ M))
    (h_gen₀ : ∀ M : R.V, ∃ (ι : Type) (_ : Fintype ι) (W : ι → Word I)
      (inc : ∀ j, M ⟶ ((W j).functor (R.kmData (k := k))).obj R₀)
      (pr : ∀ j, ((W j).functor (R.kmData (k := k))).obj R₀ ⟶ M),
      ∑ j, inc j ≫ pr j = 𝟙 M)
    (h_full : ∀ (W W' : Word I)
      (φ : (W.functor (R.kmData (k := k))).obj R₀ ⟶ (W'.functor (R.kmData (k := k))).obj R₀),
      ∃ a : WtFamily (R.kmData (k := k)) mu0 W W', Diag (R.kmData (k := k)) pairing Z mu0 W W' a ∧
        a R₀ hR₀ = φ) :
    (R.functor k).IsEquivalence :=
  (R.commutingAction (k := k)).isEquivalence om Rω h_inj h_lift h_genω h_reach Z hZnat hZ mu0 R₀
    hR₀ h_img h_gen₀ h_full

/-- **Theorem 6.12** in the bicategorical setting, with bundled hypotheses. -/
theorem isEquivalence' {om : Λ} {Rω : R.V} {Z : CentralSystem (R.kmData (k := k))} {mu0 : Λ}
    {R₀ : R.V} (hff : FFHyp (R.functor k) om Rω) (hes : ESHyp (R.functor k) pairing Z mu0 R₀) :
    (R.functor k).IsEquivalence :=
  (R.commutingAction (k := k)).isEquivalence' hff hes

end Linear

end RegularData

end CatSW

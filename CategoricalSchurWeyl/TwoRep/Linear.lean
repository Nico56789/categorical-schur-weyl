/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoRep.Monoidal
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Linear
public import CategoricalSchurWeyl.DoubleCentralizer.Graded

/-!
# `End_𝒜(𝒱)` is a `k`-linear monoidal category

For a datum `D : KMData k I Λ V`, the morphisms of `StrEquivEnd D` (strongly equivariant natural
transformations, Definition 4.4) form a `k`-module: sums, negatives and scalar multiples of natural
transformations are computed componentwise, and the equivariance condition
`θ E_i ∘ ζ_{G,i} = ζ_{H,i} ∘ E_i θ` is preserved because `E_i` is additive and `k`-linear.

* `StrEquivEnd.instPreadditive`, `StrEquivEnd.instLinear`: `Preadditive (StrEquivEnd D)` and
  `Linear k (StrEquivEnd D)`, with `(α + β).nat = α.nat + β.nat`, `(c • α).nat = c • α.nat`.
* `StrEquivEnd.instMonoidalPreadditive`, `StrEquivEnd.instMonoidalLinear`: the tensor product
  of morphisms is bilinear.  For the right whiskering `(α ▷ H).nat.app M = H.G.map (α.nat.app M)`
  this uses that the underlying functor `H.G` of a strongly equivariant functor is additive and
  `k`-linear (part of `StrEquivEnd`).
* `StrEquivEnd.forget D` is additive and `k`-linear.

## Graded version

`End^gr_𝒜(𝒱) = EndGr D` is a wide subcategory (degree-`0` morphisms) of a full subcategory of
`End_𝒜(𝒱)`.  Degree-`0` morphisms are closed under sums and zero by the axioms of `HomGrading`,
but negatives and scalar multiples are not covered by these axioms.  We add two mixin classes
`HomGrading.IsNegClosed C`, `HomGrading.IsSMulClosed k C` and, for a wide subcategory
`WideSubcategory P` of a preadditive (`k`-linear) category with `P` closed under the
corresponding operations (`MorphismPropertyAdditive P`, `MorphismPropertyLinear k P`), the
instances `Preadditive`, `Linear k`, `MonoidalPreadditive`, `MonoidalLinear`.  This gives
the `k`-linear monoidal structures of `EndGr D` and of `Deg0 ℬ`, and `CatSW.Φgr` is additive and
`k`-linear when `Φ` is (`Φgr_additive`, `Φgr_linear`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

namespace StrEquivEnd

variable {D : KMData k I Λ V}

section Ops

variable {G H : StrEquivEnd D}

instance : Zero (G ⟶ H) :=
  ⟨⟨0, fun i M => by simp⟩⟩

instance : Add (G ⟶ H) :=
  ⟨fun α β => ⟨α.nat + β.nat, fun i M => by
    simp only [NatTrans.app_add, Preadditive.comp_add, Functor.map_add, Preadditive.add_comp,
      α.comm, β.comm]⟩⟩

instance : Neg (G ⟶ H) :=
  ⟨fun α => ⟨-α.nat, fun i M => by
    simp only [NatTrans.app_neg, Preadditive.comp_neg, Functor.map_neg, Preadditive.neg_comp,
      α.comm]⟩⟩

instance : Sub (G ⟶ H) :=
  ⟨fun α β => ⟨α.nat - β.nat, fun i M => by
    simp only [NatTrans.app_sub, Preadditive.comp_sub, Functor.map_sub, Preadditive.sub_comp,
      α.comm, β.comm]⟩⟩

instance : SMul ℕ (G ⟶ H) :=
  ⟨fun c α => ⟨c • α.nat, fun i M => by
    simp only [NatTrans.app_nsmul, Preadditive.comp_nsmul, Functor.map_nsmul,
      Preadditive.nsmul_comp, α.comm]⟩⟩

instance : SMul ℤ (G ⟶ H) :=
  ⟨fun c α => ⟨c • α.nat, fun i M => by
    simp only [NatTrans.app_zsmul, Preadditive.comp_zsmul, Functor.map_zsmul,
      Preadditive.zsmul_comp, α.comm]⟩⟩

instance : SMul k (G ⟶ H) :=
  ⟨fun c α => ⟨c • α.nat, fun i M => by
    simp only [NatTrans.app_smul, Linear.comp_smul, Functor.map_smul, Linear.smul_comp,
      α.comm]⟩⟩

@[simp] lemma zero_nat : (0 : G ⟶ H).nat = 0 := rfl
@[simp] lemma add_nat (α β : G ⟶ H) : (α + β).nat = α.nat + β.nat := rfl
@[simp] lemma neg_nat (α : G ⟶ H) : (-α).nat = -α.nat := rfl
@[simp] lemma sub_nat (α β : G ⟶ H) : (α - β).nat = α.nat - β.nat := rfl
@[simp] lemma nsmul_nat (c : ℕ) (α : G ⟶ H) : (c • α).nat = c • α.nat := rfl
@[simp] lemma zsmul_nat (c : ℤ) (α : G ⟶ H) : (c • α).nat = c • α.nat := rfl
@[simp] lemma smul_nat (c : k) (α : G ⟶ H) : (c • α).nat = c • α.nat := rfl

lemma nat_injective : Function.Injective (fun α : G ⟶ H => α.nat) := fun _ _ h => hom_ext h

instance : AddCommGroup (G ⟶ H) :=
  Function.Injective.addCommGroup (fun α : G ⟶ H => α.nat) nat_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- `α ↦ α.nat` as an additive homomorphism. -/
@[simps]
def natAddHom : (G ⟶ H) →+ (G.G ⟶ H.G) where
  toFun α := α.nat
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module k (G ⟶ H) :=
  Function.Injective.module k natAddHom nat_injective (fun _ _ => rfl)

end Ops

/-- `End_𝒜(𝒱)` is preadditive (componentwise addition of natural transformations). -/
instance instPreadditive : Preadditive (StrEquivEnd D) where
  add_comp _ _ _ _ _ _ := by ext1; simp [Preadditive.add_comp]
  comp_add _ _ _ _ _ _ := by ext1; simp [Preadditive.comp_add]

/-- `End_𝒜(𝒱)` is `k`-linear (componentwise scalar multiplication). -/
instance instLinear : Linear k (StrEquivEnd D) where
  smul_comp _ _ _ _ _ _ := by ext1; simp [Linear.smul_comp]
  comp_smul _ _ _ _ _ _ := by ext1; simp [Linear.comp_smul]

@[simp] lemma add_nat_app {G H : StrEquivEnd D} (α β : G ⟶ H) (M : V) :
    (α + β).nat.app M = α.nat.app M + β.nat.app M := rfl

@[simp] lemma neg_nat_app {G H : StrEquivEnd D} (α : G ⟶ H) (M : V) :
    (-α).nat.app M = -α.nat.app M := rfl

@[simp] lemma zero_nat_app {G H : StrEquivEnd D} (M : V) :
    (0 : G ⟶ H).nat.app M = 0 := rfl

@[simp] lemma smul_nat_app {G H : StrEquivEnd D} (c : k) (α : G ⟶ H) (M : V) :
    (c • α).nat.app M = c • α.nat.app M := rfl

/-- The forgetful functor `End_𝒜(𝒱) ⥤ (𝒱 ⥤ 𝒱)` is additive. -/
instance : (forget D).Additive where
  map_add := rfl

/-- The forgetful functor `End_𝒜(𝒱) ⥤ (𝒱 ⥤ 𝒱)` is `k`-linear. -/
instance : (forget D).Linear k where
  map_smul _ _ := rfl

/-- The tensor product of `End_𝒜(𝒱)` is additive in each variable. -/
instance instMonoidalPreadditive : MonoidalPreadditive (StrEquivEnd D) where
  whiskerLeft_zero := by intros; ext1; ext M; simp
  zero_whiskerRight := by intros; ext1; ext M; simp
  whiskerLeft_add := by intros; ext1; ext M; simp
  add_whiskerRight := by intros; ext1; ext M; simp

/-- The tensor product of `End_𝒜(𝒱)` is `k`-bilinear. -/
instance instMonoidalLinear : MonoidalLinear k (StrEquivEnd D) where
  whiskerLeft_smul := by intros; ext1; ext M; simp
  smul_whiskerRight := by intros; ext1; ext M; simp

end StrEquivEnd

/-! ### Wide subcategories closed under the linear operations -/

section Wide

variable {C : Type*} [Category* C] [Preadditive C]

/-- A morphism property of a preadditive category containing the zero morphisms and closed under
sums and negatives. -/
class MorphismPropertyAdditive (P : MorphismProperty C) : Prop where
  zero_mem : ∀ {X Y : C}, P (0 : X ⟶ Y)
  add_mem : ∀ {X Y : C} {f g : X ⟶ Y}, P f → P g → P (f + g)
  neg_mem : ∀ {X Y : C} {f : X ⟶ Y}, P f → P (-f)

/-- A morphism property of a `k`-linear category closed under scalar multiplication. -/
class MorphismPropertyLinear (k : Type w) [Semiring k] [Linear k C] (P : MorphismProperty C) :
    Prop where
  smul_mem : ∀ {X Y : C} (c : k) {f : X ⟶ Y}, P f → P (c • f)

namespace MorphismPropertyAdditive

variable (P : MorphismProperty C) [MorphismPropertyAdditive P]

lemma nsmul_mem {X Y : C} {f : X ⟶ Y} (hf : P f) : ∀ c : ℕ, P (c • f)
  | 0 => by rw [zero_smul]; exact zero_mem
  | c + 1 => by rw [succ_nsmul]; exact add_mem (nsmul_mem hf c) hf

lemma zsmul_mem {X Y : C} {f : X ⟶ Y} (hf : P f) : ∀ c : ℤ, P (c • f)
  | Int.ofNat c => by rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact nsmul_mem P hf c
  | Int.negSucc c => by rw [negSucc_zsmul]; exact neg_mem (nsmul_mem P hf (c + 1))

lemma sub_mem {X Y : C} {f g : X ⟶ Y} (hf : P f) (hg : P g) : P (f - g) := by
  rw [sub_eq_add_neg]; exact add_mem hf (neg_mem hg)

end MorphismPropertyAdditive

namespace WideSub

open MorphismPropertyAdditive

variable (P : MorphismProperty C) [P.IsMultiplicative] [MorphismPropertyAdditive P]

section Ops

variable {X Y : WideSubcategory P}

instance : Zero (X ⟶ Y) := ⟨⟨0, zero_mem⟩⟩
instance : Add (X ⟶ Y) := ⟨fun f g => ⟨f.hom + g.hom, add_mem f.property g.property⟩⟩
instance : Neg (X ⟶ Y) := ⟨fun f => ⟨-f.hom, neg_mem f.property⟩⟩
instance : Sub (X ⟶ Y) := ⟨fun f g => ⟨f.hom - g.hom, sub_mem P f.property g.property⟩⟩
instance : SMul ℕ (X ⟶ Y) := ⟨fun c f => ⟨c • f.hom, nsmul_mem P f.property c⟩⟩
instance : SMul ℤ (X ⟶ Y) := ⟨fun c f => ⟨c • f.hom, zsmul_mem P f.property c⟩⟩

@[simp] lemma zero_hom : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] lemma add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl
@[simp] lemma neg_hom (f : X ⟶ Y) : (-f).hom = -f.hom := rfl
@[simp] lemma sub_hom (f g : X ⟶ Y) : (f - g).hom = f.hom - g.hom := rfl

omit [Preadditive C] [MorphismPropertyAdditive P] in
lemma hom_injective : Function.Injective (fun f : X ⟶ Y => f.hom) :=
  fun _ _ h => WideSubcategory.hom_ext _ h

instance : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup (fun f : X ⟶ Y => f.hom) (hom_injective P) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Ops

/-- A wide subcategory whose morphisms are closed under the additive group operations is
preadditive. -/
instance instPreadditive : Preadditive (WideSubcategory P) where
  add_comp _ _ _ _ _ _ := WideSubcategory.hom_ext _ (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := WideSubcategory.hom_ext _ (Preadditive.comp_add _ _ _ _ _ _)

/-- The inclusion of the wide subcategory is additive. -/
instance : (wideSubcategoryInclusion P).Additive where
  map_add := rfl

section Linear

variable (k : Type w) [CommRing k] [Linear k C] [MorphismPropertyLinear k P]

instance {X Y : WideSubcategory P} : SMul k (X ⟶ Y) :=
  ⟨fun c f => ⟨c • f.hom, MorphismPropertyLinear.smul_mem c f.property⟩⟩

omit [MorphismPropertyAdditive P] in
@[simp] lemma smul_hom {X Y : WideSubcategory P} (c : k) (f : X ⟶ Y) :
    (c • f).hom = c • f.hom := rfl

/-- `f ↦ f.hom` as an additive homomorphism. -/
@[simps]
def homAddHom (X Y : WideSubcategory P) : (X ⟶ Y) →+ (X.obj ⟶ Y.obj) where
  toFun f := f.hom
  map_zero' := rfl
  map_add' _ _ := rfl

instance {X Y : WideSubcategory P} : Module k (X ⟶ Y) :=
  Function.Injective.module k (homAddHom P X Y) (hom_injective P) (fun _ _ => rfl)

/-- A wide subcategory whose morphisms are closed under the `k`-module operations is
`k`-linear. -/
instance instLinear : Linear k (WideSubcategory P) where
  smul_comp _ _ _ _ _ _ := WideSubcategory.hom_ext _ (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := WideSubcategory.hom_ext _ (Linear.comp_smul _ _ _ _ _ _)

/-- The inclusion of the wide subcategory is `k`-linear. -/
instance : (wideSubcategoryInclusion P).Linear k where
  map_smul _ _ := rfl

end Linear

section Monoidal

variable [MonoidalCategory C] [P.IsMonoidalStable]

-- `WideSubcategory P` needs `[P.IsMultiplicative]`, which `[P.IsMonoidalStable]` also implies.
set_option linter.overlappingInstances false in
instance [MonoidalPreadditive C] : MonoidalPreadditive (WideSubcategory P) where
  whiskerLeft_zero := WideSubcategory.hom_ext _ MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := WideSubcategory.hom_ext _ MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add _ _ := WideSubcategory.hom_ext _ (MonoidalPreadditive.whiskerLeft_add _ _)
  add_whiskerRight _ _ := WideSubcategory.hom_ext _ (MonoidalPreadditive.add_whiskerRight _ _)

set_option linter.overlappingInstances false in
instance (k : Type w) [CommRing k] [Linear k C] [MorphismPropertyLinear k P]
    [MonoidalPreadditive C] [MonoidalLinear k C] : MonoidalLinear k (WideSubcategory P) where
  whiskerLeft_smul _ _ _ _ _ := WideSubcategory.hom_ext _ (MonoidalLinear.whiskerLeft_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ := WideSubcategory.hom_ext _ (MonoidalLinear.smul_whiskerRight _ _ _)

end Monoidal

end WideSub

end Wide

/-! ### Gradings closed under negation and scalars; `EndGr D`, `Deg0 ℬ` -/

/-- Mixin to `HomGrading`: the negative of a morphism of degree `d` has degree `d`. -/
class HomGrading.IsNegClosed (C : Type*) [Category* C] [Preadditive C] [HomGrading C] :
    Prop where
  isDeg_neg : ∀ {M N : C} {f : M ⟶ N} {d : ℤ}, IsDeg f d → IsDeg (-f) d

/-- Mixin to `HomGrading`: scalar multiples of a morphism of degree `d` have degree `d`. -/
class HomGrading.IsSMulClosed (k : Type w) [CommRing k] (C : Type*) [Category* C]
    [Preadditive C] [Linear k C] [HomGrading C] : Prop where
  isDeg_smul : ∀ {M N : C} {f : M ⟶ N} {d : ℤ} (c : k), IsDeg f d → IsDeg (c • f) d

section GradedInstances

variable {C : Type*} [Category* C] [Preadditive C] [HomGrading C]

instance [HomGrading.IsNegClosed C] : MorphismPropertyAdditive (HomGrading.deg0 C) where
  zero_mem := HomGrading.isDeg_zero 0
  add_mem hf hg := HomGrading.isDeg_add hf hg
  neg_mem hf := HomGrading.IsNegClosed.isDeg_neg hf

instance (k : Type w) [CommRing k] [Linear k C] [HomGrading.IsSMulClosed k C] :
    MorphismPropertyLinear k (HomGrading.deg0 C) where
  smul_mem c _ hf := HomGrading.IsSMulClosed.isDeg_smul c hf

end GradedInstances

section EndGr

variable [HomGrading V] (D : KMData k I Λ V)

instance [HomGrading.IsNegClosed V] : MorphismPropertyAdditive (gradedMor D) where
  zero_mem _ := HomGrading.isDeg_zero 0
  add_mem hf hg M := HomGrading.isDeg_add (hf M) (hg M)
  neg_mem hf M := HomGrading.IsNegClosed.isDeg_neg (hf M)

instance [HomGrading.IsSMulClosed k V] : MorphismPropertyLinear k (gradedMor D) where
  smul_mem c _ hf M := HomGrading.IsSMulClosed.isDeg_smul c (hf M)

/-- `End^gr_𝒜(𝒱)` is preadditive. -/
example [HomGrading.IsNegClosed V] : Preadditive (EndGr D) := inferInstance

/-- `End^gr_𝒜(𝒱)` is `k`-linear. -/
example [HomGrading.IsNegClosed V] [HomGrading.IsSMulClosed k V] : Linear k (EndGr D) :=
  inferInstance

/-- The tensor product of `End^gr_𝒜(𝒱)` is `k`-bilinear. -/
example [HomGrading.IsNegClosed V] [HomGrading.IsSMulClosed k V] :
    MonoidalPreadditive (EndGr D) ∧ MonoidalLinear k (EndGr D) :=
  ⟨inferInstance, inferInstance⟩

/-- The forgetful functor `End^gr_𝒜(𝒱) ⥤ End_𝒜(𝒱)` is additive. -/
instance [HomGrading.IsNegClosed V] : (EndGr.forget D).Additive where
  map_add := rfl

/-- The forgetful functor `End^gr_𝒜(𝒱) ⥤ End_𝒜(𝒱)` is `k`-linear. -/
instance [HomGrading.IsNegClosed V] [HomGrading.IsSMulClosed k V] :
    (EndGr.forget D).Linear k where
  map_smul _ _ := rfl

end EndGr

section Φgr

variable [HomGrading V] {D : KMData k I Λ V} {ℬ : Type*} [Category ℬ] [Preadditive ℬ]
  [HomGrading ℬ] [HomGrading.IsNegClosed ℬ] [HomGrading.IsNegClosed V]
  (Φ : ℬ ⥤ StrEquivEnd D) (hΦ : GradedFunctorHyp Φ)

/-- `Φ^gr` is additive if `Φ` is. -/
instance Φgr_additive [Φ.Additive] : (CatSW.Φgr Φ hΦ).Additive where
  map_add {_ _ f g} := by
    ext1; ext1
    exact Φ.map_add (f := f.hom) (g := g.hom)

/-- `Φ^gr` is `k`-linear if `Φ` is. -/
instance Φgr_linear [Linear k ℬ] [HomGrading.IsSMulClosed k ℬ] [HomGrading.IsSMulClosed k V]
    [Φ.Additive] [Φ.Linear k] : (CatSW.Φgr Φ hΦ).Linear k where
  map_smul {_ _} f c := by
    ext1; ext1
    exact Φ.map_smul (f := f.hom) c

end Φgr

end CatSW

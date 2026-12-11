/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.BottSamelson
public import CategoricalSchurWeyl.Graded.Pi
public import CategoricalSchurWeyl.TwoKM.LiftBicat5

/-!
# Theorem 5.2 (`thm:KL-2rep`), the target: the bicategory `𝒮Bim_0`

Paper, lines ~749–765: Williamson's 2-category `𝒮Bim` of singular Soergel bimodules has objects
the subsets `I ⊆ S`, 1-morphisms `K → J` the objects of `^J𝓑^K` (graded `(R^J, R^K)`-bimodules),
2-morphisms all bimodule maps (of all degrees), horizontal composition `⊗`; "we implicitly work
with a strictification of this bicategory".  Lines ~2049–2056: `𝒮Bim_0` adjoins a zero object.

## What is formalized here

All of this lives inside the bicategory `GrAlg k` of graded algebras and graded bimodules
(`Graded/Bicategory.lean`), whose 1-morphisms `A ⟶ B` are `(A, B)`-bimodules and whose
composition `M ≫ N` is `M ⊗_B N`.

* `SBim0.Zalg k` : the zero graded algebra (the product of the empty family).  It models the
  adjoined object `0`: every bimodule over it, on either side, is a zero object of its
  hom-category (`SBim0.isZero_of_left`, `SBim0.isZero_of_right`), so between `0` and any object
  (in both directions) there is, **up to unique isomorphism**, exactly one 1-morphism, namely the
  zero bimodule (`SBim0.Is1Mor.isZero_of_none_left/right`, `subsingleton_hom_of_none_left/right`:
  all 2-morphisms between such 1-morphisms are equal).  In the paper the zero object has exactly
  one 1-morphism to and from every object; "unique up to unique isomorphism" is the
  bicategorical (equivalent, since the paper strictifies anyway) formulation.
* `SBim0.obj k m : Option (Set (Fin (m - 1))) → GrAlg k`: `some J ↦ R^J`, `none ↦ 0`.
* `SBim0.Is1Mor k m X Y` : the 1-morphisms of `𝒮Bim_0` among the bimodules
  `obj X ⟶ obj Y`: singular Soergel bimodules (`IsSingSoergel`) if `X = J`, `Y = K`, zero
  bimodules if `X` or `Y` is `0`.  Closed under identities and composition (`Is1Mor.id`,
  `Is1Mor.comp`).
* `SBimZero k m` : the **locally full sub-bicategory** of `GrAlg k` with these objects and
  1-morphisms, and all bimodule maps (of all degrees) as 2-morphisms (`SBimZero.bicategory`),
  with `k`-linear hom-categories and `k`-bilinear horizontal composition
  (`SBimZero.linearBicategory`), together with its inclusion `SBimZero.incl : SBimZero k m ⥤ᵖ
  GrAlg k`.

## Direction of 1-morphisms

In the paper a 1-morphism `K → J` of `𝒮Bim` is an `(R^J, R^K)`-bimodule, while in `GrAlg k` an
`(R^J, R^K)`-bimodule is a 1-morphism `R^J ⟶ R^K`.  Hence the paper's `𝒮Bim_0` is the
**1-cell opposite** `(SBimZero k m)ᵒᵖ` (Mathlib's `Bicategory.Opposite`: 1-morphisms reversed,
2-morphisms unchanged, composition `f ≫ g` in the opposite = `g ≫ f` = `g ⊗ f`), and the
2-functor of Theorem 5.2 is a pseudofunctor `𝒜_{n+1} ⥤ᵖ (SBimZero k m)ᵒᵖ`.  The bicategory structure
here is the non-strict one (associators and unitors of the tensor product); the paper's
strictification is biequivalent to it (coherence), and a pseudofunctor into the non-strict
bicategory is the standard equivalent formulation of a 2-functor into the strictification.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits Bicategory

universe u

namespace SBim0

variable (k : Type u) [CommRing k] (m : ℕ)

/-! ### The zero object -/

/-- The zero graded algebra: the product of the empty family of graded algebras.  It is the
model of the object `0` adjoined to `𝒮Bim` in `𝒮Bim_0`. -/
noncomputable def Zalg : GrAlg k := GrAlg.pi (fun i : Empty => i.elim)

instance : Subsingleton (Zalg k) :=
  inferInstanceAs (Subsingleton (∀ i : Empty, (i.elim : GrAlg k)))

variable {k}

lemma subsingleton_carrier_of_lact {A B : GrAlg k} [Subsingleton A] (M : GrBimod A B) :
    Subsingleton M.carrier := by
  constructor
  intro x y
  have h : (1 : Module.End k M.carrier) = 0 := by
    rw [← map_one M.lact, ← map_zero M.lact, Subsingleton.elim (1 : A) 0]
  have hx : x = 0 := by simpa using LinearMap.congr_fun h x
  have hy : y = 0 := by simpa using LinearMap.congr_fun h y
  rw [hx, hy]

lemma subsingleton_carrier_of_ract {A B : GrAlg k} [Subsingleton B] (M : GrBimod A B) :
    Subsingleton M.carrier := by
  constructor
  intro x y
  have h : (1 : Module.End k M.carrier) = 0 := by
    rw [← map_one M.ract, ← map_zero M.ract, Subsingleton.elim (1 : B) 0]
  have hx : x = 0 := by simpa using LinearMap.congr_fun h x
  have hy : y = 0 := by simpa using LinearMap.congr_fun h y
  rw [hx, hy]

lemma isZero_of_subsingleton {A B : GrAlg k} (M : A ⟶ B) (h : Subsingleton M.carrier) :
    IsZero M :=
  (IsZero.iff_id_eq_zero _).2 (GrBimod.hom_ext_apply fun _ => Subsingleton.elim _ _)

/-- Every bimodule over the zero algebra (on the left) is a zero object. -/
lemma isZero_of_left {B : GrAlg k} (M : Zalg k ⟶ B) : IsZero M :=
  isZero_of_subsingleton M (subsingleton_carrier_of_lact M)

/-- Every bimodule over the zero algebra (on the right) is a zero object. -/
lemma isZero_of_right {A : GrAlg k} (M : A ⟶ Zalg k) : IsZero M :=
  isZero_of_subsingleton M (subsingleton_carrier_of_ract M)

/-- Tensoring with a zero bimodule gives a zero bimodule. -/
lemma isZero_comp_left {A B C : GrAlg k} {M : A ⟶ B} (hM : IsZero M) (N : B ⟶ C) :
    IsZero (M ≫ N) := by
  rw [IsZero.iff_id_eq_zero, ← Bicategory.id_whiskerRight, hM.eq_of_src (𝟙 M) 0]
  have := PreadditiveBicategory.add_whiskerRight (0 : M ⟶ M) 0 N
  simpa using this

/-- Tensoring with a zero bimodule gives a zero bimodule. -/
lemma isZero_comp_right {A B C : GrAlg k} (M : A ⟶ B) {N : B ⟶ C} (hN : IsZero N) :
    IsZero (M ≫ N) := by
  rw [IsZero.iff_id_eq_zero, ← Bicategory.whiskerLeft_id, hN.eq_of_src (𝟙 N) 0]
  have := PreadditiveBicategory.whiskerLeft_add M (0 : N ⟶ N) 0
  simpa using this

variable (k)

/-! ### Objects and 1-morphisms -/

/-- The objects of `𝒮Bim_0`: `some J ↦ R^J` (`J ⊆ S`), `none ↦ 0`. -/
noncomputable def obj : Option (Set (Fin (m - 1))) → GrAlg k
  | some J => Rinv k m J
  | none => Zalg k

@[simp] lemma obj_some (J : Set (Fin (m - 1))) : obj k m (some J) = Rinv k m J := rfl
@[simp] lemma obj_none : obj k m none = Zalg k := rfl

/-- The 1-morphisms of `𝒮Bim_0` (as `(obj X, obj Y)`-bimodules): singular Soergel bimodules
`^J𝓑^K` between `R^J` and `R^K`; zero bimodules to and from the zero object. -/
def Is1Mor : (X Y : Option (Set (Fin (m - 1)))) → ObjectProperty (obj k m X ⟶ obj k m Y)
  | some J, some K => IsSingSoergel k m J K
  | none, _ => fun M => IsZero M
  | some _, none => fun M => IsZero M

variable {k m}

namespace Is1Mor

lemma isZero_of_none_left {Y : Option (Set (Fin (m - 1)))} (M : obj k m none ⟶ obj k m Y) :
    IsZero M := isZero_of_left M

lemma isZero_of_none_right {X : Option (Set (Fin (m - 1)))} (M : obj k m X ⟶ obj k m none) :
    IsZero M := isZero_of_right M

/-- To and from the zero object, every bimodule is a 1-morphism of `𝒮Bim_0` (and a zero object
of its hom-category). -/
lemma of_none_left {Y : Option (Set (Fin (m - 1)))} (M : obj k m none ⟶ obj k m Y) :
    Is1Mor k m none Y M := by
  cases Y <;> exact isZero_of_none_left M

lemma of_none_right {X : Option (Set (Fin (m - 1)))} (M : obj k m X ⟶ obj k m none) :
    Is1Mor k m X none M := by
  cases X
  · exact isZero_of_none_left M
  · exact isZero_of_none_right M

lemma id (X : Option (Set (Fin (m - 1)))) : Is1Mor k m X X (𝟙 _) := by
  cases X with
  | none => exact of_none_left _
  | some J => exact IsSingSoergel.id J

lemma comp {X Y Z : Option (Set (Fin (m - 1)))} {M : obj k m X ⟶ obj k m Y}
    {N : obj k m Y ⟶ obj k m Z} (hM : Is1Mor k m X Y M) (hN : Is1Mor k m Y Z N) :
    Is1Mor k m X Z (M ≫ N) := by
  cases X with
  | none => exact of_none_left _
  | some J =>
    cases Z with
    | none => exact of_none_right _
    | some L =>
      cases Y with
      | none =>
          exact IsSingSoergel.of_isZero (isZero_comp_left (isZero_of_none_right M) N)
      | some K => exact IsSingSoergel.comp hM hN

end Is1Mor

/-- All 2-morphisms between 1-morphisms out of the zero object are equal (the 1-morphism out of
`0` is unique up to unique isomorphism). -/
lemma subsingleton_hom_of_none_left {Y : Option (Set (Fin (m - 1)))}
    (M N : obj k m none ⟶ obj k m Y) : Subsingleton (M ⟶ N) :=
  ⟨fun f g => (Is1Mor.isZero_of_none_left M).eq_of_src f g⟩

/-- All 2-morphisms between 1-morphisms into the zero object are equal. -/
lemma subsingleton_hom_of_none_right {X : Option (Set (Fin (m - 1)))}
    (M N : obj k m X ⟶ obj k m none) : Subsingleton (M ⟶ N) :=
  ⟨fun f g => (Is1Mor.isZero_of_none_right M).eq_of_src f g⟩

end SBim0

/-! ### The locally full sub-bicategory `𝒮Bim_0` of `GrAlg k` -/

variable (k : Type u) [CommRing k] (m : ℕ)

/-- **The bicategory `𝒮Bim_0`** (with the direction of 1-morphisms of `GrAlg k`; the paper's
`𝒮Bim_0` is its 1-cell opposite, see the module docstring): objects `J ⊆ S` and `0`;
1-morphisms the singular Soergel bimodules (zero bimodules at `0`); 2-morphisms all bimodule
maps, of all degrees. -/
@[nolint unusedArguments]
def SBimZero (k : Type u) [CommRing k] (m : ℕ) : Type := Option (Set (Fin (m - 1)))

namespace SBimZero

open SBim0

/-- The 1-morphisms of `𝒮Bim_0`. -/
abbrev Hom1 (X Y : SBimZero k m) : Type (u + 1) := (Is1Mor k m X Y).FullSubcategory

noncomputable instance bicategory : Bicategory.{u, u + 1} (SBimZero k m) where
  Hom X Y := Hom1 k m X Y
  id X := ⟨𝟙 _, Is1Mor.id X⟩
  comp f g := ⟨f.obj ≫ g.obj, Is1Mor.comp f.property g.property⟩
  homCategory X Y := inferInstanceAs (Category (Hom1 k m X Y))
  whiskerLeft f _ _ η := ObjectProperty.homMk (f.obj ◁ η.hom)
  whiskerRight η h := ObjectProperty.homMk (η.hom ▷ h.obj)
  associator f g h := ObjectProperty.isoMk _ (α_ f.obj g.obj h.obj)
  leftUnitor f := ObjectProperty.isoMk _ (λ_ f.obj)
  rightUnitor f := ObjectProperty.isoMk _ (ρ_ f.obj)
  whiskerLeft_id f g := ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_id f.obj g.obj)
  whiskerLeft_comp f _ _ _ η θ :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_comp f.obj η.hom θ.hom)
  id_whiskerLeft η := ObjectProperty.hom_ext _ (Bicategory.id_whiskerLeft η.hom)
  comp_whiskerLeft f g _ _ η := ObjectProperty.hom_ext _ (Bicategory.comp_whiskerLeft f.obj g.obj η.hom)
  id_whiskerRight f g := ObjectProperty.hom_ext _ (Bicategory.id_whiskerRight f.obj g.obj)
  comp_whiskerRight η θ i :=
    ObjectProperty.hom_ext _ (Bicategory.comp_whiskerRight η.hom θ.hom i.obj)
  whiskerRight_id η := ObjectProperty.hom_ext _ (Bicategory.whiskerRight_id η.hom)
  whiskerRight_comp η g h :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerRight_comp η.hom g.obj h.obj)
  whisker_assoc f _ _ η h := ObjectProperty.hom_ext _ (Bicategory.whisker_assoc f.obj η.hom h.obj)
  whisker_exchange η θ := ObjectProperty.hom_ext _ (Bicategory.whisker_exchange η.hom θ.hom)
  pentagon f g h i := ObjectProperty.hom_ext _ (Bicategory.pentagon f.obj g.obj h.obj i.obj)
  triangle f g := ObjectProperty.hom_ext _ (Bicategory.triangle f.obj g.obj)

noncomputable instance preadditive (X Y : SBimZero k m) : Preadditive (X ⟶ Y) :=
  inferInstanceAs (Preadditive (Hom1 k m X Y))

noncomputable instance linear (X Y : SBimZero k m) : Linear k (X ⟶ Y) :=
  inferInstanceAs (Linear k (Hom1 k m X Y))

/-- Horizontal composition in `𝒮Bim_0` is `k`-bilinear. -/
instance linearBicategory : LinearBicategory k (SBimZero k m) where
  whiskerLeft_add f _ _ η θ :=
    ObjectProperty.hom_ext _ (PreadditiveBicategory.whiskerLeft_add f.obj η.hom θ.hom)
  add_whiskerRight η θ h :=
    ObjectProperty.hom_ext _ (PreadditiveBicategory.add_whiskerRight η.hom θ.hom h.obj)
  whiskerLeft_smul f _ _ r η :=
    ObjectProperty.hom_ext _ (LinearBicategory.whiskerLeft_smul f.obj r η.hom)
  smul_whiskerRight r η h :=
    ObjectProperty.hom_ext _ (LinearBicategory.smul_whiskerRight r η.hom h.obj)

/-- The inclusion `𝒮Bim_0 ⥤ GrAlg k` (a strict pseudofunctor, locally fully faithful). -/
noncomputable def incl : SBimZero k m ⥤ᵖ GrAlg k where
  obj X := obj k m X
  map f := f.obj
  map₂ η := η.hom
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId X := Iso.refl _
  mapComp f g := Iso.refl _
  map₂_whisker_left f g h η := by
    change f.obj ◁ η.hom = 𝟙 _ ≫ f.obj ◁ η.hom ≫ 𝟙 _
    simp
  map₂_whisker_right η h := by
    change η.hom ▷ h.obj = 𝟙 _ ≫ η.hom ▷ h.obj ≫ 𝟙 _
    simp
  map₂_associator f g h := by
    change (α_ f.obj g.obj h.obj).hom = 𝟙 _ ≫ 𝟙 _ ▷ h.obj ≫ (α_ f.obj g.obj h.obj).hom ≫
      f.obj ◁ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor f := by
    change (λ_ f.obj).hom = 𝟙 _ ≫ 𝟙 _ ▷ f.obj ≫ (λ_ f.obj).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ f.obj).hom = 𝟙 _ ≫ f.obj ◁ 𝟙 _ ≫ (ρ_ f.obj).hom
    simp

end SBimZero

end CatSW

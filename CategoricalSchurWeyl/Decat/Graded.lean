/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.K0Ring
public import CategoricalSchurWeyl.DoubleCentralizer.Graded
public import CategoricalSchurWeyl.TwoRep.Linear
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Split Grothendieck groups of graded categories (paper, Section 7.1–7.2)

Throughout Section 7 of the paper, "brackets denote the split Grothendieck group" of the category
with the same objects and **only the degree-zero morphisms** (`C^gr`, Lean: `Deg0 C`), and
`𝒜 = ℤ[v, v⁻¹]` acts by `v[M] = [M{1}]`, where `(M{r})_j = M_{j+r}`.  This file provides the
abstract layer:

## Preadditive structure on `C^gr`

* The preadditive structures come from `TwoRep/Linear.lean`: for a morphism property `P` closed
  under `0`, `+`, `-` (`MorphismPropertyAdditive P`), `WideSubcategory P` is preadditive
  (`WideSub.instPreadditive`) and monoidal preadditive if `C` is; if degrees are stable under
  negation (`HomGrading.IsNegClosed C`, not a consequence of the axioms of `HomGrading`, true in
  all our examples), `Deg0 C` is preadditive.  Here we only add `WideSubcategory.sum_hom`.
* `HomGrading.HasDeg0Biproducts C`: every finite family has a biproduct in `C` whose structure
  maps have degree `0`; then `Deg0 C` has finite biproducts.
* `K0.mkGr X := [X] ∈ K0 (Deg0 C)`, `K0.mkGr_eq_of_iso` (degree-`0` isomorphisms),
  `K0.mkGr_eq_of_iso_iso` (two objects isomorphic to a third one in the same degree `t`),
  `K0.mkGr_pt_of_total`.
* `Deg0.functor F hF : Deg0 C ⥤ Deg0 C'` for `F` preserving degree `0`, `K0.mapGr F hF`.

## Grading shifts and the `𝒜`-module structure

* `HomGrading.HasShift C`: objects `M{t}` with isomorphisms `shiftIso M t : M{t} ≅ M` of degree
  `t` (as `GrBimod.shiftIso`, whose underlying map is the identity, homogeneous of degree `t`
  because `(M{t})_j = M_{j+t}`).
* `K0.shiftHom t : [M] ↦ [M{t}]`, `K0.shiftHom_add`, `K0.shiftHom_zero`; the class `[M{t}]` does
  not depend on the choice of `M{t}`: it is the class of any object isomorphic to `M` in degree `t`
  (`K0.shiftHom_mkGr_of_iso`).
* `instance : Module (LaurentPolynomial ℤ) (K0 (Deg0 C))` with `T t • [M] = [M{t}]`
  (`K0.T_smul_mkGr`); in particular `v • [M] = [M{1}]` for `v = T 1` (paper: `v[M] = [M{1}]`).
* `K0.laurentLinear f hf`: an additive map commuting with all shifts is `𝒜`-linear;
  `K0.mapGrₗ F`: functors preserving all degrees induce `𝒜`-linear maps.
* For monoidal `C` compatible with the grading (`HomGrading.MonoidalCompat`), `K0 (Deg0 C)` is an
  `𝒜`-algebra (`K0.instAlgebraLaurent`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits MonoidalCategory HomGrading

universe v u v' u'

/-! ## Preadditive wide subcategories

The preadditive (and monoidal preadditive) structure on a wide subcategory `WideSubcategory P`
closed under `0`, `+`, `-` (`MorphismPropertyAdditive P`) is provided by `TwoRep/Linear.lean`
(`WideSub.instPreadditive`, with simp lemmas `WideSub.add_hom`, `WideSub.zero_hom`, ...). -/

section WidePreadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {P : MorphismProperty C} [P.IsMultiplicative] [MorphismPropertyAdditive P]

/-- `(∑ f).hom = ∑ f.hom`. -/
@[simp] lemma WideSubcategory.sum_hom {X Y : WideSubcategory P} {ι : Type*} (s : Finset ι)
    (f : ι → (X ⟶ Y)) : (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  (wideSubcategoryInclusion P).map_sum f s

end WidePreadditive

/-! ## The category `C^gr` of degree-zero morphisms -/

section Deg0

variable {C : Type u} [Category.{v} C] [Preadditive C] [HomGrading C]

/-- The morphism of `C^gr` given by a degree-`0` morphism. -/
abbrev Deg0.homMk {X Y : C} (f : X ⟶ Y) (hf : IsDeg f 0) :
    (⟨X⟩ : Deg0 C) ⟶ ⟨Y⟩ := ⟨f, hf⟩

/-- The isomorphism of `C^gr` given by an isomorphism whose hom has degree `0`. -/
def Deg0.isoMk {X Y : C} (e : X ≅ Y) (he : IsDeg e.hom 0) : (⟨X⟩ : Deg0 C) ≅ ⟨Y⟩ :=
  WideSubcategory.isoMk e he (isDeg_inv₀ e he)

/-- The underlying isomorphism in `C` of an isomorphism of `C^gr`. -/
abbrev Deg0.isoObj {X Y : Deg0 C} (e : X ≅ Y) : X.obj ≅ Y.obj :=
  (wideSubcategoryInclusion (deg0 C)).mapIso e

lemma Deg0.isoObj_hom_isDeg {X Y : Deg0 C} (e : X ≅ Y) : IsDeg (Deg0.isoObj e).hom 0 :=
  e.hom.property

/-- Composition of isomorphisms of degrees `s` and `t` (and inverses of degree `-t`). -/
lemma isDeg_trans_symm {X Y Z : C} (e₁ : X ≅ Z) (e₂ : Y ≅ Z) {t : ℤ} (h₁ : IsDeg e₁.hom t)
    (h₂ : IsDeg e₂.hom t) : IsDeg (e₁ ≪≫ e₂.symm).hom 0 :=
  isDeg_comp' h₁ (isDeg_inv e₂ h₂) (by ring)

/-- An additive functor `Deg0 C ⥤ Deg0 C'` induced by a functor preserving degree `0`. -/
@[simps]
def Deg0.functor {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HomGrading C']
    (F : C ⥤ C') (hF : ∀ {X Y : C} (f : X ⟶ Y), IsDeg f 0 → IsDeg (F.map f) 0) :
    Deg0 C ⥤ Deg0 C' where
  obj X := ⟨F.obj X.obj⟩
  map f := ⟨F.map f.hom, hF f.hom f.property⟩
  map_id X := WideSubcategory.hom_ext _ (F.map_id X.obj)
  map_comp f g := WideSubcategory.hom_ext _ (F.map_comp f.hom g.hom)

instance {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HomGrading C'] [IsNegClosed C]
    [IsNegClosed C'] (F : C ⥤ C') [F.Additive]
    (hF : ∀ {X Y : C} (f : X ⟶ Y), IsDeg f 0 → IsDeg (F.map f) 0) :
    (Deg0.functor F hF).Additive where
  map_add := WideSubcategory.hom_ext _ (F.map_add)

/-- Every finite family of objects has a biproduct in `C` whose structure maps have degree `0`.
(Paper: `C^gr` is additive, "finite direct sums of graded bimodules".) -/
class HomGrading.HasDeg0Biproducts (C : Type u) [Category.{v} C] [Preadditive C] [HomGrading C] :
    Prop where
  exists_bicone : ∀ {J : Type} [Fintype J] (F : J → C), ∃ c : Bicone F,
    (∀ j, IsDeg (c.π j) 0) ∧ (∀ j, IsDeg (c.ι j) 0) ∧ ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt

/-- A bicone in `C` with degree-`0` structure maps, as a bicone in `C^gr`. -/
def Deg0.bicone [IsNegClosed C] {J : Type} {F : J → Deg0 C} (c : Bicone fun j => (F j).obj)
    (hπ : ∀ j, IsDeg (c.π j) 0) (hι : ∀ j, IsDeg (c.ι j) 0) : Bicone F where
  pt := ⟨c.pt⟩
  π j := ⟨c.π j, hπ j⟩
  ι j := ⟨c.ι j, hι j⟩
  ι_π j j' := by
    apply WideSubcategory.hom_ext _
    have := c.ι_π j j'
    split_ifs at this ⊢ with h
    · subst h
      simp
    · exact this

instance [IsNegClosed C] [HasDeg0Biproducts C] : HasFiniteBiproducts (Deg0 C) where
  out n := ⟨fun F => by
    obtain ⟨c, hπ, hι, htot⟩ := HasDeg0Biproducts.exists_bicone (fun j => (F j).obj)
    refine hasBiproduct_of_total (Deg0.bicone c hπ hι) (WideSubcategory.hom_ext _ ?_)
    rw [WideSubcategory.sum_hom]
    exact htot⟩

/-! ### Classes in `K0 (C^gr)` -/

namespace K0

/-- The class `[X] ∈ K0(C^gr)` of an object of `C` (paper, §7.1: brackets denote the split
Grothendieck group of the category with degree-zero morphisms). -/
abbrev mkGr [IsNegClosed C] (X : C) : K0 (Deg0 C) := K0.mk (⟨X⟩ : Deg0 C)

variable [IsNegClosed C]

/-- Objects isomorphic in degree `0` have the same class. -/
lemma mkGr_eq_of_iso {X Y : C} (e : X ≅ Y) (he : IsDeg e.hom 0) : mkGr X = mkGr Y :=
  mk_eq_of_iso (Deg0.isoMk e he)

/-- Two objects isomorphic to a third one by isomorphisms of the same degree `t` have the same
class. -/
lemma mkGr_eq_of_iso_iso {X Y Z : C} (e₁ : X ≅ Z) (e₂ : Y ≅ Z) {t : ℤ} (h₁ : IsDeg e₁.hom t)
    (h₂ : IsDeg e₂.hom t) : mkGr X = mkGr Y :=
  mkGr_eq_of_iso _ (isDeg_trans_symm e₁ e₂ h₁ h₂)

/-- A binary bicone in `C` with degree-`0` structure maps satisfying the total identity gives
`[P] = [X] + [Y]` in `K0(C^gr)`. -/
lemma mkGr_pt_of_total {X Y : C} (c : BinaryBicone X Y) (hfst : IsDeg c.fst 0)
    (hsnd : IsDeg c.snd 0) (hinl : IsDeg c.inl 0) (hinr : IsDeg c.inr 0)
    (total : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt) : mkGr c.pt = mkGr X + mkGr Y := by
  let c' : BinaryBicone (⟨X⟩ : Deg0 C) ⟨Y⟩ :=
    { pt := ⟨c.pt⟩
      fst := ⟨c.fst, hfst⟩
      snd := ⟨c.snd, hsnd⟩
      inl := ⟨c.inl, hinl⟩
      inr := ⟨c.inr, hinr⟩
      inl_fst := WideSubcategory.hom_ext _ c.inl_fst
      inl_snd := WideSubcategory.hom_ext _ c.inl_snd
      inr_fst := WideSubcategory.hom_ext _ c.inr_fst
      inr_snd := WideSubcategory.hom_ext _ c.inr_snd }
  exact mk_pt_of_total c' (WideSubcategory.hom_ext _ total)

lemma mkGr_of_isZero {X : C} (hX : IsZero X) : mkGr X = 0 := by
  refine mk_of_isZero ?_
  refine ⟨fun Y => ⟨⟨⟨0, isDeg_zero 0⟩⟩, fun f => WideSubcategory.hom_ext _ (hX.eq_of_src _ _)⟩,
    fun Y => ⟨⟨⟨0, isDeg_zero 0⟩⟩, fun f => WideSubcategory.hom_ext _ (hX.eq_of_tgt _ _)⟩⟩

/-- `[⨁_j X_j] = ∑_j [X_j]` for a biproduct in `C` with degree-`0` structure maps. -/
lemma mkGr_pt_of_bicone [HasDeg0Biproducts C] {J : Type} [Fintype J] {F : J → C} (c : Bicone F)
    (hπ : ∀ j, IsDeg (c.π j) 0) (hι : ∀ j, IsDeg (c.ι j) 0)
    (htot : ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt) : mkGr c.pt = ∑ j, mkGr (F j) := by
  let c' := Deg0.bicone (F := fun j => (⟨F j⟩ : Deg0 C)) c hπ hι
  exact mk_pt_of_bicone_isBilimit c'
    (isBilimitOfTotal c' (WideSubcategory.hom_ext _ (by rw [WideSubcategory.sum_hom]; exact htot)))

/-- Every element of `K0(C^gr)` is a combination of classes `[X]` (induction principle). -/
@[elab_as_elim]
lemma induction_on_gr {p : K0 (Deg0 C) → Prop} (x : K0 (Deg0 C)) (zero : p 0)
    (mk : ∀ X : C, p (mkGr X)) (neg : ∀ x, p x → p (-x))
    (add : ∀ x y, p x → p y → p (x + y)) : p x :=
  induction_on x zero (fun X => mk X.obj) neg add

/-- Additive maps out of `K0(C^gr)` agreeing on classes are equal. -/
lemma hom_ext_gr {A : Type*} [AddCommGroup A] {f g : K0 (Deg0 C) →+ A}
    (h : ∀ X : C, f (mkGr X) = g (mkGr X)) : f = g :=
  hom_ext fun X => h X.obj

/-- The map `K0(C^gr) → K0(C'^gr)` induced by an additive functor preserving degree `0`. -/
noncomputable def mapGr {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HomGrading C']
    [IsNegClosed C'] (F : C ⥤ C') [F.Additive]
    (hF : ∀ {X Y : C} (f : X ⟶ Y), IsDeg f 0 → IsDeg (F.map f) 0) :
    K0 (Deg0 C) →+ K0 (Deg0 C') :=
  map (Deg0.functor F hF)

@[simp] lemma mapGr_mkGr {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HomGrading C']
    [IsNegClosed C'] (F : C ⥤ C') [F.Additive]
    (hF : ∀ {X Y : C} (f : X ⟶ Y), IsDeg f 0 → IsDeg (F.map f) 0) (X : C) :
    mapGr F hF (mkGr X) = mkGr (F.obj X) :=
  map_mk _ _

/-- Commutation of induced maps from a degree-`0` isomorphism `G (F X) ≅ F' (G' X)`. -/
lemma mapGr_comp_eq {C₁ C₂ C₃ : Type*} [Category C₁] [Preadditive C₁] [HomGrading C₁]
    [IsNegClosed C₁] [Category C₂] [Preadditive C₂] [HomGrading C₂] [IsNegClosed C₂]
    [Category C₃] [Preadditive C₃] [HomGrading C₃] [IsNegClosed C₃]
    {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃} {F' : C₁ ⥤ C₂} {G' : C₂ ⥤ C₃}
    [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
    (hF : ∀ {X Y : C₁} (f : X ⟶ Y), IsDeg f 0 → IsDeg (F.map f) 0)
    (hG : ∀ {X Y : C₂} (f : X ⟶ Y), IsDeg f 0 → IsDeg (G.map f) 0)
    (hF' : ∀ {X Y : C₁} (f : X ⟶ Y), IsDeg f 0 → IsDeg (F'.map f) 0)
    (hG' : ∀ {X Y : C₂} (f : X ⟶ Y), IsDeg f 0 → IsDeg (G'.map f) 0)
    (e : ∀ X : C₁, G.obj (F.obj X) ≅ G'.obj (F'.obj X)) (he : ∀ X, IsDeg (e X).hom 0) :
    (mapGr G hG).comp (mapGr F hF) = (mapGr G' hG').comp (mapGr F' hF') :=
  hom_ext_gr fun X => by simpa using mkGr_eq_of_iso (e X) (he X)

end K0

end Deg0

/-! ## Grading shifts and the `𝒜 = ℤ[v, v⁻¹]`-module structure -/

/-- Grading shifts: for every object `M` and `t : ℤ` an object `M{t}` with an isomorphism
`M{t} ≅ M` of degree `t`.  For graded bimodules, `M{t}` is `GrBimod.shift M t`,
`(M{t})_j = M_{j+t}` (the paper's convention), and the isomorphism is `GrBimod.shiftIso`, whose
underlying map is the identity (homogeneous of degree `t`). -/
class HomGrading.HasShift (C : Type u) [Category.{v} C] [Preadditive C] [HomGrading C] where
  /-- the shifted object `M{t}` -/
  shift : C → ℤ → C
  /-- the identification `M{t} ≅ M`, of degree `t` -/
  shiftIso : ∀ (M : C) (t : ℤ), shift M t ≅ M
  isDeg_shiftIso : ∀ (M : C) (t : ℤ), IsDeg (shiftIso M t).hom t

export HomGrading.HasShift (shift shiftIso isDeg_shiftIso)

section Shift

variable {C : Type u} [Category.{v} C] [Preadditive C] [HomGrading C] [IsNegClosed C] [HasShift C]

omit [HomGrading C] [IsNegClosed C] [HasShift C] in
/-- Conjugating a binary bicone by isomorphisms. -/
@[simps]
def conjBicone {X Y X' Y' P' : C} (c : BinaryBicone X Y) (eP : P' ≅ c.pt) (eX : X' ≅ X)
    (eY : Y' ≅ Y) : BinaryBicone X' Y' where
  pt := P'
  fst := eP.hom ≫ c.fst ≫ eX.inv
  snd := eP.hom ≫ c.snd ≫ eY.inv
  inl := eX.hom ≫ c.inl ≫ eP.inv
  inr := eY.hom ≫ c.inr ≫ eP.inv

omit [HomGrading C] [IsNegClosed C] [HasShift C] in
lemma conjBicone_total {X Y X' Y' P' : C} (c : BinaryBicone X Y) (eP : P' ≅ c.pt)
    (eX : X' ≅ X) (eY : Y' ≅ Y) (total : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt) :
    (conjBicone c eP eX eY).fst ≫ (conjBicone c eP eX eY).inl + (conjBicone c eP eX eY).snd ≫
      (conjBicone c eP eX eY).inr = 𝟙 P' := by
  change (eP.hom ≫ c.fst ≫ eX.inv) ≫ (eX.hom ≫ c.inl ≫ eP.inv) +
    (eP.hom ≫ c.snd ≫ eY.inv) ≫ (eY.hom ≫ c.inr ≫ eP.inv) = 𝟙 P'
  calc _ = eP.hom ≫ (c.fst ≫ c.inl + c.snd ≫ c.inr) ≫ eP.inv := by
          simp [Preadditive.add_comp, Preadditive.comp_add]
    _ = 𝟙 P' := by rw [total]; simp

namespace K0

lemma shift_iso_invariant (t : ℤ) {X Y : Deg0 C} (e : X ≅ Y) :
    mkGr (shift X.obj t) = mkGr (shift Y.obj t) :=
  mkGr_eq_of_iso_iso (shiftIso X.obj t ≪≫ Deg0.isoObj e) (shiftIso Y.obj t)
    (isDeg_comp' (isDeg_shiftIso X.obj t) (Deg0.isoObj_hom_isDeg e) (by ring))
    (isDeg_shiftIso Y.obj t)

lemma shift_additive (t : ℤ) {X Y : Deg0 C} (c : BinaryBicone X Y)
    (total : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt) :
    mkGr (shift c.pt.obj t) = mkGr (shift X.obj t) + mkGr (shift Y.obj t) := by
  let c₀ := (wideSubcategoryInclusion (deg0 C)).mapBinaryBicone c
  have htot : c₀.fst ≫ c₀.inl + c₀.snd ≫ c₀.inr = 𝟙 c₀.pt :=
    congrArg (fun f => f.hom) total
  have h := mkGr_pt_of_total
    (conjBicone c₀ (shiftIso c.pt.obj t) (shiftIso X.obj t) (shiftIso Y.obj t))
    (isDeg_comp' (isDeg_shiftIso _ t) (isDeg_comp' c.fst.property (isDeg_inv _ (isDeg_shiftIso _ t))
      (zero_add (-t))) (add_neg_cancel t))
    (isDeg_comp' (isDeg_shiftIso _ t) (isDeg_comp' c.snd.property (isDeg_inv _ (isDeg_shiftIso _ t))
      (zero_add (-t))) (add_neg_cancel t))
    (isDeg_comp' (isDeg_shiftIso _ t) (isDeg_comp' c.inl.property (isDeg_inv _ (isDeg_shiftIso _ t))
      (zero_add (-t))) (add_neg_cancel t))
    (isDeg_comp' (isDeg_shiftIso _ t) (isDeg_comp' c.inr.property (isDeg_inv _ (isDeg_shiftIso _ t))
      (zero_add (-t))) (add_neg_cancel t))
    (conjBicone_total _ _ _ _ htot)
  exact h

/-- The grading shift on `K0(C^gr)`: `[M] ↦ [M{t}]`. -/
noncomputable def shiftHom (t : ℤ) : K0 (Deg0 C) →+ K0 (Deg0 C) :=
  lift' (fun X => mkGr (shift X.obj t)) (fun e => shift_iso_invariant t e)
    (fun c total => shift_additive t c total)

@[simp] lemma shiftHom_mkGr (t : ℤ) (M : C) : shiftHom t (mkGr M) = mkGr (shift M t) :=
  lift'_mk _ _ _ _

/-- `[M{t}]` is the class of any object isomorphic to `M` in degree `t`. -/
lemma shiftHom_mkGr_of_iso {t : ℤ} {N M : C} (e : N ≅ M) (he : IsDeg e.hom t) :
    shiftHom t (mkGr M) = mkGr N := by
  rw [shiftHom_mkGr]
  exact mkGr_eq_of_iso_iso (shiftIso M t) e (isDeg_shiftIso M t) he

lemma shiftHom_zero : shiftHom (C := C) 0 = AddMonoidHom.id _ :=
  hom_ext_gr fun M => by
    rw [shiftHom_mkGr_of_iso (Iso.refl M) (isDeg_id M)]
    rfl

lemma shiftHom_add (s t : ℤ) :
    shiftHom (C := C) (s + t) = (shiftHom s).comp (shiftHom t) :=
  hom_ext_gr fun M => by
    rw [AddMonoidHom.comp_apply, shiftHom_mkGr t M,
      shiftHom_mkGr_of_iso (shiftIso (shift M t) s ≪≫ shiftIso M t)
        (isDeg_comp' (isDeg_shiftIso _ s) (isDeg_shiftIso M t) rfl)]
    exact (shiftHom_mkGr_of_iso _ (isDeg_shiftIso _ s)).symm

lemma shiftHom_shiftHom (s t : ℤ) (x : K0 (Deg0 C)) :
    shiftHom s (shiftHom t x) = shiftHom (s + t) x := by
  rw [shiftHom_add]; rfl

/-- The action of `ℤ` (in multiplicative notation: of the powers of `v`) by grading shifts. -/
noncomputable def shiftMonoidHom : Multiplicative ℤ →* Module.End ℤ (K0 (Deg0 C)) where
  toFun t := (shiftHom t.toAdd).toIntLinearMap
  map_one' := by
    ext x
    simp [shiftHom_zero]
  map_mul' s t := by
    ext x
    simp [shiftHom_add]

/-- The action of `𝒜 = ℤ[v, v⁻¹]` on `K0(C^gr)`: `v^t` acts by the grading shift `{t}`. -/
noncomputable def laurentAct : LaurentPolynomial ℤ →ₐ[ℤ] Module.End ℤ (K0 (Deg0 C)) :=
  AddMonoidAlgebra.lift ℤ (Module.End ℤ (K0 (Deg0 C))) ℤ shiftMonoidHom

/-- **The `𝒜`-module structure** on `K0(C^gr)`: `v • [M] = [M{1}]` (paper, §7.1). -/
noncomputable instance instModuleLaurent : Module (LaurentPolynomial ℤ) (K0 (Deg0 C)) :=
  Module.compHom _ (laurentAct (C := C)).toRingHom

lemma laurent_smul_def (a : LaurentPolynomial ℤ) (x : K0 (Deg0 C)) : a • x = laurentAct a x :=
  rfl

lemma single_smul (t r : ℤ) (x : K0 (Deg0 C)) :
    (AddMonoidAlgebra.single t r : LaurentPolynomial ℤ) • x = r • shiftHom t x := by
  rw [laurent_smul_def, laurentAct, AddMonoidAlgebra.lift_single]
  rfl

/-- `v^t • x = x{t}`. -/
lemma T_smul (t : ℤ) (x : K0 (Deg0 C)) : (LaurentPolynomial.T t : LaurentPolynomial ℤ) • x =
    shiftHom t x := by
  rw [LaurentPolynomial.T, single_smul, one_smul]

/-- `v^t [M] = [M{t}]`. -/
lemma T_smul_mkGr (t : ℤ) (M : C) :
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) • mkGr M = mkGr (shift M t) := by
  rw [T_smul, shiftHom_mkGr]

/-- `v [M] = [M{1}]` (paper, §7.1). -/
lemma v_smul_mkGr (M : C) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • mkGr M = mkGr (shift M 1) :=
  T_smul_mkGr 1 M

/-- An additive map between split Grothendieck groups of graded categories with shifts which
commutes with all shifts is `𝒜`-linear. -/
noncomputable def laurentLinear {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HomGrading C']
    [IsNegClosed C'] [HasShift C'] (f : K0 (Deg0 C) →+ K0 (Deg0 C'))
    (hf : ∀ t x, f (shiftHom t x) = shiftHom t (f x)) :
    K0 (Deg0 C) →ₗ[LaurentPolynomial ℤ] K0 (Deg0 C') where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [add_smul, map_add, ha, hb]
    | single t r => rw [RingHom.id_apply, single_smul, single_smul, map_zsmul, hf]

@[simp] lemma laurentLinear_apply {C' : Type u'} [Category.{v'} C'] [Preadditive C']
    [HomGrading C'] [IsNegClosed C'] [HasShift C'] (f : K0 (Deg0 C) →+ K0 (Deg0 C'))
    (hf : ∀ t x, f (shiftHom t x) = shiftHom t (f x)) (x : K0 (Deg0 C)) :
    laurentLinear f hf x = f x := rfl

/-- A functor preserving all degrees commutes with shifts on `K0`. -/
lemma mapGr_shiftHom {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HomGrading C']
    [IsNegClosed C'] [HasShift C'] (F : C ⥤ C') [F.Additive]
    (hF : ∀ {X Y : C} (f : X ⟶ Y) (d : ℤ), IsDeg f d → IsDeg (F.map f) d) (t : ℤ)
    (x : K0 (Deg0 C)) :
    mapGr F (fun f => hF f 0) (shiftHom t x) = shiftHom t (mapGr F (fun f => hF f 0) x) := by
  induction x using induction_on_gr with
  | zero => simp
  | neg x h => simp [h]
  | add x y hx hy => simp [hx, hy]
  | mk M =>
    rw [shiftHom_mkGr, mapGr_mkGr, mapGr_mkGr,
      shiftHom_mkGr_of_iso (F.mapIso (shiftIso M t)) (hF _ t (isDeg_shiftIso M t))]

/-- The `𝒜`-linear map induced by an additive functor preserving all degrees (e.g. `E_i`, `F_i`,
or a graded strongly equivariant functor). -/
noncomputable def mapGrₗ {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HomGrading C']
    [IsNegClosed C'] [HasShift C'] (F : C ⥤ C') [F.Additive]
    (hF : ∀ {X Y : C} (f : X ⟶ Y) (d : ℤ), IsDeg f d → IsDeg (F.map f) d) :
    K0 (Deg0 C) →ₗ[LaurentPolynomial ℤ] K0 (Deg0 C') :=
  laurentLinear (mapGr F (fun f => hF f 0)) (mapGr_shiftHom F hF)

@[simp] lemma mapGrₗ_mkGr {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HomGrading C']
    [IsNegClosed C'] [HasShift C'] (F : C ⥤ C') [F.Additive]
    (hF : ∀ {X Y : C} (f : X ⟶ Y) (d : ℤ), IsDeg f d → IsDeg (F.map f) d) (M : C) :
    mapGrₗ F hF (mkGr M) = mkGr (F.obj M) :=
  mapGr_mkGr F (fun f => hF f 0) M

end K0

end Shift

/-! ### Monoidal graded categories: `K0(C^gr)` is an `𝒜`-algebra -/

section MonoidalShift

variable {C : Type u} [Category.{v} C] [Preadditive C] [HomGrading C] [IsNegClosed C] [HasShift C]
  [MonoidalCategory C] [MonoidalCompat C] [MonoidalPreadditive C]

namespace K0

omit [HasShift C] in
/-- `[X] [Y] = [X ⊗ Y]` in `K0(C^gr)`. -/
@[simp] lemma mkGr_mul_mkGr (X Y : C) : mkGr X * mkGr Y = mkGr (X ⊗ Y) := mk_mul_mk _ _

omit [HasShift C] [MonoidalPreadditive C] in
lemma one_eq_mkGr : (1 : K0 (Deg0 C)) = mkGr (𝟙_ C) := rfl

lemma shiftHom_mul (t : ℤ) (x y : K0 (Deg0 C)) : shiftHom t x * y = shiftHom t (x * y) := by
  induction x using induction_on_gr with
  | zero => simp
  | neg x h => simp only [neg_mul, map_neg, h]
  | add x x' h h' => simp only [add_mul, map_add, h, h']
  | mk X =>
    induction y using induction_on_gr with
    | zero => simp
    | neg y h => simp only [mul_neg, map_neg, h]
    | add y y' h h' => simp only [mul_add, map_add, h, h']
    | mk Y =>
      rw [shiftHom_mkGr, mkGr_mul_mkGr, mkGr_mul_mkGr,
        shiftHom_mkGr_of_iso (whiskerRightIso (shiftIso X t) Y)
          (MonoidalCompat.whiskerRight _ Y t (isDeg_shiftIso X t))]

lemma mul_shiftHom (t : ℤ) (x y : K0 (Deg0 C)) : x * shiftHom t y = shiftHom t (x * y) := by
  induction x using induction_on_gr with
  | zero => simp
  | neg x h => simp only [neg_mul, map_neg, h]
  | add x x' h h' => simp only [add_mul, map_add, h, h']
  | mk X =>
    induction y using induction_on_gr with
    | zero => simp
    | neg y h => simp only [mul_neg, map_neg, h]
    | add y y' h h' => simp only [mul_add, map_add, h, h']
    | mk Y =>
      rw [shiftHom_mkGr, mkGr_mul_mkGr, mkGr_mul_mkGr,
        shiftHom_mkGr_of_iso (whiskerLeftIso X (shiftIso Y t))
          (MonoidalCompat.whiskerLeft X _ t (isDeg_shiftIso Y t))]

/-- **`K0(C^gr)` is an `𝒜`-algebra** for a monoidal graded category with shifts (paper: `[𝓑_m]`
is an `𝒜`-algebra; `v^t` acts by `{t}`, and `[B][B'] = [B ⊗ B']`). -/
noncomputable instance instAlgebraLaurent : Algebra (LaurentPolynomial ℤ) (K0 (Deg0 C)) :=
  Algebra.ofModule
    (fun a x y => by
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [add_smul, add_mul, ha, hb]
      | single t r => rw [single_smul, single_smul, smul_mul_assoc, shiftHom_mul])
    (fun a x y => by
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [add_smul, mul_add, ha, hb]
      | single t r => rw [single_smul, single_smul, mul_smul_comm, mul_shiftHom])

lemma algebraMap_T (t : ℤ) :
    algebraMap (LaurentPolynomial ℤ) (K0 (Deg0 C)) (LaurentPolynomial.T t) =
      mkGr (shift (𝟙_ C) t) := by
  rw [Algebra.algebraMap_eq_smul_one, one_eq_mkGr, T_smul_mkGr]

end K0

end MonoidalShift

end CatSW

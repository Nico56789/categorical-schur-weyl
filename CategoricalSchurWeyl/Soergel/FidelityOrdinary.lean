/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.ClassicalMain
public import CategoricalSchurWeyl.Soergel.TheoremGradedShift2Main
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Theorem A and Theorem 7.2 for the ordinary category of Soergel bimodules: linearity and shifts

`Soergel/ClassicalMain.lean` proves Theorem A (Theorem 6.12, `\label{mainThm}`) and Theorem 7.2
(`\label{thm:graded}`) with the *ordinary* category of Soergel bimodules `SoergelCat k m` as
source (`k` a field): fully faithful, monoidal, equivalence in the stable range.  The versions
for `𝓑 = ^∅𝓑^∅ = Bcat k m` (`theoremA_linear`, `theorem_7_2_complete`) also say that the functor
is `k`-linear and commutes with the grading shifts, naturally and coherently (Mathlib's
`Functor.CommShift ℤ`).  This file transports these two pieces of structure to the ordinary
category, so that the ordinary versions say everything the paper says:

* `k`-linear structure on `SoergelCat k m` and on `SoergelCat^gr = Deg0 (SoergelCat k m)`
  (pointwise operations on bimodule maps; degrees are closed under `-` and `k`-scalars);
* the grading shift of `SoergelCat^gr` as a `ℤ`-action (`B ↦ B{t}`, `(B{t})_j = B_{j+t}`,
  paper l. 2100 / l. 3311; `IsSoergel` is closed under shifts, `IsSoergel.shift`), with the
  identity maps `B{0} = B`, `B{a+b} = B{a}{b}` as structure isomorphisms (exactly as for
  `𝓑^gr`, `TheoremGradedShift2.lean`);
* the inclusion `deg0SoergelToBcat : SoergelCat^gr ⥤ 𝓑^gr` (identity on bimodules and
  morphisms) commutes with the shifts, with identity commutation isomorphisms;
* hence `ΦgrOrd = deg0SoergelToBcat ⋙ Φgr τKL` commutes with shifts (Mathlib's composite
  `CommShift` structure), with commutation isomorphisms the canonical
  `M ⊗ B{t} ≅ (M ⊗ B){t}` (`ΦgrOrd_commShiftIso_app`, equal to `Φgr_shiftIso`);
* **`theorem_7_2_ordinary_complete`** and **`theoremA_ordinary_linear`**.
-/

@[expose] public section

namespace CatSW

open CategoryTheory MonoidalCategory GrBimod HomGrading

universe u

variable {k : Type u} [Field k] {n m : ℕ}

/-! ### `IsSoergel` is closed under grading shifts -/

/-- Ordinary Soergel bimodules are closed under grading shifts (`k` a field; via the
identification `IsSoergel = ^∅𝓑^∅`, `isSoergel_iff_isSingSoergel`, and the closure of
`^∅𝓑^∅` under shifts). -/
lemma IsSoergel.shift {M : RR k m ⟶ RR k m} (h : IsSoergel k m M) (t : ℤ) :
    IsSoergel k m (M.shift t) :=
  (isSoergel_iff_isSingSoergel _).2 (((isSoergel_iff_isSingSoergel _).1 h).shift t)

/-! ### Degrees in `SoergelCat` are closed under `-` and scalars -/

instance : IsNegClosed (SoergelCat k m) where
  isDeg_neg hf := Hom.IsHomogeneous.neg hf

instance : IsSMulClosed k (SoergelCat k m) where
  isDeg_smul c hf := Hom.IsHomogeneous.smul c hf

/-- `SoergelCat^gr` is `k`-linear. -/
noncomputable example : Linear k (Deg0 (SoergelCat k m)) := inferInstance

/-! ### Linearity of the inclusions -/

instance : (soergelToBcat k m).Additive where
  map_add := rfl

instance : (soergelToBcat k m).Linear k where
  map_smul _ _ := rfl

instance : (deg0SoergelToBcat (k := k) (m := m)).Additive where
  map_add := rfl

instance : (deg0SoergelToBcat (k := k) (m := m)).Linear k where
  map_smul _ _ := rfl

/-! ### The shift of `SoergelCat^gr` -/

lemma deg0S_hom_ext {X Y : Deg0 (SoergelCat k m)} {f g : X ⟶ Y}
    (h : f.hom.hom.toLin = g.hom.hom.toLin) : f = g :=
  WideSubcategory.hom_ext (h := ObjectProperty.hom_ext _ (GrBimod.hom_ext h))

variable (k m) in
/-- The shift functor `Σ_t : SoergelCat^gr ⥤ SoergelCat^gr`, `B ↦ B{t}`, `f ↦ f` (the same
bimodule map, still of degree `0`). -/
@[simps]
noncomputable def shiftS (t : ℤ) : Deg0 (SoergelCat k m) ⥤ Deg0 (SoergelCat k m) where
  obj B := ⟨⟨B.obj.obj.shift t, B.obj.property.shift t⟩⟩
  map f := ⟨ObjectProperty.homMk (shiftMap f.hom.hom t), shiftMap_isHomogeneous f.property t⟩

/-- `B{a} ≅ B{b}` in `SoergelCat^gr` when `a = b` (the identity map). -/
noncomputable def shiftSCongr (X : Deg0 (SoergelCat k m)) {a b : ℤ} (hab : a = b) :
    (shiftS k m a).obj X ≅ (shiftS k m b).obj X :=
  WideSubcategory.isoMk (ObjectProperty.isoMk _ (X.obj.obj.shiftCongrIso hab))
    (X.obj.obj.shiftCongrIso_hom_isHomogeneous hab)
    (Iso.inv_isHomogeneous₀ _ (X.obj.obj.shiftCongrIso_hom_isHomogeneous hab))

lemma shiftS_eqToHom (X : Deg0 (SoergelCat k m)) {a b : ℤ} (hab : a = b)
    (h : (shiftS k m a).obj X = (shiftS k m b).obj X) :
    eqToHom h = (shiftSCongr X hab).hom := by
  subst hab; exact deg0S_hom_ext (LinearMap.ext fun _ => rfl)

variable (k m) in
/-- The `ℤ`-action on `SoergelCat^gr` by grading shifts: `Σ_0 ≅ id` and
`Σ_{a+b} ≅ Σ_a ⋙ Σ_b` are the identity maps `B{0} = B`, `B{a+b} = B{a}{b}` (degree `0`). -/
noncomputable def shiftSCore : ShiftMkCore (Deg0 (SoergelCat k m)) ℤ where
  F := shiftS k m
  zero := NatIso.ofComponents (fun X => WideSubcategory.isoMk
      (ObjectProperty.isoMk _ X.obj.obj.shiftZeroIso) X.obj.obj.shiftZeroIso_hom_isHomogeneous
      (Iso.inv_isHomogeneous₀ _ X.obj.obj.shiftZeroIso_hom_isHomogeneous))
    (fun _ => deg0S_hom_ext rfl)
  add a b := NatIso.ofComponents (fun X => WideSubcategory.isoMk
      (ObjectProperty.isoMk _ (X.obj.obj.shiftAddIso' a b))
      (X.obj.obj.shiftAddIso'_hom_isHomogeneous a b)
      (Iso.inv_isHomogeneous₀ _ (X.obj.obj.shiftAddIso'_hom_isHomogeneous a b)))
    (fun _ => deg0S_hom_ext rfl)
  assoc_hom_app a b c X := by
    rw [shiftS_eqToHom X (add_assoc a b c)]; exact deg0S_hom_ext (LinearMap.ext fun _ => rfl)
  zero_add_hom_app a X := by
    rw [shiftS_eqToHom X (zero_add a)]; exact deg0S_hom_ext (LinearMap.ext fun _ => rfl)
  add_zero_hom_app a X := by
    rw [shiftS_eqToHom X (add_zero a)]; exact deg0S_hom_ext (LinearMap.ext fun _ => rfl)

/-- **The shift of `SoergelCat^gr` as a `ℤ`-action** (Mathlib's `HasShift`). -/
noncomputable instance instHasShiftDeg0Soergel : HasShift (Deg0 (SoergelCat k m)) ℤ :=
  hasShiftMk _ _ (shiftSCore k m)

/-- The shift functors of `SoergelCat^gr` are `B ↦ B{t}`. -/
lemma shiftFunctor_Deg0Soergel_obj (t : ℤ) (B : Deg0 (SoergelCat k m)) :
    ((shiftFunctor (Deg0 (SoergelCat k m)) t).obj B).obj.obj = B.obj.obj.shift t := rfl

/-- `B{0} ≅ B` is the identity map. -/
lemma shiftFunctorZero_Deg0Soergel_hom_app (B : Deg0 (SoergelCat k m)) :
    ((shiftFunctorZero (Deg0 (SoergelCat k m)) ℤ).hom.app B).hom.hom.toLin = LinearMap.id :=
  rfl

/-- `B{a+b} ≅ B{a}{b}` is the identity map. -/
lemma shiftFunctorAdd_Deg0Soergel_hom_app (a b : ℤ) (B : Deg0 (SoergelCat k m)) :
    ((shiftFunctorAdd (Deg0 (SoergelCat k m)) a b).hom.app B).hom.hom.toLin = LinearMap.id :=
  rfl

/-! ### The inclusion `SoergelCat^gr ⥤ 𝓑^gr` commutes with shifts -/

/-- The commutation isomorphism `ι(B{t}) ≅ ι(B){t}`: the identity (both sides are the same
bimodule `B{t}`). -/
noncomputable def deg0SoergelToBcatShiftIso (t : ℤ) :
    shiftFunctor (Deg0 (SoergelCat k m)) t ⋙ deg0SoergelToBcat ≅
      deg0SoergelToBcat ⋙ shiftFunctor (Deg0 (Vmn.Bcat k m)) t :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Vmn.deg0B_hom_ext rfl)

/-- **The inclusion `SoergelCat^gr ⥤ 𝓑^gr` commutes with the shifts** (identity commutation
isomorphisms). -/
noncomputable instance deg0SoergelToBcat_commShift :
    (deg0SoergelToBcat (k := k) (m := m)).CommShift ℤ where
  commShiftIso := deg0SoergelToBcatShiftIso
  commShiftIso_zero := by
    apply Iso.ext; apply NatTrans.ext; funext B
    exact Vmn.deg0B_hom_ext (k := k) (m := m) (LinearMap.ext fun _ => rfl)
  commShiftIso_add a b := by
    apply Iso.ext; apply NatTrans.ext; funext B
    exact Vmn.deg0B_hom_ext (k := k) (m := m) (LinearMap.ext fun _ => rfl)

lemma deg0SoergelToBcat_commShiftIso_hom_app (t : ℤ) (B : Deg0 (SoergelCat k m)) :
    ((deg0SoergelToBcat (k := k) (m := m)).commShiftIso t).hom.app B = 𝟙 _ := rfl

namespace Vmn

/-! ### `ΦgrOrd`: linear, commuting with shifts -/

/-- `ΦOrd : SoergelCat ⥤ End_𝒜(𝒱_{m,n})^rev` is additive. -/
instance ΦOrd_additive : (ΦOrd k n m).Additive := inferInstance

/-- `ΦOrd : SoergelCat ⥤ End_𝒜(𝒱_{m,n})^rev` is `k`-linear. -/
instance ΦOrd_linear : (ΦOrd k n m).Linear k := inferInstance

/-- `ΦgrOrd : SoergelCat^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is additive. -/
instance ΦgrOrd_additive : (ΦgrOrd k n m).Additive := inferInstance

/-- `ΦgrOrd : SoergelCat^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev` is `k`-linear. -/
instance ΦgrOrd_linear : (ΦgrOrd k n m).Linear k := inferInstance

/-- `ΦgrOrd` commutes with the shifts (composite of `deg0SoergelToBcat_commShift` and
`Φgr_commShift`). -/
noncomputable instance ΦgrOrd_commShift : (ΦgrOrd k n m).CommShift ℤ := inferInstance

/-- The commutation isomorphisms of `ΦgrOrd` with the shifts are the canonical isomorphisms
`F(B{t}) ≅ F(B){t}` of `𝓑^gr` (`Φgr_shiftIso`, the identity on pure tensors
`M ⊗ B{t} = (M ⊗ B){t}`). -/
lemma ΦgrOrd_commShiftIso_app (t : ℤ) (B : Deg0 (SoergelCat k m)) :
    ((ΦgrOrd k n m).commShiftIso t).app B =
      Φgr_shiftIso (τKL k n m) (deg0SoergelToBcat.obj B).obj t := by
  apply Iso.ext
  refine (Functor.commShiftIso_comp_hom_app deg0SoergelToBcat (Φgr (τKL k n m)) t B).trans ?_
  rw [deg0SoergelToBcat_commShiftIso_hom_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact congrArg Iso.hom (Φgr_commShiftIso_app (τKL k n m) t (deg0SoergelToBcat.obj B))

/-- **Theorem 7.2 (`thm:graded`), complete statement, ordinary Soergel bimodules** (`k` a
field). For all `m`, `n`, the functor `F = ΦgrOrd : SoergelCat^gr ⥤ End^gr_𝒜(𝒱_{m,n})^rev`,
`B ↦ - ⊗_R B`, is faithful, full, additive, `k`-linear, monoidal, and commutes with shifts
naturally and coherently (Mathlib's `Functor.CommShift ℤ`; commutation isomorphisms the
canonical `M ⊗ B{t} ≅ (M ⊗ B){t}` = `Φgr_shiftIso`; compatibility with `0` and `+`). If
`1 ≤ m ≤ n + 1` and `1 ≤ n`, it is moreover an equivalence of categories (monoidal:
`theorem_7_2_ordinary_monoidal`). -/
theorem theorem_7_2_ordinary_complete :
    (ΦgrOrd k n m).Faithful ∧ (ΦgrOrd k n m).Full ∧ (ΦgrOrd k n m).Additive ∧
      (ΦgrOrd k n m).Linear k ∧ Nonempty (ΦgrOrd k n m).Monoidal ∧
      Nonempty ((ΦgrOrd k n m).CommShift ℤ) ∧
      (∀ (t : ℤ) (B : Deg0 (SoergelCat k m)),
        ((ΦgrOrd k n m).commShiftIso t).app B =
          Φgr_shiftIso (τKL k n m) (deg0SoergelToBcat.obj B).obj t) ∧
      (ΦgrOrd k n m).commShiftIso (0 : ℤ) = Functor.CommShift.isoZero (ΦgrOrd k n m) ℤ ∧
      (∀ a b : ℤ, (ΦgrOrd k n m).commShiftIso (a + b) =
        Functor.CommShift.isoAdd ((ΦgrOrd k n m).commShiftIso a)
          ((ΦgrOrd k n m).commShiftIso b)) ∧
      (1 ≤ m → m ≤ n + 1 → 1 ≤ n → (ΦgrOrd k n m).IsEquivalence) :=
  ⟨(theorem_7_2_ordinary_fullyFaithful).1, (theorem_7_2_ordinary_fullyFaithful).2,
    inferInstance, inferInstance, ⟨inferInstance⟩, ⟨inferInstance⟩, ΦgrOrd_commShiftIso_app,
    Functor.commShiftIso_zero _ _, Functor.commShiftIso_add _,
    fun hm hmn hn => theorem_7_2_ordinary hm hmn hn⟩

/-- **Theorem 7.2, ordinary Soergel bimodules, naturality in `B`** of the commutation
isomorphisms, for every degree-`0` morphism `f : B ⟶ B'` of `SoergelCat^gr`. -/
theorem theorem_7_2_ordinary_shift_naturality {B B' : Deg0 (SoergelCat k m)} (f : B ⟶ B')
    (t : ℤ) :
    (ΦgrOrd k n m).map ((shiftFunctor (Deg0 (SoergelCat k m)) t).map f) ≫
        ((ΦgrOrd k n m).commShiftIso t).hom.app B' =
      ((ΦgrOrd k n m).commShiftIso t).hom.app B ≫
        (shiftFunctor (EndGr (D (τKL k n m))) t).map ((ΦgrOrd k n m).map f) :=
  ((ΦgrOrd k n m).commShiftIso t).hom.naturality f

/-- **Theorem A (Theorem 6.12, `mainThm`), ordinary Soergel bimodules, `k`-linear form**
(`k` a field): for all `m`, `n`, `ΦOrd : SoergelCat k m ⥤ End_𝒜(𝒱_{m,n})^rev`,
`B ↦ (- ⊗_R B, ζ^B)`, is faithful, full, additive, `k`-linear and monoidal; if `n ≥ 1` and
`1 ≤ m ≤ n + 1` it is an equivalence (a `k`-linear monoidal equivalence:
`theoremA_ordinary_monoidal`). -/
theorem theoremA_ordinary_linear :
    (ΦOrd k n m).Faithful ∧ (ΦOrd k n m).Full ∧ (ΦOrd k n m).Additive ∧
      (ΦOrd k n m).Linear k ∧ Nonempty (ΦOrd k n m).Monoidal ∧
      (1 ≤ m → m ≤ n + 1 → 1 ≤ n → (ΦOrd k n m).IsEquivalence) :=
  ⟨theoremA_ordinary_fullyFaithful.1, theoremA_ordinary_fullyFaithful.2, inferInstance,
    inferInstance, ⟨inferInstance⟩, fun hm hmn hn => theoremA_ordinary hm hmn hn⟩

/-- The functor of the monoidal equivalence `theoremAOrdinaryEquivalence` is `k`-linear. -/
theorem theoremAOrdinaryEquivalence_functor_linear (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theoremAOrdinaryEquivalence (k := k) hm hmn hn).functor.Additive ∧
      (theoremAOrdinaryEquivalence (k := k) hm hmn hn).functor.Linear k :=
  ⟨(inferInstance : (ΦOrd k n m).Additive), (inferInstance : (ΦOrd k n m).Linear k)⟩

/-- The functor of the monoidal equivalence `theorem_7_2_ordinaryEquivalence` is `k`-linear and
commutes with shifts. -/
theorem theorem_7_2_ordinaryEquivalence_functor (hm : 1 ≤ m) (hmn : m ≤ n + 1) (hn : 1 ≤ n) :
    (theorem_7_2_ordinaryEquivalence (k := k) hm hmn hn).functor.Additive ∧
      (theorem_7_2_ordinaryEquivalence (k := k) hm hmn hn).functor.Linear k ∧
      Nonempty ((theorem_7_2_ordinaryEquivalence (k := k) hm hmn hn).functor.CommShift ℤ) :=
  ⟨(inferInstance : (ΦgrOrd k n m).Additive), (inferInstance : (ΦgrOrd k n m).Linear k),
    ⟨(inferInstance : (ΦgrOrd k n m).CommShift ℤ)⟩⟩

end Vmn

end CatSW

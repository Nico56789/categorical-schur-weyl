/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.External

/-!
# Change of rings between singular Soergel categories, on split Grothendieck groups

Categorical inputs of the proofs of Lemma 7.4 (`thm:Abe`) and Theorem 7.5 (paper, §7.2–7.3).

For a singular Soergel bimodule `X ∈ ^{J'}𝓑^J`, tensoring on the left
`M ↦ X ⊗_{R^J} M` is an additive functor `^J𝓑^∅ ⥤ ^{J'}𝓑^∅` (`leftTensorSing`) which preserves
all degrees, hence induces an `𝒜`-linear map `leftK X : [^J𝓑^∅] → [^{J'}𝓑^∅]`.  It is right
`[𝓑]`-linear (`leftK_rightAct`), depends only on `X` up to degree-`0` isomorphism
(`leftK_congr`), is multiplicative (`leftK_comp`, `leftK_id`), and additive in `X` with
`leftK (X{t}) = v^t leftK X` (`leftK_shift`, `leftK_directSum`).

The main instances are given by the bimodules `stepBimod J K = R^{J ∩ K}` (`stepK J K`):
* **extension of scalars** `ext_J = R ⊗_{R^J} - : ^J𝓑^∅ ⥤ 𝓑` (`extFun`, `extK J = stepK ∅ J`).
  That `R ⊗_{R^J} M` is a Soergel bimodule (first half of the proof of Lemma 7.4) is
  `isSingSoergel_ext`: it follows from the closure of singular Soergel bimodules under
  tensor products (`IsSingSoergel.comp`) and `isSingSoergel_stepBimod`;
* **restriction** `res_J : 𝓑 ⥤ ^J𝓑^∅` (`resFun`, `resK J = stepK J ∅`), restricting the left
  action to `R^J` (`R^{J ∩ ∅} ⊗_R B ≅ B` with the left action restricted);
* more generally, for `I ⊆ J`, the extension `R^I ⊗_{R^J} - = stepK I J` and the restriction
  `stepK J I`, with the composition rules `stepK_comp_left`, `stepK_comp_right`.

Proved here: Lemma 7.4 items (1) `extK` is `𝒜`-linear, (2) right linearity
`extK (x · b) = extK x * b` (`extK_rightAct`), (3) `extK [R] = [R ⊗_{R^J} R]`
(`extK_classRsing`), and the generic change-of-rings rules of item (6).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Bicategory

namespace CatSW

namespace Vmn

universe u

open GrBimod HomGrading

variable {k : Type u} [CommRing k] {m : ℕ}

/-! ### Left tensoring by a singular Soergel bimodule -/

section LeftTensor

variable {J J' J'' : Set (Fin (m - 1))}

variable (k m) in
/-- `M ↦ X ⊗_{R^J} M : ^J𝓑^∅ ⥤ ^{J'}𝓑^∅` for a singular Soergel bimodule `X ∈ ^{J'}𝓑^J`. -/
@[simps]
noncomputable def leftTensorSing (X : Rinv k m J' ⟶ Rinv k m J) (hX : IsSingSoergel k m J' J X) :
    SBim k m J ∅ ⥤ SBim k m J' ∅ where
  obj M := ⟨X ≫ M.obj, hX.comp M.property⟩
  map f := ObjectProperty.homMk (X ◁ f.hom)
  map_id M := ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_id X M.obj)
  map_comp f g := ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_comp X f.hom g.hom)

instance (X : Rinv k m J' ⟶ Rinv k m J) (hX : IsSingSoergel k m J' J X) :
    (leftTensorSing k m X hX).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    (PreadditiveBicategory.whiskerLeft_add (𝔖 := GrAlg k) X f.hom g.hom)

lemma leftTensorSing_deg (X : Rinv k m J' ⟶ Rinv k m J) (hX : IsSingSoergel k m J' J X)
    {M N : SBim k m J ∅} (f : M ⟶ N) (d : ℤ) (hf : IsDeg f d) :
    IsDeg ((leftTensorSing k m X hX).map f) d :=
  GrAlg.whiskerLeft_isHomogeneous X (g := f.hom) hf

namespace K0

/-- **The map `[X ⊗ -] : [^J𝓑^∅] → [^{J'}𝓑^∅]`** induced by `M ↦ X ⊗_{R^J} M` (`𝒜`-linear,
since the functor preserves all degrees). -/
noncomputable def leftK (X : Rinv k m J' ⟶ Rinv k m J) (hX : IsSingSoergel k m J' J X) :
    KSing k m J →ₗ[LaurentPolynomial ℤ] KSing k m J' :=
  K0.mapGrₗ (leftTensorSing k m X hX) (leftTensorSing_deg X hX)

@[simp] lemma leftK_mkGr (X : Rinv k m J' ⟶ Rinv k m J) (hX : IsSingSoergel k m J' J X)
    (M : SBim k m J ∅) :
    leftK X hX (K0.mkGr M) = K0.mkGr (⟨X ≫ M.obj, hX.comp M.property⟩ : SBim k m J' ∅) :=
  K0.mapGrₗ_mkGr _ _ M

/-- Two `𝒜`-linear (even additive) maps out of `[^J𝓑^∅]` agreeing on classes are equal. -/
lemma linearMap_ext_mkGr {N : Type*} [AddCommGroup N] [Module (LaurentPolynomial ℤ) N]
    {f g : KSing k m J →ₗ[LaurentPolynomial ℤ] N} (h : ∀ M : SBim k m J ∅,
      f (K0.mkGr M) = g (K0.mkGr M)) : f = g := by
  have : f.toAddMonoidHom = g.toAddMonoidHom := K0.hom_ext_gr h
  exact LinearMap.ext fun x => DFunLike.congr_fun this x

/-- `[X ⊗ -]` only depends on `X` up to degree-`0` isomorphism. -/
lemma leftK_congr {X Y : Rinv k m J' ⟶ Rinv k m J} (hX : IsSingSoergel k m J' J X)
    (hY : IsSingSoergel k m J' J Y) (e : X ≅ Y) (he : e.hom.IsHomogeneous 0) :
    leftK X hX = leftK Y hY :=
  linearMap_ext_mkGr fun M => by
    rw [leftK_mkGr, leftK_mkGr]
    exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (whiskerRightIso e M.obj))
      (GrAlg.whiskerRight_isHomogeneous he M.obj)

/-- `[(X ⊗ Y) ⊗ -] = [X ⊗ -] ∘ [Y ⊗ -]` (associativity of the tensor product). -/
lemma leftK_comp {X : Rinv k m J'' ⟶ Rinv k m J'} {Y : Rinv k m J' ⟶ Rinv k m J}
    (hX : IsSingSoergel k m J'' J' X) (hY : IsSingSoergel k m J' J Y) :
    leftK (X ≫ Y) (hX.comp hY) = (leftK X hX).comp (leftK Y hY) :=
  linearMap_ext_mkGr fun M => by
    rw [LinearMap.comp_apply, leftK_mkGr, leftK_mkGr, leftK_mkGr]
    exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (α_ X Y M.obj))
      (GrAlg.associator_hom_isHomogeneous X Y M.obj)

/-- `[R^J ⊗_{R^J} -] = id`. -/
lemma leftK_id (J : Set (Fin (m - 1))) :
    leftK (𝟙 (Rinv k m J)) (IsSingSoergel.id J) = LinearMap.id :=
  linearMap_ext_mkGr fun M => by
    rw [leftK_mkGr, LinearMap.id_apply]
    exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (λ_ M.obj))
      (GrAlg.leftUnitor_hom_isHomogeneous M.obj)

/-- `[X{t} ⊗ -] = v^t [X ⊗ -]`. -/
lemma leftK_shift {X : Rinv k m J' ⟶ Rinv k m J} (hX : IsSingSoergel k m J' J X) (t : ℤ) :
    leftK (X.shift t) (hX.shift t) = (LaurentPolynomial.T t : LaurentPolynomial ℤ) • leftK X hX :=
  linearMap_ext_mkGr fun M => by
    rw [LinearMap.smul_apply, leftK_mkGr, leftK_mkGr, K0.T_smul_mkGr]
    exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (tensorShiftLeftIso X M.obj t))
      (tensorShiftLeftIso_hom_isHomogeneous X M.obj t)

/-- `[(⨁_r X_r) ⊗ -] = ∑_r [X_r ⊗ -]`. -/
lemma leftK_directSum {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → (Rinv k m J' ⟶ Rinv k m J))
    (hX : ∀ r, IsSingSoergel k m J' J (X r)) :
    leftK (directSum X) (IsSingSoergel.directSum hX) = ∑ r, leftK (X r) (hX r) :=
  linearMap_ext_mkGr fun M => by
    rw [leftK_mkGr, LinearMap.sum_apply]
    simp only [leftK_mkGr]
    let Z : ι → SBim k m J' ∅ := fun r => ⟨X r ≫ M.obj, (hX r).comp M.property⟩
    have hP : ClosedDirectSum (IsSingSoergel k m J' ∅) := fun _ h => IsSingSoergel.directSum h
    let c : Bicone Z := directSumBiconeFS _ hP Z
    rw [← K0.mkGr_pt_of_bicone (C := SBim k m J' ∅) c (fun j => directSumπ_isHomogeneous _ j)
      (fun j => directSumι_isHomogeneous _ j) (directSumBiconeFS_total _ hP Z)]
    exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (tensorDirectSumLeftIso X M.obj))
      (tensorDirectSumLeftIso_hom_isHomogeneous X M.obj)

/-- `[X ⊗ -]` vanishes if `X` is zero. -/
lemma leftK_of_isZero {X : Rinv k m J' ⟶ Rinv k m J} (hX : IsSingSoergel k m J' J X)
    (h : IsZero X) : leftK X hX = 0 :=
  linearMap_ext_mkGr fun M => by
    rw [leftK_mkGr, LinearMap.zero_apply]
    exact K0.mkGr_of_isZero (isZero_of_isZero_obj (isZero_tensor_left h M.obj))

/-- **Right `[𝓑]`-linearity**: `[X ⊗ (M ⊗ B)] = [(X ⊗ M) ⊗ B]`, i.e.
`leftK X (x · b) = (leftK X x) · b` (`K0.rightActSing J b x = x · b`). -/
lemma leftK_rightAct (X : Rinv k m J' ⟶ Rinv k m J) (hX : IsSingSoergel k m J' J X)
    (b : KB k m) (x : KSing k m J) :
    leftK X hX (K0.rightActSing J b x) = K0.rightActSing J' b (leftK X hX x) := by
  induction b using K0.induction_on_gr with
  | zero => simp
  | neg b h => simp only [map_neg, AddMonoidHom.neg_apply, h]
  | add b b' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | mk B =>
    induction x using K0.induction_on_gr with
    | zero => simp
    | neg x h => simp only [map_neg, h]
    | add x y hx hy => simp only [map_add, hx, hy]
    | mk M =>
      rw [rightActSing_mkGr_mkGr, leftK_mkGr, leftK_mkGr, rightActSing_mkGr_mkGr]
      exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (α_ X M.obj B.obj).symm)
        (GrAlg.associator_inv_isHomogeneous X M.obj B.obj)

end K0

end LeftTensor

/-! ### The product of `[𝓑]` and the right action on `[𝓑] = [^∅𝓑^∅]` -/

namespace K0

/-- In `[𝓑]`, left multiplication by `[B]` is `[B ⊗ -]`. -/
lemma mkGr_mul_eq_leftK (B : Bcat k m) (y : KB k m) :
    K0.mkGr B * y = leftK (J := ∅) (J' := ∅) B.obj B.property y := by
  induction y using K0.induction_on_gr with
  | zero => simp
  | neg y h => simp only [mul_neg, map_neg, h]
  | add y y' h h' => simp only [mul_add, map_add, h, h']
  | mk C =>
    rw [K0.mkGr_mul_mkGr, leftK_mkGr]
    rfl

/-- The right action of `[𝓑]` on `[^∅𝓑^∅] = [𝓑]` is right multiplication. -/
lemma rightActSing_empty (b y : KB k m) : K0.rightActSing ∅ b y = y * b := by
  induction b using K0.induction_on_gr with
  | zero => simp
  | neg b h => simp only [mul_neg, map_neg, AddMonoidHom.neg_apply, h]
  | add b b' h h' => simp only [mul_add, map_add, AddMonoidHom.add_apply, h, h']
  | mk B =>
    induction y using K0.induction_on_gr with
    | zero => simp
    | neg y h => simp only [neg_mul, map_neg, h]
    | add y y' h h' => simp only [add_mul, map_add, h, h']
    | mk C =>
      rw [rightActSing_mkGr_mkGr, K0.mkGr_mul_mkGr]
      rfl

end K0

/-! ### Steps: `R^{J ∩ K} ⊗_{R^K} -` -/

section Steps

variable (k m) in
/-- **`[R^{J ∩ K} ⊗_{R^K} -] : [^K𝓑^∅] → [^J𝓑^∅]`**.  For `J ⊆ K` this is the extension of
scalars `R^J ⊗_{R^K} -`, for `K ⊆ J` the restriction of the left action from `R^K` to `R^J`. -/
noncomputable def stepK (J K : Set (Fin (m - 1))) :
    KSing k m K →ₗ[LaurentPolynomial ℤ] KSing k m J :=
  K0.leftK (stepBimod k m J K) (isSingSoergel_stepBimod J K)

lemma stepK_mkGr (J K : Set (Fin (m - 1))) (M : SBim k m K ∅) :
    stepK k m J K (K0.mkGr M) = K0.mkGr (⟨stepBimod k m J K ≫ M.obj,
      (isSingSoergel_stepBimod J K).comp M.property⟩ : SBim k m J ∅) :=
  K0.leftK_mkGr _ _ M

/-- `stepK J J = id` (`R^J ⊗_{R^J} M ≅ M`). -/
lemma stepK_self (J : Set (Fin (m - 1))) : stepK k m J J = LinearMap.id := by
  rw [stepK, K0.leftK_congr _ (IsSingSoergel.id J) (stepBimodSelfIso J)
    (stepBimodSelfIso_hom_isHomogeneous J), K0.leftK_id]

/-- Composition of steps through a smaller set: for `I ⊆ J` with `I ∩ K = J ∩ K`,
`[R^{J∩I} ⊗_{R^I} R^{I∩K} ⊗_{R^K} -] = [R^{J∩K} ⊗_{R^K} -]`.  E.g. restricting in two steps
(`K = ∅`). -/
lemma stepK_comp_left {I J K : Set (Fin (m - 1))} (hIJ : I ⊆ J) (h : I ∩ K = J ∩ K) :
    (stepK k m J I).comp (stepK k m I K) = stepK k m J K := by
  rw [stepK, stepK, ← K0.leftK_comp, stepK]
  exact K0.leftK_congr _ _ (stepBimodCompIsoLeft hIJ h)
    (stepBimodCompIsoLeft_hom_isHomogeneous hIJ h)

/-- Composition of steps through a smaller set: for `I ⊆ K` with `J ∩ I = J ∩ K`.  E.g.
extending scalars in two steps (`J = ∅`). -/
lemma stepK_comp_right {I J K : Set (Fin (m - 1))} (hIK : I ⊆ K) (h : J ∩ I = J ∩ K) :
    (stepK k m J I).comp (stepK k m I K) = stepK k m J K := by
  rw [stepK, stepK, ← K0.leftK_comp, stepK]
  exact K0.leftK_congr _ _ (stepBimodCompIsoRight hIK h)
    (stepBimodCompIsoRight_hom_isHomogeneous hIK h)

/-- Steps are right `[𝓑]`-linear. -/
lemma stepK_rightAct (J K : Set (Fin (m - 1))) (b : KB k m) (x : KSing k m K) :
    stepK k m J K (K0.rightActSing K b x) = K0.rightActSing J b (stepK k m J K x) :=
  K0.leftK_rightAct _ _ b x

/-- Restriction sends `[R] ∈ [^I𝓑^∅]` to `[R] ∈ [^J𝓑^∅]` (for `I ⊆ J`:
`R^{J ∩ I} ⊗_{R^I} R ≅ R` as `(R^J, R)`-bimodules). -/
lemma stepK_classRsing {I J : Set (Fin (m - 1))} (hIJ : I ⊆ J) :
    stepK k m J I (classRsing I) = classRsing J := by
  rw [classRsing, stepK_mkGr]
  exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _
    (stepBimodCompIsoLeft hIJ (by simp)))
    (stepBimodCompIsoLeft_hom_isHomogeneous hIJ (by simp))

end Steps

/-! ### Extension of scalars `ext_J : ^J𝓑^∅ ⥤ 𝓑` and restriction `res_J : 𝓑 ⥤ ^J𝓑^∅` -/

section ExtRes

variable (J : Set (Fin (m - 1)))

/-- **Lemma 7.4, first half of the proof**: for `M ∈ ^J𝓑^∅`, `R ⊗_{R^J} M` is a Soergel
bimodule. -/
lemma isSingSoergel_ext (M : SBim k m J ∅) :
    IsSingSoergel k m ∅ ∅ (stepBimod k m ∅ J ≫ M.obj) :=
  (isSingSoergel_stepBimod ∅ J).comp M.property

/-- A Soergel bimodule with the left action restricted to `R^J` is a singular Soergel bimodule
in `^J𝓑^∅`. -/
lemma isSingSoergel_res (B : Bcat k m) : IsSingSoergel k m J ∅ (stepBimod k m J ∅ ≫ B.obj) :=
  (isSingSoergel_stepBimod J ∅).comp B.property

variable (k m) in
/-- **Extension of scalars** `ext_J = R ⊗_{R^J} - : ^J𝓑^∅ ⥤ 𝓑`. -/
noncomputable abbrev extFun : SBim k m J ∅ ⥤ Bcat k m :=
  leftTensorSing k m (stepBimod k m ∅ J) (isSingSoergel_stepBimod ∅ J)

variable (k m) in
/-- **Restriction** `res_J : 𝓑 ⥤ ^J𝓑^∅` (restriction of the left action to `R^J`, realized as
`R^{J ∩ ∅} ⊗_R -`). -/
noncomputable abbrev resFun : Bcat k m ⥤ SBim k m J ∅ :=
  leftTensorSing k m (stepBimod k m J ∅) (isSingSoergel_stepBimod J ∅)

variable (k m) in
/-- **`[ext_J] : [^J𝓑^∅] → [𝓑]`**, `[M] ↦ [R ⊗_{R^J} M]` (`𝒜`-linear). -/
noncomputable def extK : KSing k m J →ₗ[LaurentPolynomial ℤ] KB k m := stepK k m ∅ J

variable (k m) in
/-- **`[res_J] : [𝓑] → [^J𝓑^∅]`** (`𝒜`-linear). -/
noncomputable def resK : KB k m →ₗ[LaurentPolynomial ℤ] KSing k m J := stepK k m J ∅

@[simp] lemma extK_mkGr (M : SBim k m J ∅) :
    extK k m J (K0.mkGr M) = K0.mkGr (⟨stepBimod k m ∅ J ≫ M.obj, isSingSoergel_ext J M⟩ :
      Bcat k m) :=
  stepK_mkGr ∅ J M

@[simp] lemma resK_mkGr (B : Bcat k m) :
    resK k m J (K0.mkGr B) = K0.mkGr (⟨stepBimod k m J ∅ ≫ B.obj, isSingSoergel_res J B⟩ :
      SBim k m J ∅) :=
  stepK_mkGr J ∅ B

/-- **Lemma 7.4, right linearity**: `ext_J(M ⊗_R B) ≅ ext_J(M) ⊗_R B` (associativity, degree
`0`), hence `[ext_J](x · b) = [ext_J](x) * b` in `[𝓑]`. -/
lemma extK_rightAct (b : KB k m) (x : KSing k m J) :
    extK k m J (K0.rightActSing J b x) = extK k m J x * b := by
  exact (stepK_rightAct ∅ J b x).trans (K0.rightActSing_empty _ _)

/-- Restriction is right `[𝓑]`-linear: `[res_J](y * b) = [res_J](y) · b`. -/
lemma resK_mul (y b : KB k m) : resK k m J (y * b) = K0.rightActSing J b (resK k m J y) := by
  exact (congrArg (stepK k m J ∅) (K0.rightActSing_empty b y).symm).trans
    (stepK_rightAct J ∅ b y)

/-- **`[ext_J] [R] = [R ⊗_{R^J} R]`** (`R` as an `(R^J, R)`-bimodule). -/
lemma extK_classRsing : extK k m J (classRsing J) = K0.mkGr (RJR k m J) := by
  rw [classRsing, extK_mkGr]
  rfl

/-- `[res_J] [R] = [R]` (`R` as an `(R^J, R)`-bimodule). -/
lemma resK_one : resK k m J 1 = classRsing J := by
  rw [K0.one_eq_mkGr, resK_mkGr]
  exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (ρ_ _)) (GrAlg.rightUnitor_hom_isHomogeneous _)

/-- Extension in two steps: for `I ⊆ J`, `R ⊗_{R^I} (R^I ⊗_{R^J} M) ≅ R ⊗_{R^J} M`. -/
lemma extK_comp_stepK {I : Set (Fin (m - 1))} (hIJ : I ⊆ J) :
    (extK k m I).comp (stepK k m I J) = extK k m J :=
  stepK_comp_right hIJ (by simp)

/-- Restriction in two steps: for `I ⊆ J`, restricting from `R` to `R^I` and then to `R^J`. -/
lemma stepK_comp_resK {I : Set (Fin (m - 1))} (hIJ : I ⊆ J) :
    (stepK k m J I).comp (resK k m I) = resK k m J :=
  stepK_comp_left hIJ (by simp)

end ExtRes

end Vmn

end CatSW

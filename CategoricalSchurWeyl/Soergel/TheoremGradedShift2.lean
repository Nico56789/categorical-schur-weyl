/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremGradedShift
public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Theorem 7.2 (`thm:graded`): `F` commutes with shifts, naturally and coherently

Paper, §7.1 (`sec:graded-tensor`, `ss:graded2KM`): "Recall our convention `(M{r})_j = M_{j+r}`.
[...] We shift functors by shifting their values. The above shift isomorphisms are strongly
equivariant by naturality of the `ζ_i`." and Theorem 7.2: "tensoring on the right gives a fully
faithful monoidal functor `F : 𝓑_m^gr ⟶ End^gr_{𝒜_{n+1}}(𝒱_{m,n})^rev` commuting with shifts".

`TheoremGradedShift.lean` gives, for every `B` and `t`, an isomorphism `F(B{t}) ≅ F(B){t}`
(`Φgr_shiftIso`).  Here we upgrade this to the standard (Mathlib) notion of a functor commuting
with shifts by `ℤ` (`Functor.CommShift`, which is Verdier's notion, see the Mathlib docstring):

* the shift of `𝓑^gr` as an honest `ℤ`-action (`CategoryTheory.HasShift (Deg0 (Bcat k m)) ℤ`),
  with shift functors `shiftB t : B ↦ B{t}` (`Bshift`), `f ↦ f` (the same bimodule map), and
  structure isomorphisms `B{0} ≅ B`, `B{a+b} ≅ B{a}{b}` given by the identity maps (degree `0`);
* the shift of `End^gr_𝒜(𝒱_{m,n})` as an honest `ℤ`-action
  (`CategoryTheory.HasShift (EndGr (D τ)) ℤ`): "we shift functors by shifting their values",
  `G ↦ G{t} := G ⊗ SVgr τ t` (in the `^rev` convention `G ⊗ H = G ⋙ H`, so the underlying
  functor of `G{t}` is `M ↦ G(M){t}`), with structure isomorphisms `G{0} ≅ G`,
  `G{a+b} ≅ G{a}{b}` whose components are the identity maps `G(M){0} = G(M)`,
  `G(M){a+b} = G(M){a}{b}` (they are strongly equivariant and of degree `0`);
* the identification of the strongly equivariant structure of the shift functor `SV τ t`
  (transported in `TheoremGradedShift.lean`) with the canonical isomorphism
  `E_i(M{t}) = E_i ⊗ M{t} ≅ (E_i ⊗ M){t}` (`SV_ζ_hom_app_hom`), hence of `ζ_{G{t}}` with the
  shift of `ζ_G` (`shiftEnd_obj_ζ_hom_app_hom`);
* **`Φgr_commShift : (Φgr τ).CommShift ℤ`**: `F` commutes with the shifts, i.e. natural
  isomorphisms `ΦgrCommShiftIso t : Σ_t ⋙ F ≅ F ⋙ (-){t}` (naturality in `B` for all degree-`0`
  morphisms), compatible with `Σ_0 ≅ id` and `Σ_{a+b} ≅ Σ_a Σ_b` (Mathlib's axioms
  `commShiftIso_zero`, `commShiftIso_add`); its components are the existing `Φgr_shiftIso`
  (`ΦgrCommShiftIso_app`), and they are the canonical maps `M ⊗ B{t} ≅ (M ⊗ B){t}`
  (identity on pure tensors, `Φgr_shiftIso_hom_app`).

Compatibility with the monoidal structures (shift = tensoring with `R{t}`, half-braiding of the
shift, `F(B{s} ⊗ B'{t})`) is in `TheoremGradedShift2Monoidal.lean`.
-/

@[expose] public section

open CategoryTheory Bicategory MonoidalCategory

namespace CatSW

namespace GrBimod

universe u

variable {k : Type u} [CommRing k] {A B : GrAlg k} (M : GrBimod A B)

/-- `M{a+b} ≅ (M{a}){b}` via the identity map (degree `0`): with `(M{r})_j = M_{j+r}`, both
sides have `j`-th piece `M_{j+a+b}`. -/
noncomputable def shiftAddIso' (a b : ℤ) : M.shift (a + b) ≅ (M.shift a).shift b :=
  isoOfLinearEquiv (M := M.shift (a + b)) (N := (M.shift a).shift b) (LinearEquiv.refl k M)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    (fun i x (hx : x ∈ M.deg (i + (a + b))) =>
      show x ∈ M.deg (i + 0 + b + a) by rwa [show i + 0 + b + a = i + (a + b) by ring])

@[simp] lemma shiftAddIso'_hom_toLin (a b : ℤ) :
    (M.shiftAddIso' a b).hom.toLin = LinearMap.id := rfl

@[simp] lemma shiftAddIso'_inv_toLin (a b : ℤ) :
    (M.shiftAddIso' a b).inv.toLin = LinearMap.id := rfl

lemma shiftAddIso'_hom_isHomogeneous (a b : ℤ) : (M.shiftAddIso' a b).hom.IsHomogeneous 0 :=
  fun i x (hx : x ∈ M.deg (i + (a + b))) =>
    show x ∈ M.deg (i + 0 + b + a) by rwa [show i + 0 + b + a = i + (a + b) by ring]

/-- The identity map `M{a} → M{b}` (for `a = b`) is homogeneous of degree `0`. -/
lemma shiftEqDeg {a b : ℤ} (hab : a = b) :
    IsHomogeneousOfDegree (M.shift a) (M.shift b) (LinearEquiv.refl k M).toLinearMap 0 :=
  fun i x (hx : x ∈ M.deg (i + a)) => show x ∈ M.deg (i + 0 + b) by rw [add_zero, ← hab]; exact hx

/-- `M{a} ≅ M{b}` for `a = b`, via the identity map (degree `0`). -/
noncomputable def shiftCongrIso {a b : ℤ} (hab : a = b) : M.shift a ≅ M.shift b :=
  isoOfLinearEquiv (M := M.shift a) (N := M.shift b) (LinearEquiv.refl k M)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0 (M.shiftEqDeg hab)

lemma shiftCongrIso_hom_isHomogeneous {a b : ℤ} (hab : a = b) :
    (M.shiftCongrIso hab).hom.IsHomogeneous 0 := M.shiftEqDeg hab

end GrBimod

namespace Vmn

universe u

open GrBimod HomGrading

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-! ### Ext lemmas -/

omit [IsDomain k] in
lemma deg0B_hom_ext {X Y : Deg0 (Bcat k m)} {f g : X ⟶ Y}
    (h : f.hom.hom.toLin = g.hom.hom.toLin) : f = g :=
  WideSubcategory.hom_ext (h := ObjectProperty.hom_ext _ (GrBimod.hom_ext h))

omit [IsDomain k] in
lemma vcat_hom_ext {X Y : Vcat k n m} {f g : X ⟶ Y} (h : f.hom.toLin = g.hom.toLin) : f = g :=
  ObjectProperty.hom_ext _ (GrBimod.hom_ext h)

omit [IsDomain k] in
lemma endGr_hom_ext {D' : KMData k (Fin n) (Wt n) (Vcat k n m)} {X Y : EndGr D'} {f g : X ⟶ Y}
    (h : ∀ M, (f.hom.hom.nat.app M).hom.toLin = (g.hom.hom.nat.app M).hom.toLin) : f = g := by
  apply WideSubcategory.hom_ext
  apply ObjectProperty.hom_ext
  apply StrEquivEnd.Hom.ext
  ext M
  exact GrBimod.hom_ext (h M)

/-! ### The shift of `𝓑^gr` as a `ℤ`-action -/

variable (k m) in
/-- The shift functor `Σ_t : 𝓑^gr ⥤ 𝓑^gr`, `B ↦ B{t}` (`Bshift`), `f ↦ f` (the same bimodule
map, which is still of degree `0`). -/
@[simps]
noncomputable def shiftB (t : ℤ) : Deg0 (Bcat k m) ⥤ Deg0 (Bcat k m) where
  obj B := ⟨Bshift B.obj t⟩
  map f := ⟨ObjectProperty.homMk (shiftMap f.hom.hom t), shiftMap_isHomogeneous f.property t⟩

omit [IsDomain k] in
/-- `B{a} ≅ B{b}` in `𝓑^gr` when `a = b` (the identity map). -/
noncomputable def shiftBCongr (X : Deg0 (Bcat k m)) {a b : ℤ} (hab : a = b) :
    (shiftB k m a).obj X ≅ (shiftB k m b).obj X :=
  WideSubcategory.isoMk (ObjectProperty.isoMk _ (X.obj.obj.shiftCongrIso hab))
    (X.obj.obj.shiftCongrIso_hom_isHomogeneous hab)
    (Iso.inv_isHomogeneous₀ _ (X.obj.obj.shiftCongrIso_hom_isHomogeneous hab))

omit [IsDomain k] in
lemma shiftB_eqToHom (X : Deg0 (Bcat k m)) {a b : ℤ} (hab : a = b)
    (h : (shiftB k m a).obj X = (shiftB k m b).obj X) :
    eqToHom h = (shiftBCongr X hab).hom := by
  subst hab; exact deg0B_hom_ext (LinearMap.ext fun _ => rfl)

variable (k m) in
/-- The `ℤ`-action on `𝓑^gr` by grading shifts: `Σ_0 ≅ id` and `Σ_{a+b} ≅ Σ_a ⋙ Σ_b` are the
identity maps `B{0} = B`, `B{a+b} = B{a}{b}` (degree `0`). -/
noncomputable def shiftBCore : ShiftMkCore (Deg0 (Bcat k m)) ℤ where
  F := shiftB k m
  zero := NatIso.ofComponents (fun X => WideSubcategory.isoMk
      (ObjectProperty.isoMk _ X.obj.obj.shiftZeroIso) X.obj.obj.shiftZeroIso_hom_isHomogeneous
      (Iso.inv_isHomogeneous₀ _ X.obj.obj.shiftZeroIso_hom_isHomogeneous))
    (fun _ => deg0B_hom_ext rfl)
  add a b := NatIso.ofComponents (fun X => WideSubcategory.isoMk
      (ObjectProperty.isoMk _ (X.obj.obj.shiftAddIso' a b))
      (X.obj.obj.shiftAddIso'_hom_isHomogeneous a b)
      (Iso.inv_isHomogeneous₀ _ (X.obj.obj.shiftAddIso'_hom_isHomogeneous a b)))
    (fun _ => deg0B_hom_ext rfl)
  assoc_hom_app a b c X := by
    rw [shiftB_eqToHom X (add_assoc a b c)]; exact deg0B_hom_ext (LinearMap.ext fun _ => rfl)
  zero_add_hom_app a X := by
    rw [shiftB_eqToHom X (zero_add a)]; exact deg0B_hom_ext (LinearMap.ext fun _ => rfl)
  add_zero_hom_app a X := by
    rw [shiftB_eqToHom X (add_zero a)]; exact deg0B_hom_ext (LinearMap.ext fun _ => rfl)

/-- **The shift of `𝓑^gr` as a `ℤ`-action** (Mathlib's `HasShift`). -/
noncomputable instance instHasShiftDeg0Bcat : CategoryTheory.HasShift (Deg0 (Bcat k m)) ℤ :=
  CategoryTheory.hasShiftMk _ _ (shiftBCore k m)

omit [IsDomain k] in
/-- The shift functors of `𝓑^gr` are `shiftB`; on objects, `Bshift`. -/
lemma shiftFunctor_Deg0Bcat (t : ℤ) :
    CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t = shiftB k m t := rfl

omit [IsDomain k] in
lemma shiftFunctor_Deg0Bcat_obj (t : ℤ) (B : Deg0 (Bcat k m)) :
    ((CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t).obj B).obj = Bshift B.obj t := rfl

omit [IsDomain k] in
/-- `B{0} ≅ B` is the identity map. -/
lemma shiftFunctorZero_Deg0Bcat_hom_app (B : Deg0 (Bcat k m)) :
    ((CategoryTheory.shiftFunctorZero (Deg0 (Bcat k m)) ℤ).hom.app B).hom.hom.toLin =
      LinearMap.id := rfl

omit [IsDomain k] in
/-- `B{a+b} ≅ B{a}{b}` is the identity map. -/
lemma shiftFunctorAdd_Deg0Bcat_hom_app (a b : ℤ) (B : Deg0 (Bcat k m)) :
    ((CategoryTheory.shiftFunctorAdd (Deg0 (Bcat k m)) a b).hom.app B).hom.hom.toLin =
      LinearMap.id := rfl

/-! ### The shift functor of `𝒱_{m,n}` and its strongly equivariant structure -/

variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- **The strongly equivariant structure of the shift functor is the canonical one**: the
isomorphism `ζ_i : E_i(M{t}) ≅ (E_i M){t}` of `SV τ t` (transported from `- ⊗_R R{t}` in
`TheoremGradedShift.lean`) is `E_i ⊗ M{t} ≅ (E_i ⊗ M){t}`, the identity on pure tensors. -/
lemma SV_ζ_hom_app_hom (t : ℤ) (i : Fin n) (M : Vcat k n m) :
    (((SV τ t).ζ i).hom.app M).hom = (tensorShiftRightIso (Ebimod k m i) M.obj t).hom := by
  apply tensor_hom_ext
  intro x y
  change (Ebimod k m i ≫ M.obj).ract 1 (tmul x y) = tmul x y
  simp only [map_one, one_apply_eq_self]
  rfl

@[simp] lemma SV_G_map_hom (t : ℤ) {M N : Vcat k n m} (f : M ⟶ N) :
    ((SV τ t).G.map f).hom = shiftMap f.hom t := rfl

variable (k n m) in
/-- `M{0} ≅ M` in `𝒱_{m,n}` (the identity map), natural in `M`. -/
noncomputable def shiftVZero : shiftV k n m 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ M.obj.shiftZeroIso)
    (fun _ => vcat_hom_ext rfl)

variable (k n m) in
/-- `M{a+b} ≅ M{a}{b}` in `𝒱_{m,n}` (the identity map), natural in `M`. -/
noncomputable def shiftVAdd (a b : ℤ) :
    shiftV k n m (a + b) ≅ shiftV k n m a ⋙ shiftV k n m b :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (M.obj.shiftAddIso' a b))
    (fun _ => vcat_hom_ext rfl)

variable (k n m) in
/-- `M{a} ≅ M{b}` in `𝒱_{m,n}` for `a = b` (the identity map), natural in `M`. -/
noncomputable def shiftVCongr {a b : ℤ} (hab : a = b) : shiftV k n m a ≅ shiftV k n m b :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (M.obj.shiftCongrIso hab))
    (fun _ => vcat_hom_ext rfl)

lemma E_hom_ext (i : Fin n) {X Y : Vcat k n m} {f g : ((D τ).E i).obj X ⟶ Y}
    (h : ∀ x y, f.hom.toLin (tmul x y) = g.hom.toLin (tmul x y)) : f = g :=
  ObjectProperty.hom_ext _ (tensor_hom_ext h)

/-- `SV 0 ≅ 𝟙` as strongly equivariant functors (components: the identity maps `M{0} = M`). -/
noncomputable def SVZeroIso : SV τ 0 ≅ 𝟙_ (StrEquivEnd (D τ)) :=
  StrEquivEnd.isoMk (shiftVZero k n m) (fun i M => E_hom_ext τ i (fun x y => by
    simp only [ObjectProperty.FullSubcategory.comp_hom, SV_ζ_hom_app_hom]
    rfl))

/-- `SV (a+b) ≅ SV a ⊗ SV b` as strongly equivariant functors (components: the identity maps
`M{a+b} = M{a}{b}`). -/
noncomputable def SVAddIso (a b : ℤ) : SV τ (a + b) ≅ SV τ a ⊗ SV τ b :=
  StrEquivEnd.isoMk (shiftVAdd k n m a b) (fun i M => E_hom_ext τ i (fun x y => by
    simp only [StrEquivEnd.tensorObj_ζ_hom_app, ObjectProperty.FullSubcategory.comp_hom]
    simp only [SV_G_map_hom, SV_ζ_hom_app_hom]
    rfl))

/-- `SV a ≅ SV b` for `a = b`, as strongly equivariant functors (the identity maps). -/
noncomputable def SVCongrIso {a b : ℤ} (hab : a = b) : SV τ a ≅ SV τ b :=
  StrEquivEnd.isoMk (shiftVCongr k n m hab) (fun i M => E_hom_ext τ i (fun x y => by
    simp only [ObjectProperty.FullSubcategory.comp_hom, SV_ζ_hom_app_hom]
    rfl))

/-- `SVgr 0 ≅ 𝟙` in `End^gr`. -/
noncomputable def SVgrZeroIso : SVgr τ 0 ≅ 𝟙_ (EndGr (D τ)) :=
  WideSubcategory.isoMk ((gradedObj (D τ)).isoMk (SVZeroIso τ))
    (fun M => (isDeg_Vcat_iff _ _).2 M.obj.shiftZeroIso_hom_isHomogeneous)
    (fun M => (isDeg_Vcat_iff _ _).2
      (Iso.inv_isHomogeneous₀ _ M.obj.shiftZeroIso_hom_isHomogeneous))

/-- `SVgr (a+b) ≅ SVgr a ⊗ SVgr b` in `End^gr`. -/
noncomputable def SVgrAddIso (a b : ℤ) : SVgr τ (a + b) ≅ SVgr τ a ⊗ SVgr τ b :=
  WideSubcategory.isoMk ((gradedObj (D τ)).isoMk (SVAddIso τ a b))
    (fun M => (isDeg_Vcat_iff _ _).2 (M.obj.shiftAddIso'_hom_isHomogeneous a b))
    (fun M => (isDeg_Vcat_iff _ _).2
      (Iso.inv_isHomogeneous₀ _ (M.obj.shiftAddIso'_hom_isHomogeneous a b)))

/-- `SVgr a ≅ SVgr b` in `End^gr` for `a = b`. -/
noncomputable def SVgrCongrIso {a b : ℤ} (hab : a = b) : SVgr τ a ≅ SVgr τ b :=
  WideSubcategory.isoMk ((gradedObj (D τ)).isoMk (SVCongrIso τ hab))
    (fun M => (isDeg_Vcat_iff _ _).2 (M.obj.shiftCongrIso_hom_isHomogeneous hab))
    (fun M => (isDeg_Vcat_iff _ _).2
      (Iso.inv_isHomogeneous₀ _ (M.obj.shiftCongrIso_hom_isHomogeneous hab)))

/-! ### The shift of `End^gr_𝒜(𝒱_{m,n})` as a `ℤ`-action -/

/-- The shift `G ↦ G{t}` of `End^gr_𝒜(𝒱_{m,n})^rev`, "shifting values":
`G{t} = G ⊗ SVgr t`, whose underlying functor is `G ⋙ (-){t}`, i.e. `M ↦ G(M){t}`. -/
noncomputable abbrev shiftEnd (t : ℤ) : EndGr (D τ) ⥤ EndGr (D τ) := tensorRight (SVgr τ t)

lemma shiftEnd_eqToHom (G : EndGr (D τ)) {a b : ℤ} (hab : a = b)
    (h : (shiftEnd τ a).obj G = (shiftEnd τ b).obj G) :
    eqToHom h = (whiskerLeftIso G (SVgrCongrIso τ hab)).hom := by
  subst hab; exact endGr_hom_ext (fun _ => LinearMap.ext fun _ => rfl)

/-- The `ℤ`-action on `End^gr` by shifting values: `G{0} ≅ G` and `G{a+b} ≅ G{a}{b}` have as
components the identity maps `G(M){0} = G(M)`, `G(M){a+b} = G(M){a}{b}`. -/
noncomputable def shiftEndCore : ShiftMkCore (EndGr (D τ)) ℤ where
  F := shiftEnd τ
  zero := (tensoringRight _).mapIso (SVgrZeroIso τ) ≪≫ rightUnitorNatIso _
  add a b := (tensoringRight _).mapIso (SVgrAddIso τ a b) ≪≫ tensorRightTensor _ _
  assoc_hom_app a b c G := by
    rw [shiftEnd_eqToHom τ G (add_assoc a b c)]
    exact endGr_hom_ext (fun _ => LinearMap.ext fun _ => rfl)
  zero_add_hom_app a G := by
    rw [shiftEnd_eqToHom τ G (zero_add a)]
    exact endGr_hom_ext (fun _ => LinearMap.ext fun _ => rfl)
  add_zero_hom_app a G := by
    rw [shiftEnd_eqToHom τ G (add_zero a)]
    exact endGr_hom_ext (fun _ => LinearMap.ext fun _ => rfl)

/-- **The shift of `End^gr_𝒜(𝒱_{m,n})^rev` as a `ℤ`-action** (Mathlib's `HasShift`): shifting
values. -/
noncomputable instance instHasShiftEndGr : CategoryTheory.HasShift (EndGr (D τ)) ℤ :=
  CategoryTheory.hasShiftMk _ _ (shiftEndCore τ)

/-- The shift functors of `End^gr` are `G ↦ G ⊗ SVgr t`. -/
lemma shiftFunctor_EndGr (t : ℤ) :
    CategoryTheory.shiftFunctor (EndGr (D τ)) t = tensorRight (SVgr τ t) := rfl

/-- **"We shift functors by shifting their values"**: the underlying functor of `G{t}` is
`M ↦ G(M){t}`. -/
lemma shiftFunctor_EndGr_obj_G (t : ℤ) (G : EndGr (D τ)) :
    ((CategoryTheory.shiftFunctor (EndGr (D τ)) t).obj G).obj.obj.G = G.obj.obj.G ⋙ shiftV k n m t :=
  rfl

/-- The strongly equivariant structure of `G{t}`: `ζ_{G{t},i}` at `M` is
`E_i(G(M){t}) ≅ (E_i G(M)){t}` (canonical) followed by `(ζ_{G,i})_M{t}`. -/
lemma shiftFunctor_EndGr_obj_ζ_hom_app_hom (t : ℤ) (G : EndGr (D τ)) (i : Fin n)
    (M : Vcat k n m) :
    ((((CategoryTheory.shiftFunctor (EndGr (D τ)) t).obj G).obj.obj.ζ i).hom.app M).hom =
      (tensorShiftRightIso (Ebimod k m i) (G.obj.obj.G.obj M).obj t).hom ≫
        shiftMap ((G.obj.obj.ζ i).hom.app M).hom t := by
  show (((G.obj.obj ⊗ SV τ t).ζ i).hom.app M).hom = _
  rw [StrEquivEnd.tensorObj_ζ_hom_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, SV_ζ_hom_app_hom, SV_G_map_hom]
  rfl

/-- `G{0} ≅ G` has identity components. -/
lemma shiftFunctorZero_EndGr_hom_app (G : EndGr (D τ)) (M : Vcat k n m) :
    (((CategoryTheory.shiftFunctorZero (EndGr (D τ)) ℤ).hom.app G).hom.hom.nat.app M).hom.toLin =
      LinearMap.id := rfl

/-- `G{a+b} ≅ G{a}{b}` has identity components. -/
lemma shiftFunctorAdd_EndGr_hom_app (a b : ℤ) (G : EndGr (D τ)) (M : Vcat k n m) :
    (((CategoryTheory.shiftFunctorAdd (EndGr (D τ)) a b).hom.app G).hom.hom.nat.app M).hom.toLin =
      LinearMap.id := rfl

/-! ### `F` commutes with the shifts -/

/-- The component of `Φgr_shiftIso B t : F(B{t}) ≅ F(B){t}` at `M` is the canonical isomorphism
`M ⊗ B{t} ≅ (M ⊗ B){t}` (the identity on pure tensors). -/
lemma Φgr_shiftIso_hom_app (B : Bcat k m) (t : ℤ) (M : Vcat k n m) :
    ((Φgr_shiftIso τ B t).hom.hom.hom.nat.app M).hom =
      (tensorShiftRightIso M.obj B.obj t).hom := by
  apply tensor_hom_ext
  intro x y
  change (M.obj ≫ B.obj).ract 1 (tmul x y) = tmul x y
  simp only [map_one, one_apply_eq_self]
  rfl

lemma endGrΦ_hom_ext {B : Deg0 (Bcat k m)} {Y : EndGr (D τ)} {f g : (Φgr τ).obj B ⟶ Y}
    (h : ∀ (M : Vcat k n m) (x : M.obj.carrier) (y : B.obj.obj.carrier),
      (f.hom.hom.nat.app M).hom.toLin (tmul x y) = (g.hom.hom.nat.app M).hom.toLin (tmul x y)) :
    f = g :=
  endGr_hom_ext (fun M => congrArg GrBimod.Hom.toLin (tensor_hom_ext (h M)))

/-- The canonical isomorphism `F(B{t}) ≅ F(B){t}` of strongly equivariant functors: its
component at `M` is `M ⊗ B{t} ≅ (M ⊗ B){t}` (identity on pure tensors). -/
noncomputable def ΦShiftCanon (B : Bcat k m) (t : ℤ) :
    (Φ τ).obj (Bshift B t) ≅ (Φ τ).obj B ⊗ SV τ t :=
  StrEquivEnd.isoMk (NatIso.ofComponents
      (fun M => ObjectProperty.isoMk _ (tensorShiftRightIso M.obj B.obj t))
      (fun _ => ObjectProperty.hom_ext _ (tensor_hom_ext fun _ _ => rfl)))
    (fun _ _ => ObjectProperty.hom_ext _ (tensor_hom_ext₃_right fun _ _ _ => by
      simp only [ObjectProperty.FullSubcategory.comp_hom, StrEquivEnd.tensorObj_ζ_hom_app,
        SV_G_map_hom, SV_ζ_hom_app_hom]
      rfl))

/-- `ΦShiftCanon` as an isomorphism of `End^gr` (its components have degree `0`). -/
noncomputable def ΦgrShiftCanon (B : Bcat k m) (t : ℤ) :
    (Φgr τ).obj ⟨Bshift B t⟩ ≅ (Φgr τ).obj ⟨B⟩ ⊗ SVgr τ t :=
  WideSubcategory.isoMk ((gradedObj (D τ)).isoMk (ΦShiftCanon τ B t))
    (fun _ => (isDeg_Vcat_iff _ _).2 (tensorShiftRightIso_hom_isHomogeneous _ _ _))
    (fun _ => (isDeg_Vcat_iff _ _).2
      (Iso.inv_isHomogeneous₀ _ (tensorShiftRightIso_hom_isHomogeneous _ _ _)))

/-- The existing `Φgr_shiftIso` (built from the monoidal structure of `F`, `B{t} ≅ B ⊗ R{t}` and
`F(R{t}) ≅ SV t`) is the canonical isomorphism. -/
lemma Φgr_shiftIso_eq_canon (B : Bcat k m) (t : ℤ) : Φgr_shiftIso τ B t = ΦgrShiftCanon τ B t :=
  Iso.ext (endGr_hom_ext fun M => congrArg GrBimod.Hom.toLin (Φgr_shiftIso_hom_app τ B t M))

/-- **Naturality**: the commutation isomorphism `Σ_t ⋙ F ≅ F ⋙ (-){t}` (natural in `B` with
respect to all morphisms of `𝓑^gr`). -/
noncomputable def ΦgrCommShiftIso (t : ℤ) :
    CategoryTheory.shiftFunctor (Deg0 (Bcat k m)) t ⋙ Φgr τ ≅
      Φgr τ ⋙ CategoryTheory.shiftFunctor (EndGr (D τ)) t :=
  NatIso.ofComponents (fun B => ΦgrShiftCanon τ B.obj t)
    (fun _ => endGrΦ_hom_ext τ (fun _ _ _ => rfl))

/-- The components of `ΦgrCommShiftIso t` are the existing isomorphisms `Φgr_shiftIso B t`. -/
lemma ΦgrCommShiftIso_app (t : ℤ) (B : Deg0 (Bcat k m)) :
    (ΦgrCommShiftIso τ t).app B = Φgr_shiftIso τ B.obj t :=
  (Φgr_shiftIso_eq_canon τ B.obj t).symm

/-- **Theorem 7.2, "commuting with shifts"** (naturally and coherently): `F = Φgr τ` commutes
with the `ℤ`-actions by shifts on `𝓑^gr` and on `End^gr_𝒜(𝒱_{m,n})^rev` in the sense of
Mathlib's `Functor.CommShift` (Verdier): the isomorphisms `F(B{t}) ≅ F(B){t}` are natural in `B`
and compatible with `B{0} ≅ B`, `G{0} ≅ G` (`commShiftIso_zero`) and with
`B{a+b} ≅ B{a}{b}`, `G{a+b} ≅ G{a}{b}` (`commShiftIso_add`). -/
noncomputable instance Φgr_commShift : (Φgr τ).CommShift ℤ where
  commShiftIso := ΦgrCommShiftIso τ
  commShiftIso_zero :=
    Iso.ext (NatTrans.ext (funext fun _ => endGrΦ_hom_ext τ (fun _ _ _ => rfl)))
  commShiftIso_add _ _ :=
    Iso.ext (NatTrans.ext (funext fun _ => endGrΦ_hom_ext τ (fun _ _ _ => rfl)))

/-- The commutation isomorphisms of `Φgr_commShift` are the existing `Φgr_shiftIso`. -/
lemma Φgr_commShiftIso_app (t : ℤ) (B : Deg0 (Bcat k m)) :
    ((Φgr τ).commShiftIso t).app B = Φgr_shiftIso τ B.obj t :=
  ΦgrCommShiftIso_app τ t B

end Vmn

end CatSW

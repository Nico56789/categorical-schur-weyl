/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.TheoremGradedMain

/-!
# Theorem 7.2 for `𝒱_{m,n}`: `F` commutes with shifts

Paper, §7.1: "We shift functors by shifting their values. [...] tensoring on the right clearly
commutes with shifts."

* `shiftV t : Vcat k n m ⥤ Vcat k n m` is the grading shift `M ↦ M{t}` of `𝒱_{m,n}` (it acts on
  morphisms of all degrees, by the same linear maps).
* `SV τ t : StrEquivEnd (D τ)` is the shift functor `shiftV t` with its canonical strongly
  equivariant structure `E_i(M{t}) ≅ (E_i M){t}`.  We obtain it by transporting the strongly
  equivariant structure of `- ⊗_R R{t}` along the degree-`0` natural isomorphism
  `M ⊗_R R{t} ≅ M{t}` (`shiftIsoΦ`); it is graded (`SV_isGraded`) and we write `SVgr τ t` for
  it as an object of `End^gr_𝒜(𝒱_{m,n})`.
* For a graded strongly equivariant `G`, the shifted functor `G{t}` ("shifting its values") is
  `G ⊗ SVgr τ t`, whose underlying functor is `M ↦ G(M){t}` (`shift_tensor_G_obj`).
* `Bshift B t` is the shift `B{t}` in `𝓑`.
* **`Φgr_shiftIso`** (Theorem 7.2, "commuting with shifts"): `F(B{t}) ≅ F(B){t}` in
  `End^gr_𝒜(𝒱_{m,n})`, i.e. by a strongly equivariant natural isomorphism with degree-`0`
  components.
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

open GrBimod

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

/-! ### The shift functor of `𝒱_{m,n}` -/

omit [IsDomain k] in
/-- `𝒱_{m,n}` is closed under grading shifts. -/
lemma PV_shift {M : AA k n m ⟶ RR k m} (hM : PV k n m M) (t : ℤ) : PV k n m (M.shift t) :=
  fun μ => ((hM μ).shift t).of_iso (pieceShiftIso M t μ) (pieceShiftIso_hom_isHomogeneous M t μ)

variable (k n m) in
/-- The grading shift `M ↦ M{t}` of `𝒱_{m,n}`. -/
noncomputable def shiftV (t : ℤ) : Vcat k n m ⥤ Vcat k n m :=
  (PV k n m).lift ((PV k n m).ι ⋙ GrBimod.shiftFunctor (A := AA k n m) (B := RR k m) t)
    (fun M => PV_shift M.property t)

omit [IsDomain k] in
@[simp] lemma shiftV_obj_obj (t : ℤ) (M : Vcat k n m) : ((shiftV k n m t).obj M).obj = M.obj.shift t :=
  rfl

omit [IsDomain k] in
@[simp] lemma shiftV_map_hom (t : ℤ) {M N : Vcat k n m} (f : M ⟶ N) :
    ((shiftV k n m t).map f).hom = shiftMap f.hom t := rfl

instance (t : ℤ) : (shiftV k n m t).Additive where
  map_add {_ _ f g} := by
    apply ObjectProperty.hom_ext
    exact (GrBimod.shiftFunctor (A := AA k n m) (B := RR k m) t).map_add (f := f.hom) (g := g.hom)

instance (t : ℤ) : (shiftV k n m t).Linear k where
  map_smul f r := by
    apply ObjectProperty.hom_ext
    exact (GrBimod.shiftFunctor (A := AA k n m) (B := RR k m) t).map_smul r f.hom

omit [IsDomain k] in
/-- The shift functor preserves the degrees of homogeneous morphisms. -/
lemma shiftV_preservesDeg (t : ℤ) : PreservesDeg (shiftV k n m t) :=
  fun f _ hf => shiftMap_isHomogeneous (f := f.hom) hf t

variable (k m) in
/-- The shifted unit `R{t}` of `𝓑`. -/
noncomputable def unitShift (t : ℤ) : Bcat k m :=
  ⟨(𝟙 (RR k m) : RR k m ⟶ RR k m).shift t, IsSingSoergel.shift ((Pℬ k m).prop_unit) t⟩

omit [IsDomain k] in
/-- `M ⊗_R R{t} ≅ M{t}` (degree `0`). -/
noncomputable def tensorUnitShiftIso {A : GrAlg k} (M : A ⟶ RR k m) (t : ℤ) :
    M ≫ (𝟙 (RR k m) : RR k m ⟶ RR k m).shift t ≅ M.shift t :=
  tensorShiftRightIso M (𝟙 (RR k m)) t ≪≫ shiftIsoMap (Bicategory.rightUnitor M) t

omit [IsDomain k] in
lemma tensorUnitShiftIso_hom_isHomogeneous {A : GrAlg k} (M : A ⟶ RR k m) (t : ℤ) :
    (tensorUnitShiftIso M t).hom.IsHomogeneous 0 :=
  Iso.trans_hom_isHomogeneous₀ (tensorShiftRightIso_hom_isHomogeneous _ _ _)
    (shiftIsoMap_hom_isHomogeneous (GrAlg.rightUnitor_hom_isHomogeneous M) t)

omit [IsDomain k] in
lemma tensorUnitShiftIso_naturality {A : GrAlg k} {M N : A ⟶ RR k m} (f : M ⟶ N) (t : ℤ) :
    f ▷ ((𝟙 (RR k m) : RR k m ⟶ RR k m).shift t) ≫ (tensorUnitShiftIso N t).hom =
      (tensorUnitShiftIso M t).hom ≫ shiftMap f t := by
  refine GrBimod.tensor_hom_ext (fun x r => ?_)
  change N.ract r (f.toLin x) = f.toLin (M.ract r x)
  exact (f.map_ract r x).symm

variable (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- The natural isomorphism `M ⊗_R R{t} ≅ M{t}` between the underlying functor of `F(R{t})` and
the shift functor. -/
noncomputable def shiftIsoΦ (t : ℤ) : ((Φ τ).obj (unitShift k m t)).G ≅ shiftV k n m t :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (tensorUnitShiftIso M.obj t))
    fun f => ObjectProperty.hom_ext _ (tensorUnitShiftIso_naturality f.hom t)

lemma shiftIsoΦ_hom_app_isDeg (t : ℤ) (M : Vcat k n m) :
    IsDeg ((shiftIsoΦ τ t).hom.app M) 0 := by
  change (tensorUnitShiftIso M.obj t).hom.IsHomogeneous 0
  exact tensorUnitShiftIso_hom_isHomogeneous M.obj t

/-- **The shift functor of `𝒱_{m,n}` as a strongly equivariant functor**: `M ↦ M{t}`, with the
canonical isomorphisms `E_i(M{t}) ≅ (E_i M){t}` (transported from `- ⊗_R R{t}`). -/
noncomputable def SV (t : ℤ) : StrEquivEnd (D τ) :=
  ((Φ τ).obj (unitShift k m t)).transport (shiftV k n m t) (shiftIsoΦ τ t)

@[simp] lemma SV_G (t : ℤ) : (SV τ t).G = shiftV k n m t := rfl

/-- The shift functor is graded. -/
lemma SV_isGraded (t : ℤ) : (SV τ t).IsGraded :=
  StrEquivEnd.IsGraded.transport (D_isGradedDatum τ) (Φ_obj_isGraded τ _)
    (shiftV_preservesDeg t) _ (shiftIsoΦ_hom_app_isDeg τ t)

/-- The shift functor as an object of `End^gr_𝒜(𝒱_{m,n})`. -/
noncomputable def SVgr (t : ℤ) : EndGr (D τ) := ⟨⟨SV τ t, SV_isGraded τ t⟩⟩

open MonoidalCategory in
/-- Shifting a graded strongly equivariant functor `G` "by shifting its values" is `G ⊗ SVgr t`:
its underlying functor is `M ↦ G(M){t}`. -/
lemma shift_tensor_G_obj (t : ℤ) (G : EndGr (D τ)) (M : Vcat k n m) :
    (((G ⊗ SVgr τ t).obj.obj.G.obj M).obj) = (G.obj.obj.G.obj M).obj.shift t := rfl

/-- The isomorphism `F(R{t}) ≅ SV t` in `End^gr_𝒜(𝒱_{m,n})`. -/
noncomputable def ΦgrUnitShiftIso (t : ℤ) : (Φgr τ).obj ⟨unitShift k m t⟩ ≅ SVgr τ t :=
  WideSubcategory.isoMk ((gradedObj (D τ)).isoMk
      (((Φ τ).obj (unitShift k m t)).transportIso (shiftV k n m t) (shiftIsoΦ τ t)))
    (fun M => shiftIsoΦ_hom_app_isDeg τ t M)
    (fun M => HomGrading.isDeg_inv₀ ((shiftIsoΦ τ t).app M) (shiftIsoΦ_hom_app_isDeg τ t M))

/-! ### Shifts in `𝓑` -/

omit [IsDomain k] in
/-- The shift `B{t}` of `B ∈ 𝓑`. -/
noncomputable def Bshift (B : Bcat k m) (t : ℤ) : Bcat k m :=
  ⟨B.obj.shift t, IsSingSoergel.shift B.property t⟩

omit [IsDomain k] in
open MonoidalCategory in
/-- `B ⊗ R{t} ≅ B{t}` in `𝓑^gr`. -/
noncomputable def BshiftIso (B : Bcat k m) (t : ℤ) :
    (⟨B⟩ : Deg0 (Bcat k m)) ⊗ ⟨unitShift k m t⟩ ≅ ⟨Bshift B t⟩ :=
  WideSubcategory.isoMk (ObjectProperty.isoMk _ (tensorUnitShiftIso B.obj t))
    (tensorUnitShiftIso_hom_isHomogeneous B.obj t)
    (Iso.inv_isHomogeneous₀ (tensorUnitShiftIso B.obj t)
      (tensorUnitShiftIso_hom_isHomogeneous B.obj t))

open MonoidalCategory in
/-- **Theorem 7.2, "commuting with shifts"**: `F(B{t}) ≅ F(B){t}` in `End^gr_𝒜(𝒱_{m,n})^rev`,
where `F(B){t} = F(B) ⊗ SVgr t` is `F(B)` with values shifted by `t`. -/
noncomputable def Φgr_shiftIso (B : Bcat k m) (t : ℤ) :
    (Φgr τ).obj ⟨Bshift B t⟩ ≅ (Φgr τ).obj ⟨B⟩ ⊗ SVgr τ t :=
  (Φgr τ).mapIso (BshiftIso B t).symm ≪≫
    (Functor.Monoidal.μIso (Φgr τ) ⟨B⟩ ⟨unitShift k m t⟩).symm ≪≫
    whiskerLeftIso ((Φgr τ).obj ⟨B⟩) (ΦgrUnitShiftIso τ t)

end Vmn

end CatSW

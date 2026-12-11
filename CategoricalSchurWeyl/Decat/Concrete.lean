/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.EndGr
public import CategoricalSchurWeyl.Soergel.TheoremGradedShift

/-!
# Split Grothendieck groups of `𝓑_m`, `^J𝓑^∅` and `𝒱_{m,n}` (paper, Section 7)

Concrete instances of the abstract layer (`Decat/Graded.lean`, `Decat/EndGr.lean`).

* Gradings: `HomGrading (SBim k m J K)` (the paper's `^J𝓑^K`, `IsDeg f d` iff `f` is homogeneous
  of degree `d`); together with the existing ones on `Vcat k n m` (`𝒱_{m,n}`) and `Bcat k m`
  (`𝓑_m = ^∅𝓑^∅`) we provide `IsNegClosed`, `IsSMulClosed k`, `HasShift`
  (`M{t} = GrBimod.shift M t`, `(M{t})_j = M_{j+t}`, with `GrBimod.shiftIso`),
  `HasDeg0Biproducts` (finite direct sums `GrBimod.directSum` with degree-`0` structure maps),
  `MonoidalPreadditive (Bcat k m)`, and `(Φ τ).Additive`.
* Notation: `KB k m := K0 (Deg0 (Bcat k m))` (the paper's `[𝓑_m]`, an `𝒜`-algebra),
  `KSing k m J := K0 (Deg0 (SBim k m J ∅))` (`[^J𝓑^∅]`, an `𝒜`-module),
  `KV k n m := K0 (Deg0 (Vcat k n m))` (`[𝒱_{m,n}]`, an `𝒜`-module).
* Weight spaces: `𝒱_μ = ^{L(μ)}𝓑^∅` (paper, §5.1), with the functors
  `inflateV μ : SBim k m (L μ) ∅ ⥤ Vcat k n m` (placing a bimodule in weight `μ`) and
  `pieceV μ : Vcat k n m ⥤ SBim k m (L μ) ∅` (the weight piece `e_μ M`), and
  **`wtDecomp : KV k n m ≃ₗ[𝒜] ∀ μ, KSing k m (L μ)`**, the decomposition
  `[𝒱_{m,n}] = ⨁_μ [𝒱_μ]` of the paper (§7.1), with inverse `∑_μ [inflate μ]`
  (`wtDecomp_symm_apply`); every class is the sum of the classes of its weight pieces
  (`mkGr_eq_sum_pieces`, from `GrBimod.pieceIso`).
* `classR μ := [R_μ] ∈ [𝒱_{m,n}]` and `classRsing J := [R] ∈ [^J𝓑^∅]`, with
  `classR μ = [inflate μ] (classRsing (L μ))`.
* `Bs k m s` (the Bott–Samelson bimodule `R ⊗_{R^s} R`, as `BS(∅, {s}, ∅)`), `RJR k m J`
  (`R ⊗_{R^J} R`, as `BS(∅, J, ∅)` with the steps `R ⊗_{R^J} R^J ⊗_{R^J} R`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CatSW

universe u

open GrBimod HomGrading

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### Generic: finite direct sums in full subcategories of graded bimodules -/

section DirectSum

variable {A B : GrAlg k} (P : ObjectProperty (GrBimod A B))

/-- Closure of a property of graded bimodules under finite direct sums. -/
def ClosedDirectSum : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (N : J → GrBimod A B), (∀ j, P (N j)) → P (directSum N)

/-- The direct sum `⨁_j F_j` in a full subcategory of graded bimodules closed under finite direct
sums, as a bicone. -/
noncomputable def directSumBiconeFS (hP : ClosedDirectSum P) {J : Type} [Fintype J]
    [DecidableEq J] (F : J → P.FullSubcategory) : Bicone F where
  pt := ⟨directSum fun j => (F j).obj, hP _ fun j => (F j).property⟩
  π j := ObjectProperty.homMk (directSumπ (fun j => (F j).obj) j)
  ι j := ObjectProperty.homMk (directSumι (fun j => (F j).obj) j)
  ι_π j j' := by
    apply ObjectProperty.hom_ext
    have := (directSumBicone fun j => (F j).obj).ι_π j j'
    split_ifs at this ⊢ with h
    · subst h
      simp
    · exact this

lemma directSumBiconeFS_total (hP : ClosedDirectSum P) {J : Type} [Fintype J] [DecidableEq J]
    (F : J → P.FullSubcategory) :
    ∑ j, (directSumBiconeFS P hP F).π j ≫ (directSumBiconeFS P hP F).ι j =
      𝟙 (directSumBiconeFS P hP F).pt := by
  apply ObjectProperty.hom_ext
  have h := (P.ι).map_sum (fun j => (directSumBiconeFS P hP F).π j ≫
    (directSumBiconeFS P hP F).ι j) Finset.univ
  refine h.trans ?_
  exact directSum_total fun j => (F j).obj

/-- A full subcategory of graded bimodules closed under finite direct sums has, for every finite
family, a biproduct whose structure maps have degree `0`. -/
lemma exists_bicone_directSum (hP : ClosedDirectSum P) {J : Type} [Fintype J]
    (F : J → P.FullSubcategory) :
    ∃ c : Bicone F, (∀ j, (c.π j).hom.IsHomogeneous 0) ∧ (∀ j, (c.ι j).hom.IsHomogeneous 0) ∧
      ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt := by
  classical
  exact ⟨directSumBiconeFS P hP F, fun j => directSumπ_isHomogeneous _ j,
    fun j => directSumι_isHomogeneous _ j, directSumBiconeFS_total P hP F⟩

end DirectSum

/-! ### Gradings and structure on `^J𝓑^K` -/

section SBim

variable (J K : Set (Fin (m - 1)))

/-- The grading on morphisms of `^J𝓑^K`: `f` has degree `d` iff the underlying bimodule map is
homogeneous of degree `d`. -/
noncomputable instance instHomGradingSBim : HomGrading (SBim k m J K) where
  IsDeg f d := f.hom.IsHomogeneous d
  isDeg_id M := Hom.isHomogeneous_id M.obj
  isDeg_comp hf hg := Hom.IsHomogeneous.comp hf hg
  isDeg_zero d := Hom.isHomogeneous_zero d
  isDeg_add {M N f g d} hf hg := by
    change ((IsSingSoergel k m J K).ι.map (f + g)).IsHomogeneous d
    rw [Functor.map_add]
    exact hf.add hg
  isDeg_inv e d h := GrBimod.Iso.inv_isHomogeneous ((IsSingSoergel k m J K).ι.mapIso e) h

lemma isDeg_SBim_iff {M N : SBim k m J K} (f : M ⟶ N) (d : ℤ) :
    IsDeg f d ↔ f.hom.IsHomogeneous d := Iff.rfl

instance : IsNegClosed (SBim k m J K) where
  isDeg_neg hf := Hom.IsHomogeneous.neg hf

instance : IsSMulClosed k (SBim k m J K) where
  isDeg_smul c hf := Hom.IsHomogeneous.smul c hf

/-- Grading shifts in `^J𝓑^K`. -/
noncomputable instance : HasShift (SBim k m J K) where
  shift M t := ⟨M.obj.shift t, M.property.shift t⟩
  shiftIso M t := ObjectProperty.isoMk _ (M.obj.shiftIso t)
  isDeg_shiftIso M t := M.obj.shiftIso_hom_isHomogeneous t

instance : HasDeg0Biproducts (SBim k m J K) where
  exists_bicone F := exists_bicone_directSum _ (fun _ h => IsSingSoergel.directSum h) F

end SBim

/-! ### `𝓑_m` -/

namespace Vmn

/-- Degrees of morphisms of `𝓑` are preserved by negation. -/
instance : IsNegClosed (Bcat k m) where
  isDeg_neg hf := Hom.IsHomogeneous.neg hf

/-- Degrees of morphisms of `𝓑` are preserved by scalar multiplication. -/
instance : IsSMulClosed k (Bcat k m) where
  isDeg_smul c hf := Hom.IsHomogeneous.smul c hf

/-- Grading shifts in `𝓑` (`Bshift`). -/
noncomputable instance : HasShift (Bcat k m) where
  shift B t := Bshift B t
  shiftIso B t := ObjectProperty.isoMk _ (B.obj.shiftIso t)
  isDeg_shiftIso B t := B.obj.shiftIso_hom_isHomogeneous t

instance : HasDeg0Biproducts (Bcat k m) where
  exists_bicone F := exists_bicone_directSum _ (fun _ h => IsSingSoergel.directSum h) F

lemma grAlg_whiskerLeft_zero {a b c : GrAlg k} (f : a ⟶ b) (g h : b ⟶ c) :
    Bicategory.whiskerLeft f (0 : g ⟶ h) = 0 := by
  have := PreadditiveBicategory.whiskerLeft_add f (0 : g ⟶ h) 0
  rw [add_zero] at this
  simpa using this

lemma grAlg_zero_whiskerRight {a b c : GrAlg k} (f g : a ⟶ b) (h : b ⟶ c) :
    Bicategory.whiskerRight (0 : f ⟶ g) h = 0 := by
  have := PreadditiveBicategory.add_whiskerRight (0 : f ⟶ g) 0 h
  rw [add_zero] at this
  simpa using this

/-- `𝓑` is monoidal preadditive (the tensor product of bimodules is biadditive). -/
instance : MonoidalPreadditive (Bcat k m) where
  whiskerLeft_zero := ObjectProperty.hom_ext _ (grAlg_whiskerLeft_zero _ _ _)
  zero_whiskerRight := ObjectProperty.hom_ext _ (grAlg_zero_whiskerRight _ _ _)
  whiskerLeft_add f g := ObjectProperty.hom_ext _
    (PreadditiveBicategory.whiskerLeft_add (𝔖 := GrAlg k) _ f.hom g.hom)
  add_whiskerRight f g := ObjectProperty.hom_ext _
    (PreadditiveBicategory.add_whiskerRight (𝔖 := GrAlg k) f.hom g.hom _)

variable (k m) in
/-- The paper's `[𝓑_m] = K_0^{split}(𝓑_m^{gr})`, an `𝒜`-algebra. -/
abbrev KB := K0 (Deg0 (Bcat k m))

noncomputable example : Algebra (LaurentPolynomial ℤ) (KB k m) := inferInstance

variable (k m) in
/-- The paper's `[^J𝓑^∅] = K_0^{split}((^J𝓑^∅)^{gr})`, an `𝒜`-module. -/
abbrev KSing (J : Set (Fin (m - 1))) := K0 (Deg0 (SBim k m J ∅))

/-! ### `𝒱_{m,n}` -/

/-- Degrees of morphisms of `𝒱_{m,n}` are preserved by negation. -/
instance : IsNegClosed (Vcat k n m) where
  isDeg_neg hf := Hom.IsHomogeneous.neg hf

/-- Degrees of morphisms of `𝒱_{m,n}` are preserved by scalar multiplication. -/
instance : IsSMulClosed k (Vcat k n m) where
  isDeg_smul c hf := Hom.IsHomogeneous.smul c hf

/-- Grading shifts in `𝒱_{m,n}`. -/
noncomputable instance : HasShift (Vcat k n m) where
  shift M t := ⟨M.obj.shift t, PV_shift M.property t⟩
  shiftIso M t := ObjectProperty.isoMk _ (M.obj.shiftIso t)
  isDeg_shiftIso M t := M.obj.shiftIso_hom_isHomogeneous t

/-- `𝒱_{m,n}` is closed under finite direct sums. -/
lemma PV_directSum {J : Type} [Fintype J] [DecidableEq J] (N : J → (AA k n m ⟶ RR k m))
    (h : ∀ j, PV k n m (N j)) : PV k n m (directSum N) := fun μ =>
  IsSingSoergel.of_iso (IsSingSoergel.directSum fun j => h j μ) (pieceDirectSumIso N μ)
    (pieceDirectSumIso_hom_isHomogeneous N μ)

instance : HasDeg0Biproducts (Vcat k n m) where
  exists_bicone F := exists_bicone_directSum _ (fun N h => PV_directSum N h) F

variable (k n m) in
/-- The paper's `[𝒱_{m,n}] = K_0^{split}(𝒱_{m,n}^{gr})`, an `𝒜`-module. -/
abbrev KV := K0 (Deg0 (Vcat k n m))

/-! ### Weight spaces: `[𝒱_{m,n}] = ⨁_μ [𝒱_μ]`, `𝒱_μ = ^{L(μ)}𝓑^∅` -/

variable (k n m) in
/-- Placing a singular Soergel bimodule `N ∈ ^{L(μ)}𝓑^∅` in weight `μ`: `N ↦ inflate μ N`. -/
noncomputable def inflateV (μ : WeakComp n m) : SBim k m (WeakComp.L μ) ∅ ⥤ Vcat k n m :=
  (PV k n m).lift ((IsSingSoergel k m (WeakComp.L μ) ∅).ι ⋙
    inflateFunctor (fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) (RR k m) μ)
    (fun N => PV.inflate N.property)

variable (k n m) in
/-- The weight piece `M ↦ e_μ M ∈ ^{L(μ)}𝓑^∅` of an object of `𝒱_{m,n}`. -/
noncomputable def pieceV (μ : WeakComp n m) : Vcat k n m ⥤ SBim k m (WeakComp.L μ) ∅ :=
  (IsSingSoergel k m (WeakComp.L μ) ∅).lift ((PV k n m).ι ⋙
    pieceFunctor (fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) (RR k m) μ)
    (fun M => M.property μ)

instance (μ : WeakComp n m) : (inflateV k n m μ).Additive where
  map_add := rfl

instance (μ : WeakComp n m) : (pieceV k n m μ).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _ (pieceMap_add f.hom g.hom)

lemma inflateV_deg (μ : WeakComp n m) {X Y : SBim k m (WeakComp.L μ) ∅} (f : X ⟶ Y) (d : ℤ)
    (hf : IsDeg f d) : IsDeg ((inflateV k n m μ).map f) d :=
  restrictMap_isHomogeneous _ _ hf

lemma pieceV_deg (μ : WeakComp n m) {X Y : Vcat k n m} (f : X ⟶ Y) (d : ℤ)
    (hf : IsDeg f d) : IsDeg ((pieceV k n m μ).map f) d :=
  pieceMap_isHomogeneous hf

namespace K0

/-- `[𝒱_μ] → [𝒱_{m,n}]`, induced by `inflate μ` (`𝒜`-linear). -/
noncomputable def wtIncl (μ : WeakComp n m) :
    KSing k m (WeakComp.L μ) →ₗ[LaurentPolynomial ℤ] KV k n m :=
  K0.mapGrₗ (inflateV k n m μ) (inflateV_deg μ)

/-- `[𝒱_{m,n}] → [𝒱_μ]`, induced by the weight piece `e_μ` (`𝒜`-linear). -/
noncomputable def wtProj (μ : WeakComp n m) :
    KV k n m →ₗ[LaurentPolynomial ℤ] KSing k m (WeakComp.L μ) :=
  K0.mapGrₗ (pieceV k n m μ) (pieceV_deg μ)

@[simp] lemma wtIncl_mkGr (μ : WeakComp n m) (N : SBim k m (WeakComp.L μ) ∅) :
    wtIncl μ (K0.mkGr N) = K0.mkGr ((inflateV k n m μ).obj N) :=
  K0.mapGrₗ_mkGr _ _ _

@[simp] lemma wtProj_mkGr (μ : WeakComp n m) (M : Vcat k n m) :
    wtProj μ (K0.mkGr M) = K0.mkGr ((pieceV k n m μ).obj M) :=
  K0.mapGrₗ_mkGr _ _ _

lemma isZero_of_isZero_obj {J K : Set (Fin (m - 1))} {X : SBim k m J K} (h : IsZero X.obj) :
    IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (ObjectProperty.hom_ext _ (h.eq_of_src _ _))

lemma wtProj_wtIncl_self (μ : WeakComp n m) (x : KSing k m (WeakComp.L μ)) :
    wtProj μ (wtIncl μ x) = x := by
  induction x using K0.induction_on_gr with
  | zero => simp
  | neg x h => simp [h]
  | add x y hx hy => simp [hx, hy]
  | mk N =>
    rw [wtIncl_mkGr, wtProj_mkGr]
    exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (pieceInflateIso
      (A := fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) (i := μ) N.obj))
      (pieceInflateIso_hom_isHomogeneous (A := fun ν : WeakComp n m => Rinv k m (WeakComp.L ν))
        (i := μ) N.obj)

lemma wtProj_wtIncl_ne {μ ν : WeakComp n m} (h : ν ≠ μ) (x : KSing k m (WeakComp.L μ)) :
    wtProj ν (wtIncl μ x) = 0 := by
  induction x using K0.induction_on_gr with
  | zero => simp
  | neg x h => simp [h]
  | add x y hx hy => simp [hx, hy]
  | mk N =>
    rw [wtIncl_mkGr, wtProj_mkGr]
    exact K0.mkGr_of_isZero (isZero_of_isZero_obj
      (isZero_piece_inflate (A := fun ν : WeakComp n m => Rinv k m (WeakComp.L ν)) (i := μ)
        N.obj h))

/-- **Weight decomposition of classes** (paper, §7.1: `[𝒱_{m,n}] = ⨁_μ [𝒱_μ]`): every object is
the direct sum of its weight pieces, with degree-`0` structure maps (`GrBimod.pieceIso`). -/
lemma mkGr_eq_sum_pieces (M : Vcat k n m) :
    K0.mkGr M = ∑ μ, wtIncl μ (wtProj μ (K0.mkGr M)) := by
  classical
  simp only [wtProj_mkGr, wtIncl_mkGr]
  let Z : WeakComp n m → Vcat k n m := fun μ => (inflateV k n m μ).obj ((pieceV k n m μ).obj M)
  let c : Bicone Z := directSumBiconeFS (PV k n m) (fun N h => PV_directSum N h) Z
  rw [← K0.mkGr_pt_of_bicone (C := Vcat k n m) c (fun j => directSumπ_isHomogeneous _ j)
    (fun j => directSumι_isHomogeneous _ j)
    (directSumBiconeFS_total (PV k n m) (fun N h => PV_directSum N h) Z)]
  exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (pieceIso M.obj))
    (pieceIso_hom_isHomogeneous M.obj)

lemma sum_wtIncl_wtProj (x : KV k n m) : ∑ μ, wtIncl μ (wtProj μ x) = x := by
  induction x using K0.induction_on_gr with
  | zero => simp
  | neg x h => simp [Finset.sum_neg_distrib, h]
  | add x y hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | mk M => exact (mkGr_eq_sum_pieces M).symm

/-- **`[𝒱_{m,n}] ≅ ⨁_μ [𝒱_μ]`** as `𝒜`-modules, `𝒱_μ = ^{L(μ)}𝓑^∅` (paper, §7.1). -/
noncomputable def wtDecomp : KV k n m ≃ₗ[LaurentPolynomial ℤ] ∀ μ : WeakComp n m,
    KSing k m (WeakComp.L μ) where
  toFun x μ := wtProj μ x
  map_add' x y := by ext μ; simp
  map_smul' a x := by ext μ; simp
  invFun y := ∑ μ, wtIncl μ (y μ)
  left_inv x := sum_wtIncl_wtProj x
  right_inv y := by
    classical
    ext ν
    simp only [map_sum]
    rw [Finset.sum_eq_single ν (fun μ _ h => wtProj_wtIncl_ne (Ne.symm h) _) (by simp),
      wtProj_wtIncl_self]

lemma wtDecomp_symm_apply (y : ∀ μ : WeakComp n m, KSing k m (WeakComp.L μ)) :
    wtDecomp.symm y = ∑ μ, wtIncl μ (y μ) := rfl

end K0

/-! ### Distinguished classes -/

variable (k m) in
/-- The object `R ∈ ^J𝓑^∅` (the ring `R` as an `(R^J, R)`-bimodule, no shift). -/
noncomputable def Rsing (J : Set (Fin (m - 1))) : SBim k m J ∅ :=
  ⟨stepBimod k m J ∅, isSingSoergel_stepBimod_of_subset (Set.empty_subset J)⟩

/-- `[R] ∈ [^J𝓑^∅]`. -/
noncomputable abbrev classRsing (J : Set (Fin (m - 1))) : KSing k m J := K0.mkGr (Rsing k m J)

variable (n) in
/-- `[R_μ] ∈ [𝒱_{m,n}]` (Notation 6.5: `R` viewed as an object of `𝒱_μ`, without shift). -/
noncomputable abbrev classR (μ : WeakComp n m) : KV k n m :=
  K0.mkGr (⟨Rmu k μ, PV_Rmu μ⟩ : Vcat k n m)

lemma classR_eq (μ : WeakComp n m) :
    classR n μ = K0.wtIncl μ (classRsing (k := k) (WeakComp.L μ)) := by
  rw [K0.wtIncl_mkGr]; rfl

/-! ### The right action of `[𝓑]` on `[^J𝓑^∅]` -/

section RightActSing

variable (J : Set (Fin (m - 1)))

variable (k m) in
/-- `- ⊗_R B : ^J𝓑^∅ ⥤ ^J𝓑^∅`, `M ↦ M ⊗_R B`. -/
@[simps]
noncomputable def tensorRightSing (B : Bcat k m) : SBim k m J ∅ ⥤ SBim k m J ∅ where
  obj M := ⟨M.obj ≫ B.obj, M.property.comp B.property⟩
  map f := ObjectProperty.homMk (Bicategory.whiskerRight f.hom B.obj)
  map_id M := ObjectProperty.hom_ext _ (Bicategory.id_whiskerRight M.obj B.obj)
  map_comp f g := ObjectProperty.hom_ext _ (Bicategory.comp_whiskerRight f.hom g.hom B.obj)

instance (B : Bcat k m) : (tensorRightSing k m J B).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    (PreadditiveBicategory.add_whiskerRight (𝔖 := GrAlg k) f.hom g.hom B.obj)

lemma tensorRightSing_deg (B : Bcat k m) {X Y : SBim k m J ∅} (f : X ⟶ Y) (d : ℤ)
    (hf : IsDeg f d) : IsDeg ((tensorRightSing k m J B).map f) d :=
  GrAlg.whiskerRight_isHomogeneous (f := f.hom) hf B.obj

variable (k m) in
/-- `M ⊗_R - : 𝓑^gr ⥤ (^J𝓑^∅)^gr`, `B ↦ M ⊗_R B`. -/
@[simps]
noncomputable def tensorLeftSing (M : SBim k m J ∅) : Deg0 (Bcat k m) ⥤ Deg0 (SBim k m J ∅) where
  obj B := ⟨⟨M.obj ≫ B.obj.obj, M.property.comp B.obj.property⟩⟩
  map f := ⟨ObjectProperty.homMk (Bicategory.whiskerLeft M.obj f.hom.hom),
    GrAlg.whiskerLeft_isHomogeneous M.obj f.property⟩
  map_id B := WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _
    (Bicategory.whiskerLeft_id M.obj B.obj.obj))
  map_comp f g := WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _
    (Bicategory.whiskerLeft_comp M.obj f.hom.hom g.hom.hom))

instance (M : SBim k m J ∅) : (tensorLeftSing k m J M).Additive where
  map_add {_ _ f g} := WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _
    (PreadditiveBicategory.whiskerLeft_add (𝔖 := GrAlg k) M.obj f.hom.hom g.hom.hom))

namespace K0

/-- `[M] ↦ [M ⊗_R B]` on `[^J𝓑^∅]`. -/
noncomputable def actSingObj (B : Bcat k m) : KSing k m J →+ KSing k m J :=
  K0.mapGr (tensorRightSing k m J B) (fun f => tensorRightSing_deg J B f 0)

@[simp] lemma actSingObj_mkGr (B : Bcat k m) (M : SBim k m J ∅) :
    actSingObj J B (K0.mkGr M) = K0.mkGr ((tensorRightSing k m J B).obj M) :=
  K0.mapGr_mkGr _ (fun f => tensorRightSing_deg J B f 0) M

lemma actSingObj_iso {B B' : Deg0 (Bcat k m)} (e : B ≅ B') :
    actSingObj J B.obj = actSingObj J B'.obj :=
  K0.hom_ext_gr fun M => by
    rw [actSingObj_mkGr, actSingObj_mkGr]
    exact K0.mk_eq_of_iso ((tensorLeftSing k m J M).mapIso e)

lemma actSingObj_bil {B B' : Deg0 (Bcat k m)} (c : BinaryBicone B B') (hc : c.IsBilimit) :
    actSingObj J c.pt.obj = actSingObj J B.obj + actSingObj J B'.obj :=
  K0.hom_ext_gr fun M => by
    rw [AddMonoidHom.add_apply, actSingObj_mkGr, actSingObj_mkGr, actSingObj_mkGr]
    exact K0.mk_map_pt_of_isBilimit (tensorLeftSing k m J M) c hc

/-- **The right action of `[𝓑]` on `[^J𝓑^∅]`**: `[M]·[B] = [M ⊗_R B]` (biadditive). -/
noncomputable def rightActSing : KB k m →+ KSing k m J →+ KSing k m J :=
  K0.lift (fun B => actSingObj J B.obj) (actSingObj_iso J) (actSingObj_bil J)

lemma rightActSing_mk (B : Deg0 (Bcat k m)) :
    rightActSing J (K0.mk B) = actSingObj J B.obj := K0.lift_mk _ _ _ _

@[simp] lemma rightActSing_mkGr_mkGr (B : Bcat k m) (M : SBim k m J ∅) :
    rightActSing J (K0.mkGr B) (K0.mkGr M) = K0.mkGr ((tensorRightSing k m J B).obj M) := by
  rw [rightActSing_mk]
  exact actSingObj_mkGr J B M

lemma rightActSing_one (x : KSing k m J) : rightActSing J 1 x = x := by
  induction x using K0.induction_on_gr with
  | zero => simp
  | neg x h => simp only [map_neg, h]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mk M =>
    rw [K0.one_eq_mkGr, rightActSing_mkGr_mkGr]
    exact K0.mkGr_eq_of_iso (ObjectProperty.isoMk _ (Bicategory.rightUnitor M.obj))
      (GrAlg.rightUnitor_hom_isHomogeneous M.obj)

lemma rightActSing_mul (b b' : KB k m) (x : KSing k m J) :
    rightActSing J (b * b') x = rightActSing J b' (rightActSing J b x) := by
  induction b using K0.induction_on_gr with
  | zero => simp
  | neg b h => simp only [neg_mul, map_neg, AddMonoidHom.neg_apply, h]
  | add b b₁ h h₁ => simp only [add_mul, map_add, AddMonoidHom.add_apply, h, h₁]
  | mk B =>
    induction b' using K0.induction_on_gr with
    | zero => simp
    | neg b' h => simp only [mul_neg, map_neg, AddMonoidHom.neg_apply, h]
    | add b' b₁ h h₁ => simp only [mul_add, map_add, AddMonoidHom.add_apply, h, h₁]
    | mk B' =>
      induction x using K0.induction_on_gr with
      | zero => simp
      | neg x h => simp only [map_neg, h]
      | add x y hx hy => simp only [map_add, hx, hy]
      | mk M =>
        rw [K0.mkGr_mul_mkGr, rightActSing_mkGr_mkGr, rightActSing_mkGr_mkGr,
          rightActSing_mkGr_mkGr]
        exact K0.mkGr_eq_of_iso
          (ObjectProperty.isoMk _ (Bicategory.associator M.obj B.obj B'.obj).symm)
          (GrAlg.associator_inv_isHomogeneous M.obj B.obj B'.obj)

/-- The right action commutes with shifts (it is `𝒜`-linear in `x`). -/
lemma rightActSing_shiftHom (b : KB k m) (t : ℤ) (x : KSing k m J) :
    rightActSing J b (K0.shiftHom t x) = K0.shiftHom t (rightActSing J b x) := by
  induction b using K0.induction_on_gr with
  | zero => simp
  | neg b h => simp [h]
  | add b b₁ h h₁ => simp [h, h₁]
  | mk B =>
    rw [rightActSing_mk]
    exact K0.mapGr_shiftHom (tensorRightSing k m J B) (tensorRightSing_deg J B) t x

/-- `[^J𝓑^∅]` as a module over `[𝓑]ᵐᵒᵖ` (i.e. a right `[𝓑]`-module). -/
noncomputable def rightActSingRingHom : (KB k m)ᵐᵒᵖ →+* Module.End ℤ (KSing k m J) where
  toFun b := (rightActSing J b.unop).toIntLinearMap
  map_one' := by ext x; simp [rightActSing_one]
  map_mul' b b' := by ext x; simp [rightActSing_mul]
  map_zero' := by ext x; simp
  map_add' b b' := by ext x; simp

end K0

end RightActSing

/-! ### `Φ τ` is additive -/

section PhiAdditive

variable [IsDomain k]
  (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

/-- `B ↦ - ⊗_R B` is additive: `M ⊗ (f + g) = M ⊗ f + M ⊗ g`. -/
instance Φ_additive : (Φ τ).Additive where
  map_add {_ _ f g} := StrEquivEnd.hom_ext (by
    ext M
    exact PreadditiveBicategory.whiskerLeft_add (𝔖 := GrAlg k) M.obj f.hom g.hom)

end PhiAdditive

end Vmn

end CatSW

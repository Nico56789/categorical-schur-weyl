/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.Concrete

/-!
# `𝒱_{m,n}` is the direct sum `⨁_{μ ∈ WC_{n+1}(m)} ^{L(μ)}𝓑^∅`

Paper, §5.1 (main.tex l. 1866–1872):
`𝒱_{m,n} := ⨁_{μ ∈ WC_{n+1}(m)} ^{L(μ)}𝓑^∅`.

The project models `𝒱_{m,n}` as *one* category `Vcat k n m` of graded
`(AA, R)`-bimodules, `AA = ∏_μ R^{L(μ)}`, all of whose weight pieces `e_μ M` are singular
Soergel bimodules (`Vmn.PV`); weights are object properties (`(D τ).wt lam = wtZ k m lam`).
This file packages the comparison with the paper's direct sum, the product (= direct sum: the
index set is finite) of the additive categories `^{L(μ)}𝓑^∅ = SBim k m (L μ) ∅`:

* a `k`-linear structure on a product of `k`-linear categories (componentwise operations;
  Mathlib has the product category `∀ i, C i` but not its preadditive structure):
  `CatSW.piPreadditive`, `CatSW.piLinear`;
* `Vmn.piecesV : Vcat k n m ⥤ ∀ μ, SBim k m (L μ) ∅`, `M ↦ (e_μ M)_μ`;
* `Vmn.sumInflateV : (∀ μ, SBim k m (L μ) ∅) ⥤ Vcat k n m`, `(N_μ)_μ ↦ ⨁_μ inflate_μ N_μ`;
* **`Vmn.vcatEquivPi : Vcat k n m ≌ ∀ μ, SBim k m (L μ) ∅`** with these functors, unit the weight
  decomposition `M ≅ ⨁_μ inflate_μ (e_μ M)` (`GrBimod.pieceIso`) and counit
  `e_μ (⨁_ν inflate_ν N_ν) ≅ N_μ`; all structure maps have degree `0`;
* both functors are additive and `k`-linear (`piecesV_linear`, `sumInflateV_linear`);
* degrees: `f` has degree `d` iff all its weight pieces have degree `d`
  (`isDeg_iff_pieces`), and `sumInflateV` preserves degrees (`sumInflateV_isDeg`), so the
  equivalence restricts to the graded (degree-`0`) categories: **`Vmn.deg0VcatEquivPi :
  Deg0 (Vcat k n m) ≌ ∀ μ, Deg0 (SBim k m (L μ) ∅)`**;
* weights: `M` has weight `ofComp μ` (`(D τ).wt`) iff the family `piecesV M` is supported at
  `μ` (`wt_ofComp_iff_supported`); objects of weights outside `ofComp '' WC_{n+1}(m)` are zero
  (`D_hzero`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits GrBimod HomGrading

universe u v w

/-! ### Products of preadditive / linear categories -/

section Pi

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- A product of preadditive categories is preadditive (componentwise operations). For a finite
index set this is the direct sum of the additive categories `C i`. -/
instance piPreadditive [∀ i, Preadditive (C i)] : Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add _ _ _ _ _ _

@[simp] lemma pi_add_apply [∀ i, Preadditive (C i)] {X Y : ∀ i, C i} (f g : X ⟶ Y) (i : I) :
    (f + g) i = f i + g i := rfl

@[simp] lemma pi_zero_apply [∀ i, Preadditive (C i)] {X Y : ∀ i, C i} (i : I) :
    (0 : X ⟶ Y) i = 0 := rfl

/-- A product of `k`-linear categories is `k`-linear (componentwise operations). -/
instance piLinear (k : Type*) [Semiring k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] :
    Linear k (∀ i, C i) where
  homModule X Y := inferInstanceAs (Module k (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ _ _ _ := funext fun _ => Linear.smul_comp _ _ _ _ _ _
  comp_smul _ _ _ _ _ _ := funext fun _ => Linear.comp_smul _ _ _ _ _ _

@[simp] lemma pi_smul_apply (k : Type*) [Semiring k] [∀ i, Preadditive (C i)]
    [∀ i, Linear k (C i)] {X Y : ∀ i, C i} (c : k) (f : X ⟶ Y) (i : I) :
    (c • f) i = c • f i := rfl

end Pi

/-! ### Generic: `e_μ (⨁_ν inflate_ν N_ν) ≅ N_μ` -/

namespace GrBimod

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → GrAlg k}
  {B : GrAlg k}

section PieceSum

variable (N : ∀ i, GrBimod (A i) B) (μ : ι)

/-- The family `ν ↦ inflate_ν N_ν`. -/
noncomputable abbrev inflFam : ι → GrBimod (GrAlg.pi A) B := fun ν => inflate A ν (N ν)

lemma pieceVal_inflFam_ne (x : piece (directSum (inflFam N)) μ) {ν : ι} (h : ν ≠ μ) :
    (pieceVal x : ∀ ν, inflate A ν (N ν)) ν = 0 := by
  have hx := congrFun (pieceVal_eq_lact_idem x) ν
  rw [← hx]
  show (N ν).lact (GrAlg.pi.idem A μ ν) _ = 0
  rw [GrAlg.pi.idem_apply_ne h, map_zero]; rfl

/-- (Auxiliary) `e_μ (⨁_ν inflate_ν N_ν) → N_μ`, `x ↦ x_μ`. -/
noncomputable def pieceInflSumₗ : piece (directSum (inflFam N)) μ →ₗ[k] N μ :=
  (LinearMap.proj (R := k) (φ := fun ν => inflate A ν (N ν)) μ) ∘ₗ pieceVal

/-- (Auxiliary) `N_μ → e_μ (⨁_ν inflate_ν N_ν)`, `y ↦ e_μ (single μ y)`. -/
noncomputable def pieceInflSumInvₗ : N μ →ₗ[k] piece (directSum (inflFam N)) μ :=
  pieceProj (directSum (inflFam N)) μ ∘ₗ LinearMap.single k (fun ν => inflate A ν (N ν)) μ

@[simp] lemma pieceInflSumₗ_apply (x : piece (directSum (inflFam N)) μ) :
    pieceInflSumₗ N μ x = (pieceVal x : ∀ ν, inflate A ν (N ν)) μ := rfl

/-- **`e_μ (⨁_ν inflate_ν N_ν) ≅ N_μ`** (degree `0`). -/
noncomputable def pieceInflSumIso : piece (directSum (inflFam N)) μ ≅ N μ :=
  isoMk₀ (pieceInflSumₗ N μ) (pieceInflSumInvₗ N μ)
    (LinearMap.ext fun x => piece_ext (funext fun ν => by
      show (N ν).lact (GrAlg.pi.idem A μ ν)
          ((Pi.single μ ((pieceVal x : ∀ ν, inflate A ν (N ν)) μ) : ∀ ν, inflate A ν (N ν)) ν) =
        (pieceVal x : ∀ ν, inflate A ν (N ν)) ν
      by_cases h : ν = μ
      · subst h
        erw [Pi.single_eq_same, GrAlg.pi.idem_apply_self, map_one]; rfl
      · erw [Pi.single_eq_of_ne h, LinearMap.map_zero, pieceVal_inflFam_ne N μ x h]; rfl))
    (LinearMap.ext fun y => by
      show (N μ).lact (GrAlg.pi.idem A μ μ)
        ((Pi.single μ y : ∀ ν, inflate A ν (N ν)) μ) = y
      erw [Pi.single_eq_same, GrAlg.pi.idem_apply_self, map_one]; rfl)
    ⟨fun b x => by
      show (N μ).lact (GrAlg.pi.single A μ b μ) ((pieceVal x : ∀ ν, inflate A ν (N ν)) μ) = _
      rw [GrAlg.pi.single_apply_self]; rfl,
     fun b x => rfl⟩
    (fun d x hx => by
      rw [add_zero]
      exact (mem_directSum_deg _).1 hx μ)

@[simp] lemma pieceInflSumIso_hom_toLin_apply (x : piece (directSum (inflFam N)) μ) :
    (pieceInflSumIso N μ).hom.toLin x = (pieceVal x : ∀ ν, inflate A ν (N ν)) μ := rfl

lemma pieceInflSumIso_hom_isHomogeneous : (pieceInflSumIso N μ).hom.IsHomogeneous 0 :=
  isoMk₀_hom_isHomogeneous _ _ _ _ _ _

lemma pieceInflSumIso_inv_isHomogeneous : (pieceInflSumIso N μ).inv.IsHomogeneous 0 :=
  Iso.inv_isHomogeneous₀ _ (pieceInflSumIso_hom_isHomogeneous N μ)

/-- Naturality of `pieceInflSumIso` in the family `N`. -/
lemma pieceInflSumIso_naturality {N' : ∀ i, GrBimod (A i) B} (f : ∀ i, N i ⟶ N' i) :
    pieceMap (directSumMap fun ν => inflateMap (f ν)) μ ≫ (pieceInflSumIso N' μ).hom =
      (pieceInflSumIso N μ).hom ≫ f μ :=
  hom_ext_apply fun x => by
    simp only [comp_toLin, LinearMap.comp_apply, pieceInflSumIso_hom_toLin_apply,
      pieceVal_pieceMap, directSumMap_toLin_apply, inflateMap_toLin]
    rfl

end PieceSum

lemma directSumMap_add {C : GrAlg k} {M N : ι → GrBimod C B} (f g : ∀ j, M j ⟶ N j) :
    directSumMap (fun j => f j + g j) = directSumMap f + directSumMap g := by
  simp only [directSumMap, Preadditive.add_comp, Preadditive.comp_add, Finset.sum_add_distrib]

lemma directSumMap_smul {C : GrAlg k} {M N : ι → GrBimod C B} (c : k) (f : ∀ j, M j ⟶ N j) :
    directSumMap (fun j => c • f j) = c • directSumMap f := by
  simp only [directSumMap, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum]

/-- Naturality of the weight decomposition `pieceIso M : M ≅ ⨁_μ inflate_μ (e_μ M)`. -/
lemma pieceIso_naturality {M M' : GrBimod (GrAlg.pi A) B} (f : M ⟶ M') :
    f ≫ (pieceIso M').hom =
      (pieceIso M).hom ≫ directSumMap (fun ν => inflateMap (pieceMap f ν)) :=
  hom_ext_apply fun x => funext fun ν => piece_ext (by
    have h1 : pieceVal ((pieceMap f ν).toLin ((pieceEquiv M x : ∀ j, piece M j) ν)) =
        f.toLin (pieceVal ((pieceEquiv M x : ∀ j, piece M j) ν)) := pieceVal_pieceMap _ _
    simp only [comp_toLin, LinearMap.comp_apply, directSumMap_toLin_apply, pieceIso_hom_toLin,
      inflateMap_toLin]
    erw [h1, pieceEquiv_apply, pieceEquiv_apply]
    exact (Hom.map_lact f _ x).symm)

end GrBimod

namespace Vmn

open WeakComp

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The family of rings `μ ↦ R^{L(μ)}` (so that `AA k n m = GrAlg.pi (AF n m)`). -/
noncomputable abbrev AF (n m : ℕ) : WeakComp n m → GrAlg k := fun ν => Rinv k m (L ν)

/-- The paper's direct sum `⨁_{μ ∈ WC_{n+1}(m)} ^{L(μ)}𝓑^∅`, as the product category (finite
index set). -/
abbrev PiSBim (k : Type u) [CommRing k] (n m : ℕ) : Type (u + 1) :=
  ∀ μ : WeakComp n m, SBim k m (L μ) ∅

variable (k n m) in
/-- `M ↦ (e_μ M)_μ`. -/
noncomputable def piecesV : Vcat k n m ⥤ PiSBim k n m :=
  Functor.pi' fun μ => pieceV k n m μ

@[simp] lemma piecesV_obj_obj (M : Vcat k n m) (μ : WeakComp n m) :
    ((piecesV k n m).obj M μ).obj = piece M.obj μ := rfl

@[simp] lemma piecesV_map_hom {M M' : Vcat k n m} (f : M ⟶ M') (μ : WeakComp n m) :
    ((piecesV k n m).map f μ).hom = pieceMap f.hom μ := rfl

variable (k n m) in
/-- `(N_μ)_μ ↦ ⨁_μ inflate_μ N_μ`. -/
@[simps]
noncomputable def sumInflateV : PiSBim k n m ⥤ Vcat k n m where
  obj N := ⟨directSum (inflFam (A := fun ν : WeakComp n m => Rinv k m (L ν)) fun μ => (N μ).obj),
    PV_directSum _ fun μ => PV.inflate (N μ).property⟩
  map f := ObjectProperty.homMk (directSumMap fun μ => inflateMap (f μ).hom)
  map_id N := by
    apply ObjectProperty.hom_ext
    exact hom_ext_apply fun x => funext fun μ => by simp; rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact hom_ext_apply fun x => funext fun μ => by simp; rfl

/-- **`𝒱_{m,n} ≌ ⨁_{μ ∈ WC_{n+1}(m)} ^{L(μ)}𝓑^∅`** (paper, §5.1, l. 1866–1872): the functor is
`M ↦ (e_μ M)_μ`, the inverse `(N_μ)_μ ↦ ⨁_μ inflate_μ N_μ`; the unit is the weight
decomposition `M ≅ ⨁_μ inflate_μ (e_μ M)` and the counit `e_μ (⨁_ν inflate_ν N_ν) ≅ N_μ`
(both of degree `0`). -/
noncomputable def vcatEquivPi : Vcat k n m ≌ PiSBim k n m where
  functor := piecesV k n m
  inverse := sumInflateV k n m
  unitIso := NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (pieceIso M.obj))
    (fun f => ObjectProperty.hom_ext _ (pieceIso_naturality f.hom))
  counitIso := NatIso.ofComponents
    (fun N => Pi.isoMk fun μ => ObjectProperty.isoMk _
      (pieceInflSumIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (fun ν => (N ν).obj) μ))
    (fun f => funext fun μ => ObjectProperty.hom_ext _
      (pieceInflSumIso_naturality _ μ fun ν => (f ν).hom))
  functor_unitIso_comp M := by
    funext μ
    apply ObjectProperty.hom_ext
    apply hom_ext_apply
    intro x
    apply piece_ext
    have h1 : pieceVal ((pieceMap (pieceIso M.obj).hom μ).toLin x) =
        (pieceIso M.obj).hom.toLin (pieceVal x) := pieceVal_pieceMap _ _
    change pieceVal ((pieceVal ((pieceMap (pieceIso M.obj).hom μ).toLin x) :
      ∀ ν, inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ν (piece M.obj ν)) μ) = pieceVal x
    erw [h1, pieceEquiv_apply]
    exact pieceVal_eq_lact_idem x

lemma vcatEquivPi_functor : (vcatEquivPi (k := k) (n := n) (m := m)).functor = piecesV k n m :=
  rfl

lemma vcatEquivPi_inverse : (vcatEquivPi (k := k) (n := n) (m := m)).inverse = sumInflateV k n m :=
  rfl

/-- The unit of `vcatEquivPi` is the weight decomposition `GrBimod.pieceIso` (degree `0`). -/
lemma vcatEquivPi_unitIso_app_hom (M : Vcat k n m) :
    ((vcatEquivPi (k := k) (n := n) (m := m)).unitIso.app M).hom.hom = (pieceIso M.obj).hom :=
  rfl

lemma vcatEquivPi_unitIso_app_isHomogeneous (M : Vcat k n m) :
    ((vcatEquivPi (k := k) (n := n) (m := m)).unitIso.app M).hom.hom.IsHomogeneous 0 ∧
      ((vcatEquivPi (k := k) (n := n) (m := m)).unitIso.app M).inv.hom.IsHomogeneous 0 :=
  ⟨pieceIso_hom_isHomogeneous _, pieceIso_inv_isHomogeneous _⟩

lemma vcatEquivPi_counitIso_app_isHomogeneous (N : PiSBim k n m) (μ : WeakComp n m) :
    (((vcatEquivPi (k := k) (n := n) (m := m)).counitIso.app N).hom μ).hom.IsHomogeneous 0 ∧
      (((vcatEquivPi (k := k) (n := n) (m := m)).counitIso.app N).inv μ).hom.IsHomogeneous 0 :=
  ⟨pieceInflSumIso_hom_isHomogeneous _ _, pieceInflSumIso_inv_isHomogeneous _ _⟩

/-! ### Linearity -/

instance piecesV_additive : (piecesV k n m).Additive where
  map_add {_ _ f g} := funext fun _ => ObjectProperty.hom_ext _ (pieceMap_add f.hom g.hom)

instance piecesV_linear : (piecesV k n m).Linear k where
  map_smul {_ _} f c := funext fun _ => ObjectProperty.hom_ext _ (pieceMap_smul c f.hom)

instance sumInflateV_additive : (sumInflateV k n m).Additive where
  map_add {_ _ f g} := by
    apply ObjectProperty.hom_ext
    change directSumMap (fun μ => inflateMap (A := AF n m) ((f μ).hom + (g μ).hom)) =
      directSumMap (fun μ => inflateMap (A := AF n m) (f μ).hom) +
        directSumMap (fun μ => inflateMap (A := AF n m) (g μ).hom)
    rw [← directSumMap_add]
    congr 1

instance sumInflateV_linear : (sumInflateV k n m).Linear k where
  map_smul {_ _} f c := by
    apply ObjectProperty.hom_ext
    change directSumMap (fun μ => inflateMap (A := AF n m) (c • (f μ).hom)) =
      c • directSumMap (fun μ => inflateMap (A := AF n m) (f μ).hom)
    rw [← directSumMap_smul]
    congr 1

/-- **`𝒱_{m,n} ≌ ⨁_μ ^{L(μ)}𝓑^∅` is an equivalence of `k`-linear categories**: both functors are
additive and `k`-linear. -/
theorem vcatEquivPi_linear :
    (vcatEquivPi (k := k) (n := n) (m := m)).functor.Additive ∧
      (vcatEquivPi (k := k) (n := n) (m := m)).functor.Linear k ∧
      (vcatEquivPi (k := k) (n := n) (m := m)).inverse.Additive ∧
      (vcatEquivPi (k := k) (n := n) (m := m)).inverse.Linear k :=
  ⟨piecesV_additive, piecesV_linear, sumInflateV_additive, sumInflateV_linear⟩

/-! ### Degrees: the equivalence restricts to the graded categories -/

/-- `sumInflateV` preserves degrees: if all `f_μ` are homogeneous of degree `d`, so is
`⨁_μ inflate_μ f_μ`. -/
lemma sumInflateV_isDeg {N N' : PiSBim k n m} (f : N ⟶ N') (d : ℤ)
    (hf : ∀ μ, IsDeg (f μ) d) : IsDeg ((sumInflateV k n m).map f) d :=
  directSumMap_isHomogeneous fun μ => restrictMap_isHomogeneous _ _ (hf μ)

/-- `piecesV` preserves degrees. -/
lemma piecesV_isDeg {M M' : Vcat k n m} (f : M ⟶ M') (d : ℤ) (hf : IsDeg f d)
    (μ : WeakComp n m) : IsDeg ((piecesV k n m).map f μ) d :=
  pieceV_deg μ f d hf

/-- **A morphism of `𝒱_{m,n}` has degree `d` iff all its weight pieces have degree `d`.** -/
theorem isDeg_iff_pieces {M M' : Vcat k n m} (f : M ⟶ M') (d : ℤ) :
    IsDeg f d ↔ ∀ μ, IsDeg ((piecesV k n m).map f μ) d := by
  refine ⟨fun hf μ => piecesV_isDeg f d hf μ, fun h => ?_⟩
  have e : f.hom = (pieceIso M.obj).hom ≫
      directSumMap (fun ν => inflateMap (A := AF n m) (pieceMap f.hom ν)) ≫
        (pieceIso M'.obj).inv := by
    rw [← Category.assoc, ← pieceIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change f.hom.IsHomogeneous d
  rw [e]
  have h2 := sumInflateV_isDeg ((piecesV k n m).map f) d h
  have := (pieceIso_hom_isHomogeneous M.obj).comp (h2.comp (pieceIso_inv_isHomogeneous M'.obj))
  rwa [add_zero, zero_add] at this

/-- The degree-`0` (graded) version of `piecesV`. -/
@[simps]
noncomputable def piecesV₀ : Deg0 (Vcat k n m) ⥤ ∀ μ : WeakComp n m, Deg0 (SBim k m (L μ) ∅) where
  obj M μ := ⟨(piecesV k n m).obj M.obj μ⟩
  map f μ := ⟨(piecesV k n m).map f.hom μ, piecesV_isDeg f.hom 0 f.property μ⟩
  map_id M := funext fun μ => WideSubcategory.hom_ext _
    (congrFun ((piecesV k n m).map_id M.obj) μ)
  map_comp f g := funext fun μ => WideSubcategory.hom_ext _
    (congrFun ((piecesV k n m).map_comp f.hom g.hom) μ)

/-- The degree-`0` (graded) version of `sumInflateV`. -/
@[simps]
noncomputable def sumInflateV₀ :
    (∀ μ : WeakComp n m, Deg0 (SBim k m (L μ) ∅)) ⥤ Deg0 (Vcat k n m) where
  obj N := ⟨(sumInflateV k n m).obj fun μ => (N μ).obj⟩
  map f := ⟨(sumInflateV k n m).map (fun μ => (f μ).hom),
    sumInflateV_isDeg _ 0 fun μ => (f μ).property⟩
  map_id N := WideSubcategory.hom_ext _ ((sumInflateV k n m).map_id fun μ => (N μ).obj)
  map_comp f g := WideSubcategory.hom_ext _
    ((sumInflateV k n m).map_comp (X := fun _ => _) (fun μ => (f μ).hom) (fun μ => (g μ).hom))

/-- **`𝒱_{m,n}^{gr} ≌ ⨁_μ (^{L(μ)}𝓑^∅)^{gr}`**: the equivalence `vcatEquivPi` restricts to the
graded categories (degree-`0` morphisms), since all its structure maps have degree `0`. -/
noncomputable def deg0VcatEquivPi :
    Deg0 (Vcat k n m) ≌ ∀ μ : WeakComp n m, Deg0 (SBim k m (L μ) ∅) where
  functor := piecesV₀
  inverse := sumInflateV₀
  unitIso := NatIso.ofComponents
    (fun M => WideSubcategory.isoMk (ObjectProperty.isoMk _ (pieceIso M.obj.obj))
      (pieceIso_hom_isHomogeneous _) (pieceIso_inv_isHomogeneous _))
    (fun f => WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _ (pieceIso_naturality f.hom.hom)))
  counitIso := NatIso.ofComponents
    (fun N => Pi.isoMk fun μ => WideSubcategory.isoMk (ObjectProperty.isoMk _
      (pieceInflSumIso (A := AF n m) (fun ν => (N ν).obj.obj) μ))
      (pieceInflSumIso_hom_isHomogeneous (A := AF n m) _ _)
      (pieceInflSumIso_inv_isHomogeneous (A := AF n m) (fun ν => (N ν).obj.obj) μ))
    (fun f => funext fun μ => WideSubcategory.hom_ext _ (ObjectProperty.hom_ext _
      (pieceInflSumIso_naturality _ μ fun ν => (f ν).hom.hom)))
  functor_unitIso_comp M := funext fun μ => WideSubcategory.hom_ext _
    (congrFun ((vcatEquivPi (k := k) (n := n) (m := m)).functor_unitIso_comp M.obj) μ)

/-! ### Weights -/

section Weights

variable [IsDomain k]
  (τ : ∀ i j : Fin n, Ebimod k m i ≫ Ebimod k m j ⟶ Ebimod k m j ≫ Ebimod k m i)

omit [IsDomain k] in
lemma isZero_SBim_iff {J K : Set (Fin (m - 1))} (X : SBim k m J K) : IsZero X ↔ IsZero X.obj :=
  ⟨fun h => (IsSingSoergel k m J K).ι.map_isZero h, K0.isZero_of_isZero_obj⟩

/-- **Weights are supports**: an object `M` of `𝒱_{m,n}` has weight `ofComp μ` (in the sense of
the 2-representation datum, `(D τ).wt`) iff the family `(e_ν M)_ν = vcatEquivPi.functor M` is
supported at `μ`. -/
theorem wt_ofComp_iff_supported (M : Vcat k n m) (μ : WeakComp n m) :
    (D τ).wt (ofComp μ) M ↔
      ∀ ν, ν ≠ μ → IsZero ((vcatEquivPi (k := k) (n := n) (m := m)).functor.obj M ν) := by
  rw [D_wt]
  refine ⟨fun h ν hν => (isZero_SBim_iff _).2 (h ν (ofComp_injective.ne hν)),
    fun h ν hν => (isZero_SBim_iff _).1 (h ν fun e => hν (e ▸ rfl))⟩

/-- Conversely, a family `N` supported at `μ` (`N_ν = 0` for `ν ≠ μ`) is sent by the inverse
`(N_ν)_ν ↦ ⨁_ν inflate_ν N_ν` to an object of weight `ofComp μ`. -/
theorem wt_ofComp_inverse (N : PiSBim k n m) (μ : WeakComp n m)
    (hN : ∀ ν, ν ≠ μ → IsZero (N ν)) :
    (D τ).wt (ofComp μ) ((vcatEquivPi (k := k) (n := n) (m := m)).inverse.obj N) := by
  rw [wt_ofComp_iff_supported]
  intro ν hν
  exact (hN ν hν).of_iso (Pi.isoApp ((vcatEquivPi (k := k) (n := n) (m := m)).counitIso.app N) ν)

/-- Weights outside `{ofComp μ}` carry only zero objects (Theorem 5.2's support, `D_hzero`), so
the weight spaces `𝒱_λ` of `𝒱_{m,n}` are exactly the summands `^{L(μ)}𝓑^∅`, `λ = ofComp μ`. -/
theorem wt_eq_zero_of_not_mem (lam : Wt n) (hlam : lam ∉ Supp n m) (M : Vcat k n m)
    (h : (D τ).wt lam M) : IsZero M :=
  D_hzero τ lam hlam M h

end Weights

end Vmn

end CatSW

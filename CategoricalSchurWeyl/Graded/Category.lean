/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Algebra.DirectSum.Module

/-!
# The categories of graded bimodules

For graded commutative `k`-algebras `A` and `B` we make `CatSW.GrBimod A B` into a `k`-linear
category whose morphisms are the elements of `⨁_d Hom^d(M, N)` (paper, Section 3.2: graded
bimodules "with bimodule maps of all degrees as morphisms"), and we define the wide subcategory
`CatSW.GrBimod₀ A B` with only the morphisms of degree zero (paper, Section 7, superscript `gr`).

## Main definitions and results

* `GrBimod.proj M i` : the projection `M → M_i` (as a `k`-linear endomorphism of `M`);
* `GrBimod.Hom.isBimodMap` : morphisms are bimodule maps;
* `CategoryTheory.Category (GrBimod A B)`, `Preadditive`, `Linear k`;
* `GrBimod.Hom.IsHomogeneous f d` : `f` is homogeneous of degree `d`;
* `GrBimod.Hom.exists_sum_isHomogeneous` and `GrBimod.Hom.eq_zero_of_sum_eq_zero`: every morphism
  is a finite sum of homogeneous morphisms, with unique homogeneous components;
* `GrBimod.isoOfLinearEquiv` : isomorphisms from homogeneous linear equivalences;
* `GrBimod₀ A B` with `Category`, `Preadditive`, `Linear k`, the faithful inclusion
  `GrBimod₀.toGrBimod`, and `GrBimod₀.isoOfLinearEquiv`.

Composition is diagrammatic, as everywhere in Mathlib: `f ≫ g` is "first `f`, then `g`", and
`(f ≫ g).toLin = g.toLin ∘ₗ f.toLin`.
-/

@[expose] public section

open CategoryTheory

namespace CatSW

universe u

variable {k : Type u} [CommRing k] {A B : GrAlg k}

namespace GrBimod

/-! ### Projections onto homogeneous components -/

section Proj

variable (M : GrBimod A B)

/-- The projection `M → M_i` onto the homogeneous component of degree `i`, as a `k`-linear
endomorphism of `M`. -/
def proj (i : ℤ) : M →ₗ[k] M :=
  (M.deg i).subtype ∘ₗ DirectSum.component k ℤ (fun j => M.deg j) i ∘ₗ
    (DirectSum.decomposeLinearEquiv M.deg).toLinearMap

lemma proj_apply (i : ℤ) (x : M) : M.proj i x = (DirectSum.decompose M.deg x i : M) := rfl

lemma proj_mem (i : ℤ) (x : M) : M.proj i x ∈ M.deg i := (DirectSum.decompose M.deg x i).2

variable {M}

lemma proj_of_mem_same {x : M} {i : ℤ} (hx : x ∈ M.deg i) : M.proj i x = x :=
  DirectSum.decompose_of_mem_same M.deg hx

lemma proj_of_mem_ne {x : M} {i j : ℤ} (hx : x ∈ M.deg i) (hij : i ≠ j) : M.proj j x = 0 :=
  DirectSum.decompose_of_mem_ne M.deg hx hij

/-- Induction principle: a property of elements of `M` closed under `0` and `+` and holding
for homogeneous elements holds for all elements. -/
@[elab_as_elim]
lemma induction_on {motive : M → Prop} (x : M) (zero : motive 0)
    (homogeneous : ∀ (i : ℤ) (x : M), x ∈ M.deg i → motive x)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  DirectSum.Decomposition.inductionOn M.deg zero (fun m => homogeneous _ _ m.2) add x

/-- Two additive maps out of `M` agreeing on homogeneous elements agree. -/
lemma linearMap_ext {X : Type*} [AddCommGroup X] [Module k X] {f g : M →ₗ[k] X}
    (h : ∀ (i : ℤ) (x : M), x ∈ M.deg i → f x = g x) : f = g := by
  ext x
  induction x using induction_on with
  | zero => simp
  | homogeneous i x hx => exact h i x hx
  | add x y hx hy => simp [hx, hy]

/-- `x ∈ M_i` iff all the other homogeneous components of `x` vanish. -/
lemma mem_deg_iff {x : M} {i : ℤ} : x ∈ M.deg i ↔ ∀ j, j ≠ i → M.proj j x = 0 := by
  classical
  refine ⟨fun hx j hj => proj_of_mem_ne hx (Ne.symm hj), fun h => ?_⟩
  rw [← DirectSum.sum_support_decompose M.deg x]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j = i
  · subst hj; exact (DirectSum.decompose M.deg x j).2
  · have := h j hj
    rw [proj_apply] at this
    rw [this]; exact zero_mem _

variable {N : GrBimod A B}

/-- A map homogeneous of degree `d` intertwines the projections onto `M_i` and `N_{i+d}`. -/
lemma proj_map_of_isHomogeneousOfDegree {f : M →ₗ[k] N} {d : ℤ}
    (hf : IsHomogeneousOfDegree M N f d) (i : ℤ) (x : M) :
    N.proj (i + d) (f x) = f (M.proj i x) := by
  induction x using induction_on with
  | zero => simp
  | homogeneous j x hx =>
    by_cases hji : j = i
    · subst hji
      rw [proj_of_mem_same (hf _ _ hx), proj_of_mem_same hx]
    · rw [proj_of_mem_ne (hf _ _ hx) (by omega), proj_of_mem_ne hx hji, map_zero]
  | add x y hx hy => simp [hx, hy]

end Proj

/-! ### Bimodule maps and homogeneous maps -/

section Maps

variable (M N P : GrBimod A B)

/-- The bimodule maps `M → N`, as a `k`-submodule of `M →ₗ[k] N`. -/
def bimodMaps : Submodule k (M →ₗ[k] N) where
  carrier := {f | IsBimodMap M N f}
  add_mem' := by
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    exact ⟨fun a x => by simp [hf1, hg1], fun b x => by simp [hf2, hg2]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2⟩
    exact ⟨fun a x => by simp [hf1], fun b x => by simp [hf2]⟩

variable {M N P}

lemma mem_homDeg {f : M →ₗ[k] N} {d : ℤ} :
    f ∈ homDeg M N d ↔ IsBimodMap M N f ∧ IsHomogeneousOfDegree M N f d := Iff.rfl

lemma homDeg_le_bimodMaps (d : ℤ) : homDeg M N d ≤ bimodMaps M N := fun _ hf => hf.1

lemma homAll_le_bimodMaps : homAll M N ≤ bimodMaps M N := iSup_le homDeg_le_bimodMaps

lemma homDeg_le_homAll (d : ℤ) : homDeg M N d ≤ homAll M N := le_iSup (homDeg M N) d

lemma isBimodMap_of_mem_homAll {f : M →ₗ[k] N} (hf : f ∈ homAll M N) : IsBimodMap M N f :=
  homAll_le_bimodMaps hf

lemma id_mem_homDeg_zero : (LinearMap.id : M →ₗ[k] M) ∈ homDeg M M 0 :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun i x hx => by simpa using hx⟩

lemma comp_mem_homDeg {f : M →ₗ[k] N} {g : N →ₗ[k] P} {d e : ℤ} (hf : f ∈ homDeg M N d)
    (hg : g ∈ homDeg N P e) : g ∘ₗ f ∈ homDeg M P (d + e) := by
  obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
  obtain ⟨⟨hg1, hg2⟩, hg3⟩ := hg
  refine ⟨⟨fun a x => by simp [hf1, hg1], fun b x => by simp [hf2, hg2]⟩, fun i x hx => ?_⟩
  rw [← add_assoc]
  exact hg3 _ _ (hf3 i x hx)

lemma comp_mem_homAll {f : M →ₗ[k] N} {g : N →ₗ[k] P} (hf : f ∈ homAll M N)
    (hg : g ∈ homAll N P) : g ∘ₗ f ∈ homAll M P := by
  refine Submodule.iSup_induction (homDeg M N) (motive := fun f => g ∘ₗ f ∈ homAll M P) hf
    (fun d f hf => ?_) (by simp) (fun f f' h h' => by rw [LinearMap.comp_add]; exact add_mem h h')
  refine Submodule.iSup_induction (homDeg N P) (motive := fun g => g ∘ₗ f ∈ homAll M P) hg
    (fun e g hg => homDeg_le_homAll (d + e) (comp_mem_homDeg hf hg)) (by simp)
    (fun g g' h h' => by rw [LinearMap.add_comp]; exact add_mem h h')

end Maps

/-! ### Morphisms -/

namespace Hom

variable {M N P : GrBimod A B}

/-- Morphisms can be applied to elements; `f x` unfolds to `f.toLin x`. -/
instance : CoeFun (Hom M N) (fun _ => M → N) := ⟨fun f => f.toLin⟩

/-- Morphisms are bimodule maps. -/
lemma isBimodMap (f : Hom M N) : IsBimodMap M N f.toLin := isBimodMap_of_mem_homAll f.mem

lemma map_lact (f : Hom M N) (a : A) (x : M) : f (M.lact a x) = N.lact a (f x) :=
  f.isBimodMap.1 a x

lemma map_ract (f : Hom M N) (b : B) (x : M) : f (M.ract b x) = N.ract b (f x) :=
  f.isBimodMap.2 b x

/-- Morphisms are determined by their values. -/
lemma funext {f g : Hom M N} (h : ∀ x, f x = g x) : f = g := Hom.ext (LinearMap.ext h)

/-- The morphism defined by a bimodule map which is homogeneous of degree `d`. -/
def ofHomogeneous (f : M →ₗ[k] N) (d : ℤ) (hbimod : IsBimodMap M N f)
    (hdeg : IsHomogeneousOfDegree M N f d) : Hom M N :=
  ⟨f, homDeg_le_homAll d ⟨hbimod, hdeg⟩⟩

@[simp] lemma ofHomogeneous_toLin (f : M →ₗ[k] N) (d : ℤ) (hbimod : IsBimodMap M N f)
    (hdeg : IsHomogeneousOfDegree M N f d) : (ofHomogeneous f d hbimod hdeg).toLin = f := rfl

/-! #### The `k`-module structure on morphisms -/

instance : Zero (Hom M N) := ⟨⟨0, zero_mem _⟩⟩
instance : Add (Hom M N) := ⟨fun f g => ⟨f.toLin + g.toLin, add_mem f.mem g.mem⟩⟩
instance : Neg (Hom M N) := ⟨fun f => ⟨-f.toLin, neg_mem f.mem⟩⟩
instance : Sub (Hom M N) := ⟨fun f g => ⟨f.toLin - g.toLin, sub_mem f.mem g.mem⟩⟩
instance : SMul ℕ (Hom M N) := ⟨fun n f => ⟨n • f.toLin, nsmul_mem f.mem n⟩⟩
instance : SMul ℤ (Hom M N) := ⟨fun n f => ⟨n • f.toLin, zsmul_mem f.mem n⟩⟩
instance : SMul k (Hom M N) := ⟨fun c f => ⟨c • f.toLin, Submodule.smul_mem _ c f.mem⟩⟩

@[simp] lemma zero_toLin : (0 : Hom M N).toLin = 0 := rfl
@[simp] lemma add_toLin (f g : Hom M N) : (f + g).toLin = f.toLin + g.toLin := rfl
@[simp] lemma neg_toLin (f : Hom M N) : (-f).toLin = -f.toLin := rfl
@[simp] lemma sub_toLin (f g : Hom M N) : (f - g).toLin = f.toLin - g.toLin := rfl
@[simp] lemma nsmul_toLin (n : ℕ) (f : Hom M N) : (n • f).toLin = n • f.toLin := rfl
@[simp] lemma zsmul_toLin (n : ℤ) (f : Hom M N) : (n • f).toLin = n • f.toLin := rfl
@[simp] lemma smul_toLin (c : k) (f : Hom M N) : (c • f).toLin = c • f.toLin := rfl

lemma toLin_injective : Function.Injective (Hom.toLin : Hom M N → M →ₗ[k] N) :=
  fun _ _ h => Hom.ext h

instance : AddCommGroup (Hom M N) :=
  toLin_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- `Hom.toLin` as an additive group homomorphism. -/
def toLinAddHom : Hom M N →+ (M →ₗ[k] N) where
  toFun := Hom.toLin
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module k (Hom M N) :=
  toLin_injective.module k toLinAddHom (fun _ _ => rfl)

@[simp] lemma sum_toLin {ι : Type*} (s : Finset ι) (f : ι → Hom M N) :
    (∑ i ∈ s, f i).toLin = ∑ i ∈ s, (f i).toLin :=
  map_sum (toLinAddHom (M := M) (N := N)) f s

/-- The `k`-module of morphisms is the submodule `homAll M N`. -/
def equivHomAll : Hom M N ≃ₗ[k] homAll M N where
  toFun f := ⟨f.toLin, f.mem⟩
  invFun f := ⟨f.1, f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Hom

/-! ### The category -/

instance : Category.{u} (GrBimod A B) where
  Hom := Hom
  id M := ⟨LinearMap.id, homDeg_le_homAll 0 id_mem_homDeg_zero⟩
  comp f g := ⟨g.toLin ∘ₗ f.toLin, comp_mem_homAll f.mem g.mem⟩

variable {M N P : GrBimod A B}

/-- Morphisms can be applied to elements; `f x` unfolds to `f.toLin x`. -/
instance : CoeFun (M ⟶ N) (fun _ => M → N) := ⟨fun f => f.toLin⟩

@[ext]
lemma hom_ext {f g : M ⟶ N} (h : f.toLin = g.toLin) : f = g := Hom.ext h

lemma hom_ext_apply {f g : M ⟶ N} (h : ∀ x, f.toLin x = g.toLin x) : f = g :=
  Hom.ext (LinearMap.ext h)

@[simp] lemma id_toLin (M : GrBimod A B) : (𝟙 M : M ⟶ M).toLin = LinearMap.id := rfl

@[simp] lemma comp_toLin (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).toLin = g.toLin ∘ₗ f.toLin := rfl

lemma comp_toLin_apply (f : M ⟶ N) (g : N ⟶ P) (x : M) :
    (f ≫ g).toLin x = g.toLin (f.toLin x) := rfl

instance : Preadditive (GrBimod A B) where
  homGroup M N := (inferInstance : AddCommGroup (Hom M N))
  add_comp _ _ _ f g h := by
    ext x
    exact map_add h.toLin (f.toLin x) (g.toLin x)
  comp_add _ _ _ f g h := rfl

instance : Linear k (GrBimod A B) where
  homModule M N := (inferInstance : Module k (Hom M N))
  smul_comp _ _ _ c f g := by
    ext x
    exact map_smul g.toLin c (f.toLin x)
  comp_smul _ _ _ f c g := rfl

@[simp] lemma zero_toLin' : (0 : M ⟶ N).toLin = 0 := rfl
@[simp] lemma add_toLin' (f g : M ⟶ N) : (f + g).toLin = f.toLin + g.toLin := rfl
@[simp] lemma neg_toLin' (f : M ⟶ N) : (-f).toLin = -f.toLin := rfl
@[simp] lemma sub_toLin' (f g : M ⟶ N) : (f - g).toLin = f.toLin - g.toLin := rfl
@[simp] lemma smul_toLin' (c : k) (f : M ⟶ N) : (c • f).toLin = c • f.toLin := rfl
@[simp] lemma sum_toLin' {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) :
    (∑ i ∈ s, f i).toLin = ∑ i ∈ s, (f i).toLin :=
  Hom.sum_toLin s f

/-! ### Homogeneous morphisms -/

namespace Hom

/-- A morphism is homogeneous of degree `d` if it maps `M_i` into `N_{i+d}` for all `i`. -/
def IsHomogeneous (f : M ⟶ N) (d : ℤ) : Prop := IsHomogeneousOfDegree M N f.toLin d

lemma isHomogeneous_iff_mem {f : M ⟶ N} {d : ℤ} : f.IsHomogeneous d ↔ f.toLin ∈ homDeg M N d :=
  ⟨fun h => ⟨f.isBimodMap, h⟩, fun h => h.2⟩

lemma IsHomogeneous.map_mem {f : M ⟶ N} {d : ℤ} (hf : f.IsHomogeneous d) {i : ℤ} {x : M}
    (hx : x ∈ M.deg i) : f.toLin x ∈ N.deg (i + d) := hf i x hx

lemma ofHomogeneous_isHomogeneous (f : M →ₗ[k] N) (d : ℤ) (hbimod : IsBimodMap M N f)
    (hdeg : IsHomogeneousOfDegree M N f d) :
    (ofHomogeneous f d hbimod hdeg : M ⟶ N).IsHomogeneous d := hdeg

lemma isHomogeneous_id (M : GrBimod A B) : Hom.IsHomogeneous (𝟙 M) 0 := id_mem_homDeg_zero.2

lemma IsHomogeneous.comp {f : M ⟶ N} {g : N ⟶ P} {d e : ℤ} (hf : f.IsHomogeneous d)
    (hg : g.IsHomogeneous e) : (f ≫ g).IsHomogeneous (d + e) :=
  (comp_mem_homDeg (isHomogeneous_iff_mem.1 hf) (isHomogeneous_iff_mem.1 hg)).2

lemma isHomogeneous_zero (d : ℤ) : (0 : M ⟶ N).IsHomogeneous d :=
  fun i _ _ => (N.deg (i + d)).zero_mem

lemma IsHomogeneous.add {f g : M ⟶ N} {d : ℤ} (hf : f.IsHomogeneous d)
    (hg : g.IsHomogeneous d) : (f + g).IsHomogeneous d :=
  fun i x hx => (N.deg (i + d)).add_mem (hf i x hx) (hg i x hx)

lemma IsHomogeneous.neg {f : M ⟶ N} {d : ℤ} (hf : f.IsHomogeneous d) :
    (-f).IsHomogeneous d :=
  fun i x hx => (N.deg (i + d)).neg_mem (hf i x hx)

lemma IsHomogeneous.sub {f g : M ⟶ N} {d : ℤ} (hf : f.IsHomogeneous d)
    (hg : g.IsHomogeneous d) : (f - g).IsHomogeneous d :=
  fun i x hx => (N.deg (i + d)).sub_mem (hf i x hx) (hg i x hx)

lemma IsHomogeneous.smul {f : M ⟶ N} {d : ℤ} (c : k) (hf : f.IsHomogeneous d) :
    (c • f).IsHomogeneous d :=
  fun i x hx => (N.deg (i + d)).smul_mem c (hf i x hx)

lemma IsHomogeneous.nsmul {f : M ⟶ N} {d : ℤ} (hf : f.IsHomogeneous d) (n : ℕ) :
    (n • f).IsHomogeneous d :=
  fun i x hx => nsmul_mem (hf i x hx) n

lemma IsHomogeneous.zsmul {f : M ⟶ N} {d : ℤ} (hf : f.IsHomogeneous d) (n : ℤ) :
    (n • f).IsHomogeneous d :=
  fun i x hx => zsmul_mem (hf i x hx) n

lemma isHomogeneous_sum {ι : Type*} (s : Finset ι) {f : ι → (M ⟶ N)} {d : ℤ}
    (hf : ∀ j ∈ s, (f j).IsHomogeneous d) : (∑ j ∈ s, f j).IsHomogeneous d := by
  intro i x hx
  rw [sum_toLin', LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j hj => hf j hj i x hx

/-- A homogeneous morphism of degree `d` intertwines the projections onto `M_i` and
`N_{i+d}`. -/
lemma IsHomogeneous.proj_map {f : M ⟶ N} {d : ℤ} (hf : f.IsHomogeneous d) (i : ℤ) (x : M) :
    N.proj (i + d) (f.toLin x) = f.toLin (M.proj i x) :=
  proj_map_of_isHomogeneousOfDegree hf i x

/-- Every morphism is a finite sum of homogeneous morphisms. -/
theorem exists_sum_isHomogeneous (f : M ⟶ N) :
    ∃ s : Finset ℤ, ∃ g : ℤ → (M ⟶ N), (∀ d, (g d).IsHomogeneous d) ∧ f = ∑ d ∈ s, g d := by
  classical
  obtain ⟨F, hF⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' (homDeg M N) f.toLin).1 f.mem
  refine ⟨F.support, fun d => ofHomogeneous (F d : M →ₗ[k] N) d (F d).2.1 (F d).2.2,
    fun d => (F d).2.2, ?_⟩
  ext1
  rw [sum_toLin', ← hF, DFinsupp.sum]
  rfl

/-- Uniqueness of homogeneous components: if a finite sum of morphisms `g d`, homogeneous of
degree `d`, vanishes, then each `g d` vanishes. -/
theorem eq_zero_of_sum_eq_zero {s : Finset ℤ} {g : ℤ → (M ⟶ N)}
    (hg : ∀ d ∈ s, (g d).IsHomogeneous d) (h : ∑ d ∈ s, g d = 0) : ∀ d ∈ s, g d = 0 := by
  intro e he
  ext1
  refine linearMap_ext fun i x hx => ?_
  have h1 : N.proj (i + e) ((∑ d ∈ s, g d).toLin x) = 0 := by rw [h]; simp
  rw [sum_toLin', LinearMap.sum_apply, map_sum, Finset.sum_eq_single e] at h1
  · rw [proj_of_mem_same (hg e he i x hx)] at h1
    simpa using h1
  · intro d hd hde
    exact proj_of_mem_ne (hg d hd i x hx) (by omega)
  · exact fun h => absurd he h

end Hom

/-! ### Isomorphisms from homogeneous linear equivalences -/

section Iso

variable (e : M ≃ₗ[k] N)

lemma isBimodMap_symm (he : IsBimodMap M N e.toLinearMap) :
    IsBimodMap N M e.symm.toLinearMap := by
  refine ⟨fun a y => e.injective ?_, fun b y => e.injective ?_⟩
  · have := he.1 a (e.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    rw [this]
  · have := he.2 b (e.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    rw [this]

/-- The inverse of a bijective map homogeneous of degree `d` is homogeneous of degree `-d`. -/
lemma isHomogeneousOfDegree_symm {d : ℤ} (he : IsHomogeneousOfDegree M N e.toLinearMap d) :
    IsHomogeneousOfDegree N M e.symm.toLinearMap (-d) := by
  intro i y hy
  refine mem_deg_iff.2 fun j hj => e.injective ?_
  show e (M.proj j (e.symm y)) = e 0
  have := proj_map_of_isHomogeneousOfDegree he j (e.symm y)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  rw [← this, map_zero, proj_of_mem_ne hy (by omega)]

/-- The isomorphism `M ≅ N` defined by a `k`-linear equivalence which is a bimodule map and is
homogeneous of some degree `d` (its inverse is then homogeneous of degree `-d`). -/
def isoOfLinearEquiv (hbimod : IsBimodMap M N e.toLinearMap) (d : ℤ)
    (hdeg : IsHomogeneousOfDegree M N e.toLinearMap d) : M ≅ N where
  hom := Hom.ofHomogeneous e.toLinearMap d hbimod hdeg
  inv := Hom.ofHomogeneous e.symm.toLinearMap (-d) (isBimodMap_symm e hbimod)
    (isHomogeneousOfDegree_symm e hdeg)
  hom_inv_id := by ext x; simp [Hom.ofHomogeneous]
  inv_hom_id := by ext x; simp [Hom.ofHomogeneous]

variable (hbimod : IsBimodMap M N e.toLinearMap) (d : ℤ)
  (hdeg : IsHomogeneousOfDegree M N e.toLinearMap d)

@[simp] lemma isoOfLinearEquiv_hom_toLin :
    (isoOfLinearEquiv e hbimod d hdeg).hom.toLin = e.toLinearMap := rfl

@[simp] lemma isoOfLinearEquiv_inv_toLin :
    (isoOfLinearEquiv e hbimod d hdeg).inv.toLin = e.symm.toLinearMap := rfl

lemma isoOfLinearEquiv_hom_isHomogeneous :
    (isoOfLinearEquiv e hbimod d hdeg).hom.IsHomogeneous d := hdeg

lemma isoOfLinearEquiv_inv_isHomogeneous :
    (isoOfLinearEquiv e hbimod d hdeg).inv.IsHomogeneous (-d) :=
  isHomogeneousOfDegree_symm e hdeg

/-- The `k`-linear equivalence underlying an isomorphism. -/
def linearEquivOfIso (f : M ≅ N) : M ≃ₗ[k] N where
  __ := f.hom.toLin
  invFun := f.inv.toLin
  left_inv x := congrArg (fun g => Hom.toLin g x) f.hom_inv_id
  right_inv x := congrArg (fun g => Hom.toLin g x) f.inv_hom_id

/-- If the forward map of an isomorphism is homogeneous of degree `d`, its inverse is
homogeneous of degree `-d`. -/
lemma Iso.inv_isHomogeneous (f : M ≅ N) {d : ℤ} (hf : f.hom.IsHomogeneous d) :
    f.inv.IsHomogeneous (-d) :=
  isHomogeneousOfDegree_symm (linearEquivOfIso f) hf

end Iso

end GrBimod

/-! ### The wide subcategory of degree-zero morphisms -/

/-- The category of graded `(A, B)`-bimodules with only the morphisms of degree zero
(paper, Section 7: the superscript `gr`).  It is a type synonym for `GrBimod A B`. -/
def GrBimod₀ (A B : GrAlg k) : Type (u + 1) := GrBimod A B

namespace GrBimod₀

/-- View a graded bimodule as an object of `GrBimod₀`. -/
def of (M : GrBimod A B) : GrBimod₀ A B := M

/-- The graded bimodule underlying an object of `GrBimod₀`. -/
def obj (M : GrBimod₀ A B) : GrBimod A B := M

@[simp] lemma obj_of (M : GrBimod A B) : (of M).obj = M := rfl
@[simp] lemma of_obj (M : GrBimod₀ A B) : of M.obj = M := rfl

/-- A morphism of degree zero. -/
@[ext]
structure Hom (M N : GrBimod₀ A B) where
  /-- the underlying morphism of graded bimodules -/
  hom : M.obj ⟶ N.obj
  isHomogeneous : hom.IsHomogeneous 0

variable {M N P : GrBimod₀ A B}

instance : Category.{u} (GrBimod₀ A B) where
  Hom := Hom
  id M := ⟨𝟙 M.obj, GrBimod.Hom.isHomogeneous_id _⟩
  comp f g := ⟨f.hom ≫ g.hom, by simpa using f.isHomogeneous.comp g.isHomogeneous⟩

@[ext]
lemma hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] lemma id_hom (M : GrBimod₀ A B) : (𝟙 M : M ⟶ M).hom = 𝟙 M.obj := rfl

@[simp] lemma comp_hom (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Build a morphism of `GrBimod₀` from a morphism of degree zero. -/
def homMk {M N : GrBimod A B} (f : M ⟶ N) (hf : f.IsHomogeneous 0) : of M ⟶ of N := ⟨f, hf⟩

@[simp] lemma homMk_hom {M N : GrBimod A B} (f : M ⟶ N) (hf : f.IsHomogeneous 0) :
    (homMk f hf).hom = f := rfl

namespace Hom

instance : Zero (Hom M N) := ⟨⟨0, GrBimod.Hom.isHomogeneous_zero 0⟩⟩
instance : Add (Hom M N) := ⟨fun f g => ⟨f.hom + g.hom, f.isHomogeneous.add g.isHomogeneous⟩⟩
instance : Neg (Hom M N) := ⟨fun f => ⟨-f.hom, f.isHomogeneous.neg⟩⟩
instance : Sub (Hom M N) := ⟨fun f g => ⟨f.hom - g.hom, f.isHomogeneous.sub g.isHomogeneous⟩⟩
instance : SMul ℕ (Hom M N) := ⟨fun n f => ⟨n • f.hom, f.isHomogeneous.nsmul n⟩⟩
instance : SMul ℤ (Hom M N) := ⟨fun n f => ⟨n • f.hom, f.isHomogeneous.zsmul n⟩⟩
instance : SMul k (Hom M N) := ⟨fun c f => ⟨c • f.hom, f.isHomogeneous.smul c⟩⟩

lemma hom_injective : Function.Injective (Hom.hom : Hom M N → (M.obj ⟶ N.obj)) :=
  fun _ _ h => Hom.ext h

instance : AddCommGroup (Hom M N) :=
  hom_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- `Hom.hom` as an additive group homomorphism. -/
def homAddHom : Hom M N →+ (M.obj ⟶ N.obj) where
  toFun := Hom.hom
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module k (Hom M N) := hom_injective.module k homAddHom (fun _ _ => rfl)

end Hom

instance : Preadditive (GrBimod₀ A B) where
  homGroup M N := (inferInstance : AddCommGroup (Hom M N))
  add_comp _ _ _ _ _ _ := Hom.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (Preadditive.comp_add _ _ _ _ _ _)

instance : Linear k (GrBimod₀ A B) where
  homModule M N := (inferInstance : Module k (Hom M N))
  smul_comp _ _ _ _ _ _ := Hom.ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (Linear.comp_smul _ _ _ _ _ _)

@[simp] lemma zero_hom : (0 : M ⟶ N).hom = 0 := rfl
@[simp] lemma add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl
@[simp] lemma neg_hom (f : M ⟶ N) : (-f).hom = -f.hom := rfl
@[simp] lemma sub_hom (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := rfl
@[simp] lemma smul_hom (c : k) (f : M ⟶ N) : (c • f).hom = c • f.hom := rfl
@[simp] lemma sum_hom {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum (Hom.homAddHom (M := M) (N := N)) f s

/-- The (faithful, `k`-linear) inclusion of `GrBimod₀ A B` into `GrBimod A B`. -/
@[simps]
def toGrBimod : GrBimod₀ A B ⥤ GrBimod A B where
  obj M := M.obj
  map f := f.hom

instance : (toGrBimod (A := A) (B := B)).Faithful where
  map_injective h := Hom.ext h

instance : (toGrBimod (A := A) (B := B)).Additive where

instance : (toGrBimod (A := A) (B := B)).Linear k where

/-- The degree-zero isomorphism defined by a `k`-linear equivalence which is a bimodule map of
degree zero. -/
def isoOfLinearEquiv {M N : GrBimod A B} (e : M ≃ₗ[k] N) (hbimod : GrBimod.IsBimodMap M N e.toLinearMap)
    (hdeg : GrBimod.IsHomogeneousOfDegree M N e.toLinearMap 0) : of M ≅ of N where
  hom := homMk (GrBimod.isoOfLinearEquiv e hbimod 0 hdeg).hom hdeg
  inv := homMk (GrBimod.isoOfLinearEquiv e hbimod 0 hdeg).inv
    (by simpa using GrBimod.isoOfLinearEquiv_inv_isHomogeneous e hbimod 0 hdeg)
  hom_inv_id := Hom.ext (GrBimod.isoOfLinearEquiv e hbimod 0 hdeg).hom_inv_id
  inv_hom_id := Hom.ext (GrBimod.isoOfLinearEquiv e hbimod 0 hdeg).inv_hom_id

@[simp] lemma isoOfLinearEquiv_hom_hom {M N : GrBimod A B} (e : M ≃ₗ[k] N)
    (hbimod : GrBimod.IsBimodMap M N e.toLinearMap)
    (hdeg : GrBimod.IsHomogeneousOfDegree M N e.toLinearMap 0) :
    (isoOfLinearEquiv e hbimod hdeg).hom.hom = (GrBimod.isoOfLinearEquiv e hbimod 0 hdeg).hom :=
  rfl

@[simp] lemma isoOfLinearEquiv_inv_hom {M N : GrBimod A B} (e : M ≃ₗ[k] N)
    (hbimod : GrBimod.IsBimodMap M N e.toLinearMap)
    (hdeg : GrBimod.IsHomogeneousOfDegree M N e.toLinearMap 0) :
    (isoOfLinearEquiv e hbimod hdeg).inv.hom = (GrBimod.isoOfLinearEquiv e hbimod 0 hdeg).inv :=
  rfl

/-- An isomorphism of `GrBimod A B` whose forward map has degree zero gives an isomorphism of
`GrBimod₀ A B`. -/
def isoMk {M N : GrBimod A B} (f : M ≅ N) (hf : f.hom.IsHomogeneous 0) : of M ≅ of N where
  hom := homMk f.hom hf
  inv := homMk f.inv (by simpa using GrBimod.Iso.inv_isHomogeneous f hf)
  hom_inv_id := Hom.ext f.hom_inv_id
  inv_hom_id := Hom.ext f.inv_hom_id

@[simp] lemma isoMk_hom_hom {M N : GrBimod A B} (f : M ≅ N) (hf : f.hom.IsHomogeneous 0) :
    (isoMk f hf).hom.hom = f.hom := rfl

@[simp] lemma isoMk_inv_hom {M N : GrBimod A B} (f : M ≅ N) (hf : f.hom.IsHomogeneous 0) :
    (isoMk f hf).inv.hom = f.inv := rfl

end GrBimod₀

end CatSW

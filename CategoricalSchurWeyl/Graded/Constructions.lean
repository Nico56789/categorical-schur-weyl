/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.Category
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Constructions of graded bimodules

* `GrAlg.Hom` : homomorphisms of graded algebras;
* `GrBimod.zeroObj` : the zero bimodule, a zero object of `GrBimod A B` and of `GrBimod₀ A B`;
* `GrBimod.shift M t` : the grading shift `M{t}`, with `(M{t})_d = M_{d+t}`, as a functor on
  `GrBimod A B` and on `GrBimod₀ A B`; `M{t} ≅ M` (in degree `t`), `M{0} ≅ M` and
  `M{t}{s} ≅ M{s+t}` (in degree `0`);
* `GrBimod.biprod M N` and `GrBimod.directSum M` : finite direct sums, giving
  `HasBinaryBiproducts` and `HasFiniteBiproducts` for `GrBimod A B` and `GrBimod₀ A B`;
* `GrBimod.ofAlgHoms φ ψ` : the bimodule `C` over `A` and `B` via graded algebra maps
  `φ : A → C`, `ψ : B → C`; the regular bimodule `GrBimod.regular A`; the maps induced by
  graded algebra maps and by multiplication with elements of `C`;
* `GrBimod.restrict φ ψ M` : restriction of scalars, as functors.
-/

@[expose] public section

open CategoryTheory Limits

namespace CatSW

universe u

variable {k : Type u} [CommRing k]

/-! ### Homomorphisms of graded algebras -/

namespace GrAlg

/-- A homomorphism of graded `k`-algebras: a `k`-algebra map preserving the degrees. -/
@[ext]
structure Hom (A C : GrAlg k) where
  /-- the underlying `k`-algebra map -/
  toAlgHom : A →ₐ[k] C
  map_mem' : ∀ {i : ℤ} {a : A}, a ∈ A.deg i → toAlgHom a ∈ C.deg i

namespace Hom

variable {A C D : GrAlg k}

instance : CoeFun (Hom A C) (fun _ => A → C) := ⟨fun φ => φ.toAlgHom⟩

lemma map_mem (φ : Hom A C) {i : ℤ} {a : A} (ha : a ∈ A.deg i) : φ a ∈ C.deg i := φ.map_mem' ha

/-- The identity homomorphism. -/
def id (A : GrAlg k) : Hom A A := ⟨AlgHom.id k A, fun ha => ha⟩

/-- Composition of graded algebra homomorphisms: `χ.comp φ` is "first `φ`, then `χ`". -/
def comp (χ : Hom C D) (φ : Hom A C) : Hom A D :=
  ⟨χ.toAlgHom.comp φ.toAlgHom, fun ha => χ.map_mem (φ.map_mem ha)⟩

@[simp] lemma id_apply (a : A) : Hom.id A a = a := rfl

@[simp] lemma comp_apply (χ : Hom C D) (φ : Hom A C) (a : A) : χ.comp φ a = χ (φ a) := rfl

end Hom

end GrAlg

namespace GrBimod

variable {A B A' B' : GrAlg k}

/-! ### Auxiliary constructions -/

/-- A decomposition of `X` into submodules `p d`, from linear maps `π d` with `π d = id` on
`p d` and `π d = 0` on `p e` for `e ≠ d`, provided `X` is spanned by the `p d`. -/
@[instance_reducible]
noncomputable def decompositionOfProj {X : Type*} [AddCommGroup X] [Module k X]
    (p : ℤ → Submodule k X) (π : ℤ → X →ₗ[k] X) (h_same : ∀ d x, x ∈ p d → π d x = x)
    (h_ne : ∀ d e x, x ∈ p e → e ≠ d → π d x = 0) (h_top : ∀ x, x ∈ ⨆ d, p d) :
    DirectSum.Decomposition p :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun d => by
      rw [Submodule.disjoint_def]
      intro x hx hx'
      have hle : (⨆ (e) (_ : e ≠ d), p e) ≤ LinearMap.ker (π d) :=
        iSup₂_le fun e he y hy => h_ne d e y hy he
      calc x = π d x := (h_same d x hx).symm
        _ = 0 := LinearMap.mem_ker.1 (hle hx'))
    (eq_top_iff.2 fun x _ => h_top x)).chooseDecomposition

/-- Transport of membership in `homAll` along a linear map between spaces of linear maps
sending each `Hom^d` into some `Hom^{σ d}`. -/
lemma mem_homAll_of_homDeg {M N : GrBimod A B} {M' N' : GrBimod A' B'}
    (F : (M →ₗ[k] N) →ₗ[k] (M' →ₗ[k] N')) (σ : ℤ → ℤ)
    (h : ∀ d f, f ∈ homDeg M N d → F f ∈ homDeg M' N' (σ d)) {f : M →ₗ[k] N}
    (hf : f ∈ homAll M N) : F f ∈ homAll M' N' :=
  Submodule.iSup_induction (homDeg M N) (motive := fun f => F f ∈ homAll M' N') hf
    (fun d f hf => homDeg_le_homAll _ (h d f hf)) (by simp)
    (fun f g hf hg => by rw [map_add]; exact add_mem hf hg)

/-- A morphism of degree `0` from a bimodule map preserving the degrees. -/
def Hom.mk₀ {M N : GrBimod A B} (f : M →ₗ[k] N) (hbimod : IsBimodMap M N f)
    (hdeg : ∀ i x, x ∈ M.deg i → f x ∈ N.deg i) : M ⟶ N :=
  Hom.ofHomogeneous f 0 hbimod (fun i x hx => by rw [add_zero]; exact hdeg i x hx)

@[simp] lemma Hom.mk₀_toLin {M N : GrBimod A B} (f : M →ₗ[k] N) (hbimod : IsBimodMap M N f)
    (hdeg : ∀ i x, x ∈ M.deg i → f x ∈ N.deg i) : (Hom.mk₀ f hbimod hdeg).toLin = f := rfl

lemma Hom.mk₀_isHomogeneous {M N : GrBimod A B} (f : M →ₗ[k] N) (hbimod : IsBimodMap M N f)
    (hdeg : ∀ i x, x ∈ M.deg i → f x ∈ N.deg i) : (Hom.mk₀ f hbimod hdeg).IsHomogeneous 0 :=
  fun i x hx => by rw [add_zero]; exact hdeg i x hx

/-! ### The zero bimodule -/

/-- The trivial algebra map into the endomorphisms of the zero module. -/
def toEndPUnit (A : GrAlg k) : A →ₐ[k] Module.End k PUnit.{u + 1} where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _
  commutes' _ := Subsingleton.elim _ _

/-- The zero graded bimodule. -/
noncomputable def zeroObj (A B : GrAlg k) : GrBimod A B where
  carrier := PUnit.{u + 1}
  lact := toEndPUnit A
  ract := toEndPUnit B
  lact_ract _ _ _ := rfl
  deg _ := ⊥
  decomposition := decompositionOfProj _ (fun _ => 0) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ _ _ _ => rfl) (fun x => (Subsingleton.elim x 0) ▸ zero_mem _)
  lact_mem _ _ := (Submodule.mem_bot k).2 (Subsingleton.elim _ _)
  ract_mem _ _ := (Submodule.mem_bot k).2 (Subsingleton.elim _ _)

instance (A B : GrAlg k) : Subsingleton (zeroObj A B) := inferInstanceAs (Subsingleton PUnit)

lemma isZero_zeroObj (A B : GrAlg k) : IsZero (zeroObj A B) :=
  (IsZero.iff_id_eq_zero _).2 (hom_ext_apply fun _ => Subsingleton.elim _ _)

instance : HasZeroObject (GrBimod A B) := ⟨⟨zeroObj A B, isZero_zeroObj A B⟩⟩

/-! ### Grading shifts -/

section Shift

variable (M : GrBimod A B)

/-- The grading shift `M{t}`: the same bimodule, with `(M{t})_d = M_{d+t}`. -/
noncomputable def shift (t : ℤ) : GrBimod A B where
  carrier := M
  lact := M.lact
  ract := M.ract
  lact_ract := M.lact_ract
  deg d := M.deg (d + t)
  decomposition := decompositionOfProj _ (fun d => M.proj (d + t))
    (fun _ _ hx => proj_of_mem_same hx)
    (fun d e _ hx hne => proj_of_mem_ne hx (by omega))
    (fun x => by
      induction x using induction_on with
      | zero => exact zero_mem _
      | homogeneous i x hx =>
        exact Submodule.mem_iSup_of_mem (i - t) (by rwa [sub_add_cancel])
      | add x y hx hy => exact add_mem hx hy)
  lact_mem {i j a x} ha hx := by
    have := M.lact_mem ha hx
    rwa [← add_assoc] at this
  ract_mem {i j b x} hb hx := by
    have := M.ract_mem hb hx
    rwa [add_right_comm] at this

@[simp] lemma shift_deg (t d : ℤ) : (M.shift t).deg d = M.deg (d + t) := rfl

@[simp] lemma shift_lact (t : ℤ) : (M.shift t).lact = M.lact := rfl

@[simp] lemma shift_ract (t : ℤ) : (M.shift t).ract = M.ract := rfl

variable {M} {N P : GrBimod A B}

/-- The morphism `M{t} → N{t}` induced by `f : M → N` (same underlying map). -/
def shiftMap (f : M ⟶ N) (t : ℤ) : M.shift t ⟶ N.shift t :=
  ⟨f.toLin, mem_homAll_of_homDeg (M := M) (N := N) (M' := M.shift t) (N' := N.shift t)
    LinearMap.id id
    (fun d g hg => ⟨hg.1, fun i x hx => by
      show g x ∈ N.deg (i + d + t)
      have := hg.2 (i + t) x hx
      rwa [add_right_comm] at this⟩) f.mem⟩

@[simp] lemma shiftMap_toLin (f : M ⟶ N) (t : ℤ) : (shiftMap f t).toLin = f.toLin := rfl

lemma shiftMap_isHomogeneous {f : M ⟶ N} {d : ℤ} (hf : f.IsHomogeneous d) (t : ℤ) :
    (shiftMap f t).IsHomogeneous d := fun i x hx => by
  show f.toLin x ∈ N.deg (i + d + t)
  have := hf (i + t) x hx
  rwa [add_right_comm] at this

/-- The grading shift `{t}` as an endofunctor of `GrBimod A B`. -/
@[simps]
noncomputable def shiftFunctor (t : ℤ) : GrBimod A B ⥤ GrBimod A B where
  obj M := M.shift t
  map f := shiftMap f t

instance (t : ℤ) : (shiftFunctor (A := A) (B := B) t).Additive where
  map_add := rfl
instance (t : ℤ) : (shiftFunctor (A := A) (B := B) t).Linear k where
  map_smul _ _ := rfl

variable (M)

/-- `M{t} ≅ M` in `GrBimod A B`, via the identity map, which is homogeneous of degree `t`. -/
noncomputable def shiftIso (t : ℤ) : M.shift t ≅ M :=
  isoOfLinearEquiv (M := M.shift t) (N := M) (LinearEquiv.refl k M)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ t (fun _ _ hx => hx)

@[simp] lemma shiftIso_hom_toLin (t : ℤ) : (M.shiftIso t).hom.toLin = LinearMap.id := rfl

@[simp] lemma shiftIso_inv_toLin (t : ℤ) : (M.shiftIso t).inv.toLin = LinearMap.id := rfl

lemma shiftIso_hom_isHomogeneous (t : ℤ) : (M.shiftIso t).hom.IsHomogeneous t :=
  fun _ _ hx => hx

lemma shiftIso_inv_isHomogeneous (t : ℤ) : (M.shiftIso t).inv.IsHomogeneous (-t) :=
  isoOfLinearEquiv_inv_isHomogeneous _ _ _ _

/-- `M{0} ≅ M`, via the identity map (of degree `0`). -/
noncomputable def shiftZeroIso : M.shift 0 ≅ M :=
  isoOfLinearEquiv (M := M.shift 0) (N := M) (LinearEquiv.refl k M)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0 (fun _ _ hx => hx)

lemma shiftZeroIso_hom_isHomogeneous : M.shiftZeroIso.hom.IsHomogeneous 0 := fun _ _ hx => hx

@[simp] lemma shiftZeroIso_hom_toLin : M.shiftZeroIso.hom.toLin = LinearMap.id := rfl

@[simp] lemma shiftZeroIso_inv_toLin : M.shiftZeroIso.inv.toLin = LinearMap.id := rfl

/-- `M{t}{s} ≅ M{s+t}`, via the identity map (of degree `0`). -/
noncomputable def shiftAddIso (s t : ℤ) : (M.shift t).shift s ≅ M.shift (s + t) :=
  isoOfLinearEquiv (M := (M.shift t).shift s) (N := M.shift (s + t)) (LinearEquiv.refl k M)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    (fun i x (hx : x ∈ M.deg (i + s + t)) =>
      show x ∈ M.deg (i + 0 + (s + t)) by rwa [add_zero, ← add_assoc])

lemma shiftAddIso_hom_isHomogeneous (s t : ℤ) : (M.shiftAddIso s t).hom.IsHomogeneous 0 :=
  fun i x (hx : x ∈ M.deg (i + s + t)) =>
    show x ∈ M.deg (i + 0 + (s + t)) by rwa [add_zero, ← add_assoc]

@[simp] lemma shiftAddIso_hom_toLin (s t : ℤ) : (M.shiftAddIso s t).hom.toLin = LinearMap.id :=
  rfl

@[simp] lemma shiftAddIso_inv_toLin (s t : ℤ) : (M.shiftAddIso s t).inv.toLin = LinearMap.id :=
  rfl

variable (A B)

/-- The natural isomorphism `{t} ≅ 𝟭` (of degree `t`). -/
noncomputable def shiftFunctorIso (t : ℤ) : shiftFunctor (A := A) (B := B) t ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => M.shiftIso t) (fun _ => by ext; rfl)

/-- The natural isomorphism `{0} ≅ 𝟭` (of degree `0`). -/
noncomputable def shiftFunctorZero : shiftFunctor (A := A) (B := B) 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => M.shiftZeroIso) (fun _ => by ext; rfl)

/-- The natural isomorphism `{t} ⋙ {s} ≅ {s + t}` (of degree `0`). -/
noncomputable def shiftFunctorAdd (s t : ℤ) :
    shiftFunctor (A := A) (B := B) t ⋙ shiftFunctor s ≅ shiftFunctor (s + t) :=
  NatIso.ofComponents (fun M => M.shiftAddIso s t) (fun _ => by ext; rfl)

end Shift

/-! ### Binary direct sums -/

section Biprod

variable (M N : GrBimod A B)

/-- The direct sum `M ⊕ N` of graded bimodules: carrier `M × N`, componentwise actions and
`(M ⊕ N)_d = M_d × N_d`. -/
noncomputable def biprod : GrBimod A B where
  carrier := M × N
  lact := (LinearMap.prodMapAlgHom k M N).comp (M.lact.prod N.lact)
  ract := (LinearMap.prodMapAlgHom k M N).comp (M.ract.prod N.ract)
  lact_ract a b x := Prod.ext (M.lact_ract a b x.1) (N.lact_ract a b x.2)
  deg d := (M.deg d).prod (N.deg d)
  decomposition := decompositionOfProj _ (fun d => (M.proj d).prodMap (N.proj d))
    (fun _ _ hx => Prod.ext (proj_of_mem_same hx.1) (proj_of_mem_same hx.2))
    (fun _ _ _ hx hne => Prod.ext (proj_of_mem_ne hx.1 hne) (proj_of_mem_ne hx.2 hne))
    (fun x => by
      have h1 : ∀ y : M, ((y, 0) : M × N) ∈ ⨆ d, (M.deg d).prod (N.deg d) := fun y => by
        induction y using induction_on with
        | zero => exact zero_mem _
        | homogeneous i y hy => exact Submodule.mem_iSup_of_mem i ⟨hy, zero_mem _⟩
        | add y z hy hz => simpa using add_mem hy hz
      have h2 : ∀ z : N, ((0, z) : M × N) ∈ ⨆ d, (M.deg d).prod (N.deg d) := fun z => by
        induction z using induction_on with
        | zero => exact zero_mem _
        | homogeneous i z hz => exact Submodule.mem_iSup_of_mem i ⟨zero_mem _, hz⟩
        | add y z hy hz => simpa using add_mem hy hz
      have : x = (x.1, 0) + (0, x.2) := by simp
      rw [this]
      exact add_mem (h1 _) (h2 _))
  lact_mem ha hx := ⟨M.lact_mem ha hx.1, N.lact_mem ha hx.2⟩
  ract_mem hb hx := ⟨M.ract_mem hb hx.1, N.ract_mem hb hx.2⟩

@[simp] lemma biprod_lact_apply (a : A) (x : M × N) :
    (biprod M N).lact a x = (M.lact a x.1, N.lact a x.2) := rfl

@[simp] lemma biprod_ract_apply (b : B) (x : M × N) :
    (biprod M N).ract b x = (M.ract b x.1, N.ract b x.2) := rfl

lemma mem_biprod_deg {d : ℤ} {x : M × N} :
    x ∈ (biprod M N).deg d ↔ x.1 ∈ M.deg d ∧ x.2 ∈ N.deg d := Iff.rfl

/-- The inclusion `M → M ⊕ N` (of degree `0`). -/
noncomputable def biprodInl : M ⟶ biprod M N :=
  Hom.mk₀ (LinearMap.inl k M N)
    ⟨fun a _ => Prod.ext rfl (map_zero (N.lact a)).symm,
      fun b _ => Prod.ext rfl (map_zero (N.ract b)).symm⟩
    (fun _ _ hx => ⟨hx, zero_mem _⟩)

/-- The inclusion `N → M ⊕ N` (of degree `0`). -/
noncomputable def biprodInr : N ⟶ biprod M N :=
  Hom.mk₀ (LinearMap.inr k M N)
    ⟨fun a _ => Prod.ext (map_zero (M.lact a)).symm rfl,
      fun b _ => Prod.ext (map_zero (M.ract b)).symm rfl⟩
    (fun _ _ hx => ⟨zero_mem _, hx⟩)

/-- The projection `M ⊕ N → M` (of degree `0`). -/
noncomputable def biprodFst : biprod M N ⟶ M :=
  Hom.mk₀ (LinearMap.fst k M N) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ hx => hx.1)

/-- The projection `M ⊕ N → N` (of degree `0`). -/
noncomputable def biprodSnd : biprod M N ⟶ N :=
  Hom.mk₀ (LinearMap.snd k M N) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ hx => hx.2)

lemma biprodInl_isHomogeneous : (biprodInl M N).IsHomogeneous 0 := Hom.mk₀_isHomogeneous _ _ _
lemma biprodInr_isHomogeneous : (biprodInr M N).IsHomogeneous 0 := Hom.mk₀_isHomogeneous _ _ _
lemma biprodFst_isHomogeneous : (biprodFst M N).IsHomogeneous 0 := Hom.mk₀_isHomogeneous _ _ _
lemma biprodSnd_isHomogeneous : (biprodSnd M N).IsHomogeneous 0 := Hom.mk₀_isHomogeneous _ _ _

@[simp] lemma biprodInl_fst : biprodInl M N ≫ biprodFst M N = 𝟙 M := by ext; rfl
@[simp] lemma biprodInl_snd : biprodInl M N ≫ biprodSnd M N = 0 := by ext; rfl
@[simp] lemma biprodInr_fst : biprodInr M N ≫ biprodFst M N = 0 := by ext; rfl
@[simp] lemma biprodInr_snd : biprodInr M N ≫ biprodSnd M N = 𝟙 N := by ext; rfl

lemma biprod_total :
    biprodFst M N ≫ biprodInl M N + biprodSnd M N ≫ biprodInr M N = 𝟙 (biprod M N) := by
  ext x
  exact Prod.ext (add_zero x.1) (zero_add x.2)

/-- The binary bicone `M ← M ⊕ N → N`. -/
@[simps]
noncomputable def biprodBicone : BinaryBicone M N where
  pt := biprod M N
  fst := biprodFst M N
  snd := biprodSnd M N
  inl := biprodInl M N
  inr := biprodInr M N
  inl_fst := biprodInl_fst M N
  inl_snd := biprodInl_snd M N
  inr_fst := biprodInr_fst M N
  inr_snd := biprodInr_snd M N

/-- `M ⊕ N` is a binary biproduct. -/
noncomputable def biprodBiconeIsBilimit : (biprodBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (biprod_total M N)

instance : HasBinaryBiproducts (GrBimod A B) :=
  ⟨fun M N => hasBinaryBiproduct_of_total (biprodBicone M N) (biprod_total M N)⟩

end Biprod

/-! ### Finite direct sums -/

section DirectSum

/-- The componentwise action of a `k`-algebra on a product of modules. -/
def piAlgHom {ι : Type*} {R : Type*} [Semiring R] [Algebra k R] (X : ι → Type*) [∀ i, AddCommGroup (X i)]
    [∀ i, Module k (X i)] (f : ∀ i, R →ₐ[k] Module.End k (X i)) :
    R →ₐ[k] Module.End k (∀ i, X i) where
  toFun r := LinearMap.pi fun i => f i r ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x => funext fun i => by simp
  map_mul' r s := LinearMap.ext fun x => funext fun i => by simp
  map_zero' := LinearMap.ext fun x => funext fun i => by simp
  map_add' r s := LinearMap.ext fun x => funext fun i => by simp
  commutes' c := LinearMap.ext fun x => funext fun i => by simp

@[simp] lemma piAlgHom_apply {ι : Type*} {R : Type*} [Semiring R] [Algebra k R] (X : ι → Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)] (f : ∀ i, R →ₐ[k] Module.End k (X i))
    (r : R) (x : ∀ i, X i) (i : ι) : piAlgHom X f r x i = f i r (x i) := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (M : ι → GrBimod A B)

/-- The direct sum `⊕_i M_i` of a finite family of graded bimodules: carrier `∀ i, M i`,
componentwise actions, `(⊕_i M_i)_d = ∏_i (M_i)_d`. -/
noncomputable def directSum : GrBimod A B where
  carrier := ∀ i, M i
  lact := piAlgHom (fun i => M i) (fun i => (M i).lact)
  ract := piAlgHom (fun i => M i) (fun i => (M i).ract)
  lact_ract a b x := funext fun i => (M i).lact_ract a b (x i)
  deg d := Submodule.pi Set.univ (fun i => (M i).deg d)
  decomposition := decompositionOfProj _
    (fun d => LinearMap.pi fun i => (M i).proj d ∘ₗ LinearMap.proj i)
    (fun _ _ hx => funext fun i => proj_of_mem_same (hx i (Set.mem_univ i)))
    (fun _ _ _ hx hne => funext fun i => proj_of_mem_ne (hx i (Set.mem_univ i)) hne)
    (fun x => by
      rw [← Finset.univ_sum_single x]
      refine Submodule.sum_mem _ fun i _ => ?_
      induction x i using induction_on with
      | zero => simp
      | homogeneous d y hy =>
        refine Submodule.mem_iSup_of_mem d fun j _ => ?_
        by_cases h : j = i
        · subst h; simpa using hy
        · rw [Pi.single_eq_of_ne h]; exact zero_mem _
      | add y z hy hz => rw [Pi.single_add]; exact add_mem hy hz)
  lact_mem ha hx := fun i _ => (M i).lact_mem ha (hx i (Set.mem_univ i))
  ract_mem hb hx := fun i _ => (M i).ract_mem hb (hx i (Set.mem_univ i))

@[simp] lemma directSum_lact_apply (a : A) (x : ∀ i, M i) (i : ι) :
    (directSum M).lact a x i = (M i).lact a (x i) := rfl

@[simp] lemma directSum_ract_apply (b : B) (x : ∀ i, M i) (i : ι) :
    (directSum M).ract b x i = (M i).ract b (x i) := rfl

lemma mem_directSum_deg {d : ℤ} {x : ∀ i, M i} :
    x ∈ (directSum M).deg d ↔ ∀ i, x i ∈ (M i).deg d :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

/-- The inclusion `M_j → ⊕_i M_i` (of degree `0`). -/
noncomputable def directSumι (j : ι) : M j ⟶ directSum M :=
  Hom.mk₀ (LinearMap.single k (fun i => M i) j)
    ⟨fun a x => funext fun i =>
      (Pi.apply_single (fun i => ((M i).lact a : M i → M i)) (fun _ => map_zero _) j x i).symm,
     fun b x => funext fun i =>
      (Pi.apply_single (fun i => ((M i).ract b : M i → M i)) (fun _ => map_zero _) j x i).symm⟩
    (fun d x hx i _ => by
      show (Pi.single j x : ∀ i, M i) i ∈ (M i).deg d
      by_cases h : i = j
      · subst h; simpa using hx
      · rw [Pi.single_eq_of_ne h]; exact zero_mem _)

/-- The projection `⊕_i M_i → M_j` (of degree `0`). -/
noncomputable def directSumπ (j : ι) : directSum M ⟶ M j :=
  Hom.mk₀ (LinearMap.proj j) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (fun _ _ hx => hx j (Set.mem_univ j))

@[simp] lemma directSumι_toLin_apply (j : ι) (x : M j) :
    (directSumι M j).toLin x = Pi.single j x := rfl

@[simp] lemma directSumπ_toLin_apply (j : ι) (x : ∀ i, M i) :
    (directSumπ M j).toLin x = x j := rfl

lemma directSumι_isHomogeneous (j : ι) : (directSumι M j).IsHomogeneous 0 :=
  Hom.mk₀_isHomogeneous _ _ _

lemma directSumπ_isHomogeneous (j : ι) : (directSumπ M j).IsHomogeneous 0 :=
  Hom.mk₀_isHomogeneous _ _ _

@[simp] lemma directSum_ι_π_self (j : ι) : directSumι M j ≫ directSumπ M j = 𝟙 (M j) := by
  ext x
  simp

lemma directSum_ι_π_ne {j l : ι} (h : j ≠ l) : directSumι M j ≫ directSumπ M l = 0 := by
  ext x
  simp [Pi.single_eq_of_ne' h]

lemma directSum_total : ∑ j, directSumπ M j ≫ directSumι M j = 𝟙 (directSum M) := by
  ext x
  rw [sum_toLin', LinearMap.sum_apply]
  exact Finset.univ_sum_single x

/-- The bicone exhibiting `⊕_i M_i` as a biproduct. -/
@[simps]
noncomputable def directSumBicone : Bicone M where
  pt := directSum M
  π := directSumπ M
  ι := directSumι M
  ι_π j j' := by
    split_ifs with h
    · subst h; simp
    · exact directSum_ι_π_ne M h

/-- `⊕_i M_i` is a biproduct. -/
noncomputable def directSumBiconeIsBilimit : (directSumBicone M).IsBilimit :=
  isBilimitOfTotal _ (directSum_total M)

end DirectSum

instance : HasFiniteBiproducts (GrBimod A B) :=
  ⟨fun _ => ⟨fun F => HasBiproduct.mk
    ⟨directSumBicone F, isBilimitOfTotal _ (directSum_total F)⟩⟩⟩

/-! ### Bimodules from graded algebra maps -/

section OfAlgHoms

variable {C C' : GrAlg k}

/-- The graded `(A, B)`-bimodule `C`, for graded algebra maps `φ : A → C` and `ψ : B → C`:
`a · c · b = φ(a) c ψ(b)`, with the grading of `C`. -/
def ofAlgHoms (φ : GrAlg.Hom A C) (ψ : GrAlg.Hom B C) : GrBimod A B where
  carrier := C
  lact := (Algebra.lmul k C).comp φ.toAlgHom
  ract := (Algebra.lmul k C).comp ψ.toAlgHom
  lact_ract a b x := by
    show φ a * (ψ b * x) = ψ b * (φ a * x)
    exact mul_left_comm _ _ _
  deg := C.deg
  lact_mem ha hx := SetLike.GradedMul.mul_mem (φ.map_mem ha) hx
  ract_mem {i j b x} hb hx := by
    have := SetLike.GradedMul.mul_mem (ψ.map_mem hb) hx
    rwa [add_comm] at this

variable (φ : GrAlg.Hom A C) (ψ : GrAlg.Hom B C)

@[simp] lemma ofAlgHoms_lact_apply (a : A) (x : C) : (ofAlgHoms φ ψ).lact a x = φ a * x := rfl

@[simp] lemma ofAlgHoms_ract_apply (b : B) (x : C) : (ofAlgHoms φ ψ).ract b x = x * ψ b :=
  show ψ b * x = x * ψ b from mul_comm _ _

@[simp] lemma ofAlgHoms_deg (d : ℤ) : (ofAlgHoms φ ψ).deg d = C.deg d := rfl

/-- The regular bimodule `A` over itself (the unit for the tensor product). -/
def regular (A : GrAlg k) : GrBimod A A := ofAlgHoms (GrAlg.Hom.id A) (GrAlg.Hom.id A)

variable {φ ψ}

/-- For graded algebra maps `χ : C → C'`, `φ' : A → C'`, `ψ' : B → C'` with `χ ∘ φ = φ'` and
`χ ∘ ψ = ψ'`, the degree-`0` morphism `ofAlgHoms φ ψ ⟶ ofAlgHoms φ' ψ'` given by `χ`. -/
def ofAlgHomsMap {φ' : GrAlg.Hom A C'} {ψ' : GrAlg.Hom B C'} (χ : GrAlg.Hom C C')
    (hφ : ∀ a, χ (φ a) = φ' a) (hψ : ∀ b, χ (ψ b) = ψ' b) :
    ofAlgHoms φ ψ ⟶ ofAlgHoms φ' ψ' :=
  Hom.mk₀ (M := ofAlgHoms φ ψ) (N := ofAlgHoms φ' ψ') χ.toAlgHom.toLinearMap
    ⟨fun a (x : C) => by
      show χ (φ a * x) = φ' a * χ x
      rw [← hφ]; exact map_mul χ.toAlgHom _ _,
     fun b (x : C) => by
      show χ (ψ b * x) = ψ' b * χ x
      rw [← hψ]; exact map_mul χ.toAlgHom _ _⟩
    (fun _ _ hx => χ.map_mem hx)

@[simp] lemma ofAlgHomsMap_toLin_apply {φ' : GrAlg.Hom A C'} {ψ' : GrAlg.Hom B C'}
    (χ : GrAlg.Hom C C') (hφ : ∀ a, χ (φ a) = φ' a) (hψ : ∀ b, χ (ψ b) = ψ' b) (x : C) :
    (ofAlgHomsMap χ hφ hψ).toLin x = χ x := rfl

lemma ofAlgHomsMap_isHomogeneous {φ' : GrAlg.Hom A C'} {ψ' : GrAlg.Hom B C'}
    (χ : GrAlg.Hom C C') (hφ : ∀ a, χ (φ a) = φ' a) (hψ : ∀ b, χ (ψ b) = ψ' b) :
    (ofAlgHomsMap χ hφ hψ).IsHomogeneous 0 :=
  Hom.mk₀_isHomogeneous _ _ _

variable (φ ψ) in
/-- A graded algebra map `χ : C → C'` as a degree-`0` morphism
`ofAlgHoms φ ψ ⟶ ofAlgHoms (χ ∘ φ) (χ ∘ ψ)`. -/
def ofAlgHomsComp (χ : GrAlg.Hom C C') :
    ofAlgHoms φ ψ ⟶ ofAlgHoms (χ.comp φ) (χ.comp ψ) :=
  ofAlgHomsMap χ (fun _ => rfl) (fun _ => rfl)

variable (φ ψ)

/-- Multiplication by an element `c ∈ C`, as an endomorphism of `ofAlgHoms φ ψ`
(a finite sum of homogeneous morphisms, by the decomposition of `c`). -/
def mulEnd (c : C) : ofAlgHoms φ ψ ⟶ ofAlgHoms φ ψ :=
  ⟨LinearMap.mul k C c, by
    induction c using DirectSum.Decomposition.inductionOn C.deg with
    | zero => rw [map_zero]; exact zero_mem _
    | @homogeneous d c =>
      refine homDeg_le_homAll d ⟨⟨fun a (x : C) => ?_, fun b (x : C) => ?_⟩, fun i x hx => ?_⟩
      · show (c : C) * (φ a * x) = φ a * (c * x)
        exact mul_left_comm _ _ _
      · show (c : C) * (ψ b * x) = ψ b * (c * x)
        exact mul_left_comm _ _ _
      · have := SetLike.GradedMul.mul_mem c.2 hx
        rw [add_comm] at this
        exact this
    | add c c' hc hc' => rw [map_add]; exact add_mem hc hc'⟩

@[simp] lemma mulEnd_toLin_apply (c x : C) : (mulEnd φ ψ c).toLin x = c * x := rfl

lemma mulEnd_isHomogeneous {c : C} {d : ℤ} (hc : c ∈ C.deg d) :
    (mulEnd φ ψ c).IsHomogeneous d := fun i x hx => by
  have := SetLike.GradedMul.mul_mem hc hx
  rw [add_comm] at this
  exact this

/-- Multiplication by a homogeneous element `c ∈ C_d`, as an endomorphism of degree `d`. -/
def mulHom (c : C) (d : ℤ) (hc : c ∈ C.deg d) : ofAlgHoms φ ψ ⟶ ofAlgHoms φ ψ :=
  Hom.ofHomogeneous (M := ofAlgHoms φ ψ) (N := ofAlgHoms φ ψ) (LinearMap.mul k C c) d
    ⟨fun a (x : C) => show c * (φ a * x) = φ a * (c * x) from mul_left_comm _ _ _,
      fun b (x : C) => show c * (ψ b * x) = ψ b * (c * x) from mul_left_comm _ _ _⟩
    (mulEnd_isHomogeneous φ ψ hc)

lemma mulHom_eq_mulEnd (c : C) (d : ℤ) (hc : c ∈ C.deg d) : mulHom φ ψ c d hc = mulEnd φ ψ c :=
  rfl

lemma mulHom_isHomogeneous (c : C) (d : ℤ) (hc : c ∈ C.deg d) :
    (mulHom φ ψ c d hc).IsHomogeneous d :=
  mulEnd_isHomogeneous φ ψ hc

lemma mulEnd_add (c c' : C) : mulEnd φ ψ (c + c') = mulEnd φ ψ c + mulEnd φ ψ c' := by
  ext x; exact add_mul c c' x

lemma mulEnd_mul (c c' : C) : mulEnd φ ψ (c * c') = mulEnd φ ψ c' ≫ mulEnd φ ψ c := by
  ext x; exact mul_assoc c c' x

end OfAlgHoms

/-! ### Restriction of scalars -/

section Restrict

variable (φ : GrAlg.Hom A' A) (ψ : GrAlg.Hom B' B)

/-- Restriction of scalars along graded algebra maps `φ : A' → A` and `ψ : B' → B`. -/
def restrict (M : GrBimod A B) : GrBimod A' B' where
  carrier := M
  lact := M.lact.comp φ.toAlgHom
  ract := M.ract.comp ψ.toAlgHom
  lact_ract _ _ _ := M.lact_ract _ _ _
  deg := M.deg
  lact_mem ha hx := M.lact_mem (φ.map_mem ha) hx
  ract_mem hb hx := M.ract_mem (ψ.map_mem hb) hx

variable {M N : GrBimod A B}

@[simp] lemma restrict_lact_apply (a : A') (x : M) : (restrict φ ψ M).lact a x = M.lact (φ a) x :=
  rfl

@[simp] lemma restrict_ract_apply (b : B') (x : M) : (restrict φ ψ M).ract b x = M.ract (ψ b) x :=
  rfl

@[simp] lemma restrict_deg (d : ℤ) : (restrict φ ψ M).deg d = M.deg d := rfl

/-- The morphism `restrict φ ψ M ⟶ restrict φ ψ N` induced by `f` (same underlying map). -/
def restrictMap (f : M ⟶ N) : restrict φ ψ M ⟶ restrict φ ψ N :=
  ⟨f.toLin, mem_homAll_of_homDeg (M := M) (N := N) (M' := restrict φ ψ M) (N' := restrict φ ψ N)
    LinearMap.id id
    (fun _ _ hg => ⟨⟨fun a x => hg.1.1 (φ a) x, fun b x => hg.1.2 (ψ b) x⟩, hg.2⟩) f.mem⟩

@[simp] lemma restrictMap_toLin (f : M ⟶ N) : (restrictMap φ ψ f).toLin = f.toLin := rfl

lemma restrictMap_isHomogeneous {f : M ⟶ N} {d : ℤ} (hf : f.IsHomogeneous d) :
    (restrictMap φ ψ f).IsHomogeneous d := hf

/-- Restriction of scalars as a functor `GrBimod A B ⥤ GrBimod A' B'`. -/
@[simps]
def restrictFunctor : GrBimod A B ⥤ GrBimod A' B' where
  obj M := restrict φ ψ M
  map f := restrictMap φ ψ f

instance : (restrictFunctor φ ψ).Additive where
  map_add := rfl
instance : (restrictFunctor φ ψ).Linear k where
  map_smul _ _ := rfl

instance : (restrictFunctor φ ψ).Faithful where
  map_injective h := by
    have := congrArg Hom.toLin h
    exact Hom.ext this

end Restrict

end GrBimod

/-! ### The same constructions in `GrBimod₀` -/

namespace GrBimod₀

open GrBimod

variable {A B A' B' : GrAlg k}

lemma isZero_zeroObj (A B : GrAlg k) : IsZero (of (zeroObj A B)) :=
  (IsZero.iff_id_eq_zero _).2
    (Hom.ext (hom_ext_apply fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _))

instance : HasZeroObject (GrBimod₀ A B) := ⟨⟨of (zeroObj A B), isZero_zeroObj A B⟩⟩

/-! #### Shifts -/

/-- The grading shift `{t}` as an endofunctor of `GrBimod₀ A B`. -/
@[simps]
noncomputable def shiftFunctor (t : ℤ) : GrBimod₀ A B ⥤ GrBimod₀ A B where
  obj M := of (M.obj.shift t)
  map f := homMk (shiftMap f.hom t) (shiftMap_isHomogeneous f.isHomogeneous t)

instance (t : ℤ) : (shiftFunctor (A := A) (B := B) t).Additive where
  map_add := rfl
instance (t : ℤ) : (shiftFunctor (A := A) (B := B) t).Linear k where
  map_smul _ _ := rfl

lemma shiftFunctor_comp_toGrBimod (t : ℤ) :
    shiftFunctor (A := A) (B := B) t ⋙ toGrBimod = toGrBimod ⋙ GrBimod.shiftFunctor t := rfl

variable (A B)

/-- The natural isomorphism `{0} ≅ 𝟭` in `GrBimod₀ A B`. -/
noncomputable def shiftFunctorZero : shiftFunctor (A := A) (B := B) 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => isoMk M.obj.shiftZeroIso M.obj.shiftZeroIso_hom_isHomogeneous)
    (fun _ => by ext; rfl)

/-- The natural isomorphism `{t} ⋙ {s} ≅ {s + t}` in `GrBimod₀ A B`. -/
noncomputable def shiftFunctorAdd (s t : ℤ) :
    shiftFunctor (A := A) (B := B) t ⋙ shiftFunctor s ≅ shiftFunctor (s + t) :=
  NatIso.ofComponents
    (fun M => isoMk (M.obj.shiftAddIso s t) (M.obj.shiftAddIso_hom_isHomogeneous s t))
    (fun _ => by ext; rfl)

variable {A B}

/-! #### Biproducts -/

/-- The binary bicone `M ← M ⊕ N → N` in `GrBimod₀ A B`. -/
@[simps]
noncomputable def biprodBicone (M N : GrBimod₀ A B) : BinaryBicone M N where
  pt := of (GrBimod.biprod M.obj N.obj)
  fst := homMk (biprodFst M.obj N.obj) (biprodFst_isHomogeneous _ _)
  snd := homMk (biprodSnd M.obj N.obj) (biprodSnd_isHomogeneous _ _)
  inl := homMk (biprodInl M.obj N.obj) (biprodInl_isHomogeneous _ _)
  inr := homMk (biprodInr M.obj N.obj) (biprodInr_isHomogeneous _ _)
  inl_fst := Hom.ext (biprodInl_fst _ _)
  inl_snd := Hom.ext (biprodInl_snd _ _)
  inr_fst := Hom.ext (biprodInr_fst _ _)
  inr_snd := Hom.ext (biprodInr_snd _ _)

lemma biprod_total (M N : GrBimod₀ A B) :
    (biprodBicone M N).fst ≫ (biprodBicone M N).inl +
      (biprodBicone M N).snd ≫ (biprodBicone M N).inr = 𝟙 _ :=
  Hom.ext (GrBimod.biprod_total M.obj N.obj)

instance : HasBinaryBiproducts (GrBimod₀ A B) :=
  ⟨fun M N => hasBinaryBiproduct_of_total (biprodBicone M N) (biprod_total M N)⟩

/-- The bicone exhibiting `⊕_i M_i` as a biproduct in `GrBimod₀ A B`. -/
@[simps]
noncomputable def directSumBicone {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → GrBimod₀ A B) : Bicone M where
  pt := of (GrBimod.directSum fun i => (M i).obj)
  π j := homMk (directSumπ (fun i => (M i).obj) j) (directSumπ_isHomogeneous _ j)
  ι j := homMk (directSumι (fun i => (M i).obj) j) (directSumι_isHomogeneous _ j)
  ι_π j j' := by
    split_ifs with h
    · subst h; exact Hom.ext (directSum_ι_π_self _ j)
    · exact Hom.ext (directSum_ι_π_ne _ h)

lemma directSum_total {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → GrBimod₀ A B) :
    ∑ j, (directSumBicone M).π j ≫ (directSumBicone M).ι j = 𝟙 _ :=
  Hom.ext (by rw [sum_hom]; exact GrBimod.directSum_total _)

instance : HasFiniteBiproducts (GrBimod₀ A B) :=
  ⟨fun _ => ⟨fun F => HasBiproduct.mk
    ⟨directSumBicone F, isBilimitOfTotal _ (directSum_total F)⟩⟩⟩

/-! #### Restriction of scalars -/

/-- Restriction of scalars as a functor `GrBimod₀ A B ⥤ GrBimod₀ A' B'`. -/
@[simps]
def restrictFunctor (φ : GrAlg.Hom A' A) (ψ : GrAlg.Hom B' B) :
    GrBimod₀ A B ⥤ GrBimod₀ A' B' where
  obj M := of (restrict φ ψ M.obj)
  map f := homMk (restrictMap φ ψ f.hom) (restrictMap_isHomogeneous φ ψ f.isHomogeneous)

end GrBimod₀

end CatSW

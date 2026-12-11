/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.Constructions
public import Mathlib.Algebra.Algebra.Pi

/-!
# Finite products of graded algebras

Definition 4.2 (R1) of the paper describes a category `𝒱 = ⨁_λ 𝒱_λ` split into weight spaces.
For the categories of graded bimodules used in the paper, this is formalized by working over
the finite product `∏_λ A_λ` of the graded algebras of the weights: a bimodule over the product
splits canonically into its weight pieces (the images of the central idempotents).

* `GrAlg.pi A` : the product `∏_i A_i` of a finite family of graded algebras, graded
  componentwise, with the projections `GrAlg.pi.proj A i` and the central orthogonal idempotents
  `GrAlg.pi.idem A i = Pi.single i 1`;
* `GrBimod.inflate A i N` : an `(A_i, B)`-bimodule seen as a `(∏ A, B)`-bimodule (through the
  projection), as a fully faithful functor `GrBimod.inflateFunctor A i`; the symmetric
  construction `GrBimod.inflateRight` on the right;
* `GrBimod.piece M i` : the `i`-th weight piece `e_i M` of a `(∏ A, B)`-bimodule `M`, an
  `(A_i, B)`-bimodule, and the degree `0` isomorphism `GrBimod.pieceIso M : M ≅ ⨁_i inflate (piece M i)`;
* `piece (inflate A i N) i ≅ N`, `piece (inflate A i N) j = 0` for `j ≠ i`, and the vanishing of
  morphisms `inflate A i N ⟶ inflate A j N'` for `i ≠ j`.
-/

@[expose] public section

open CategoryTheory Limits

namespace CatSW

universe u

variable {k : Type u} [CommRing k]

namespace GrAlg

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → GrAlg k)

/-- The componentwise grading of the product `∏_i A_i`. -/
def piDeg (d : ℤ) : Submodule k (∀ i, A i) := Submodule.pi Set.univ fun i => (A i).deg d

omit [Fintype ι] [DecidableEq ι] in
variable {A} in
lemma mem_piDeg {d : ℤ} {a : ∀ i, A i} : a ∈ piDeg A d ↔ ∀ i, a i ∈ (A i).deg d :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

instance piDeg.gradedMonoid : SetLike.GradedMonoid (piDeg A) where
  one_mem := mem_piDeg.2 fun _ => SetLike.GradedOne.one_mem
  mul_mem := fun _ _ _ _ ha hb => mem_piDeg.2 fun l =>
    SetLike.GradedMul.mul_mem (mem_piDeg.1 ha l) (mem_piDeg.1 hb l)

/-- The componentwise decomposition of `∏_i A_i`. -/
@[instance_reducible]
noncomputable def piDecomposition : DirectSum.Decomposition (piDeg A) :=
  GrBimod.decompositionOfProj (piDeg A)
    (fun d => LinearMap.pi fun i => GradedAlgebra.proj (A i).deg d ∘ₗ LinearMap.proj i)
    (fun d x hx => funext fun i => by
      simp [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ (mem_piDeg.1 hx i)])
    (fun d e x hx hne => funext fun i => by
      simp [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ (mem_piDeg.1 hx i) hne])
    (fun x => by
      rw [← Finset.univ_sum_single x]
      refine Submodule.sum_mem _ fun i _ => ?_
      refine DirectSum.Decomposition.inductionOn (A i).deg
        (motive := fun y => (Pi.single i y : ∀ j, A j) ∈ ⨆ d, piDeg A d) ?_ ?_ ?_ (x i)
      · simp
      · intro d y
        refine Submodule.mem_iSup_of_mem d (mem_piDeg.2 fun j => ?_)
        by_cases h : j = i
        · subst h; simp
        · rw [Pi.single_eq_of_ne h]; exact zero_mem _
      · intro y z hy hz
        rw [Pi.single_add]; exact add_mem hy hz)

/-- The product `∏_i A_i` of a finite family of graded algebras, graded componentwise:
`(∏_i A_i)_d = ∏_i (A_i)_d`. -/
noncomputable def pi : GrAlg k where
  carrier := ∀ i, A i
  deg := piDeg A
  gradedAlgebra :=
    { toDecomposition := piDecomposition A
      toGradedMonoid := piDeg.gradedMonoid A }

namespace pi

variable {A}

@[ext] lemma ext {a b : pi A} (h : ∀ i, a i = b i) : a = b := funext h

@[simp] lemma add_apply (a b : pi A) (i : ι) : (a + b) i = a i + b i := rfl
@[simp] lemma sub_apply (a b : pi A) (i : ι) : (a - b) i = a i - b i := rfl
@[simp] lemma neg_apply (a : pi A) (i : ι) : (-a) i = -a i := rfl
@[simp] lemma mul_apply (a b : pi A) (i : ι) : (a * b) i = a i * b i := rfl
@[simp] lemma zero_apply (i : ι) : (0 : pi A) i = 0 := rfl
@[simp] lemma one_apply (i : ι) : (1 : pi A) i = 1 := rfl
@[simp] lemma smul_apply (c : k) (a : pi A) (i : ι) : (c • a) i = c • a i := rfl
@[simp] lemma algebraMap_apply (c : k) (i : ι) : (algebraMap k (pi A) c) i = algebraMap k (A i) c :=
  rfl
@[simp] lemma sum_apply {β : Type*} (s : Finset β) (f : β → pi A) (i : ι) :
    (∑ b ∈ s, f b) i = ∑ b ∈ s, f b i :=
  Finset.sum_apply i s (fun b => (f b : ∀ i, A i))

lemma deg_eq (d : ℤ) : (pi A).deg d = piDeg A d := rfl

lemma mem_deg {d : ℤ} {a : pi A} : a ∈ (pi A).deg d ↔ ∀ i, a i ∈ (A i).deg d := mem_piDeg

variable (A)

/-- The projection `∏_j A_j → A_i`, a homomorphism of graded algebras. -/
def proj (i : ι) : GrAlg.Hom (pi A) (A i) :=
  ⟨Pi.evalAlgHom k (fun i => A i) i, fun ha => mem_deg.1 ha i⟩

@[simp] lemma proj_apply (i : ι) (a : pi A) : proj A i a = a i := rfl

/-- The element `Pi.single i b` of `∏_j A_j`, for `b : A_i`. -/
def single (i : ι) (b : A i) : pi A := (Pi.single i b : ∀ j, A j)

/-- The central idempotent `e_i = Pi.single i 1` of `∏_j A_j`. -/
def idem (i : ι) : pi A := single A i 1

variable {A}

@[simp] lemma single_apply_self (i : ι) (b : A i) : single A i b i = b := Pi.single_eq_same i _

lemma single_apply_ne {i j : ι} (h : j ≠ i) (b : A i) : single A i b j = 0 :=
  Pi.single_eq_of_ne h _

@[simp] lemma single_zero (i : ι) : single A i 0 = 0 := Pi.single_zero i

lemma single_add (i : ι) (b c : A i) : single A i (b + c) = single A i b + single A i c := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [single_apply_ne h]

lemma single_smul (i : ι) (c : k) (b : A i) : single A i (c • b) = c • single A i b := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [single_apply_ne h]

lemma single_mul_single (i : ι) (b c : A i) :
    single A i b * single A i c = single A i (b * c) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [single_apply_ne h]

@[simp] lemma idem_apply_self (i : ι) : idem A i i = 1 := single_apply_self i _

lemma idem_apply_ne {i j : ι} (h : j ≠ i) : idem A i j = 0 := single_apply_ne h _

lemma single_one (i : ι) : single A i 1 = idem A i := rfl

lemma mul_idem (a : pi A) (i : ι) : a * idem A i = single A i (a i) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [idem_apply_ne h, single_apply_ne h]

lemma idem_mul (a : pi A) (i : ι) : idem A i * a = single A i (a i) := by
  rw [mul_comm, mul_idem]

@[simp] lemma idem_mul_idem (i : ι) : idem A i * idem A i = idem A i := by
  rw [mul_idem, idem_apply_self]; rfl

lemma idem_mul_idem_ne {i j : ι} (h : i ≠ j) : idem A i * idem A j = 0 := by
  rw [mul_idem, idem_apply_ne (Ne.symm h), single_zero]

@[simp] lemma sum_idem : ∑ i, idem A i = 1 := by
  ext j
  rw [sum_apply, Finset.sum_eq_single j (fun b _ hb => idem_apply_ne (Ne.symm hb))
    (fun h => absurd (Finset.mem_univ j) h)]
  simp

lemma single_mem_deg {i : ι} {d : ℤ} {b : A i} (hb : b ∈ (A i).deg d) :
    single A i b ∈ (pi A).deg d := by
  rw [mem_deg]
  intro j
  by_cases h : j = i
  · subst h; simpa using hb
  · rw [single_apply_ne h]; exact zero_mem _

lemma idem_mem_deg_zero (i : ι) : idem A i ∈ (pi A).deg 0 :=
  single_mem_deg SetLike.GradedOne.one_mem

lemma idem_mul_single (i : ι) (b : A i) : idem A i * single A i b = single A i b := by
  rw [idem_mul]; simp

lemma single_algebraMap (i : ι) (c : k) : single A i (algebraMap k (A i) c) = c • idem A i := by
  rw [Algebra.algebraMap_eq_smul_one, single_smul, single_one]

end pi

end GrAlg

namespace GrBimod

open GrAlg

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → GrAlg k} {B : GrAlg k}

lemma lact_mul_apply {A' B' : GrAlg k} (M : GrBimod A' B') (a b : A') (x : M) :
    M.lact (a * b) x = M.lact a (M.lact b x) := by
  rw [map_mul]; rfl

lemma ract_mul_apply {A' B' : GrAlg k} (M : GrBimod A' B') (a b : B') (x : M) :
    M.ract (a * b) x = M.ract a (M.ract b x) := by
  rw [map_mul]; rfl

/-! ### Inflation along a projection -/

section Inflate

variable (A) (i : ι)

/-- An `(A_i, B)`-bimodule, seen as a `(∏_j A_j, B)`-bimodule through the projection
`∏_j A_j → A_i`. -/
noncomputable abbrev inflate (N : GrBimod (A i) B) : GrBimod (GrAlg.pi A) B :=
  restrict (GrAlg.pi.proj A i) (GrAlg.Hom.id B) N

variable {A i}

@[simp] lemma inflate_lact_apply (N : GrBimod (A i) B) (a : GrAlg.pi A) (x : inflate A i N) :
    (inflate A i N).lact a x = N.lact (a i) x := rfl

@[simp] lemma inflate_ract_apply (N : GrBimod (A i) B) (b : B) (x : inflate A i N) :
    (inflate A i N).ract b x = N.ract b x := rfl

@[simp] lemma inflate_deg (N : GrBimod (A i) B) (d : ℤ) : (inflate A i N).deg d = N.deg d := rfl

/-- The morphisms `inflate N ⟶ inflate N'` are the morphisms `N ⟶ N'` (same linear maps). -/
noncomputable def inflateHomEquiv {N N' : GrBimod (A i) B} : (inflate A i N ⟶ inflate A i N') ≃ (N ⟶ N') where
  toFun f := ⟨f.toLin, mem_homAll_of_homDeg (M := inflate A i N) (N := inflate A i N')
    (M' := N) (N' := N') LinearMap.id id
    (fun _ g hg => ⟨⟨fun b x => by
        have := hg.1.1 (GrAlg.pi.single A i b) x
        change g (N.lact (GrAlg.pi.single A i b i) x) =
          N'.lact (GrAlg.pi.single A i b i) (g x) at this
        rw [GrAlg.pi.single_apply_self] at this
        exact this, fun b x => hg.1.2 b x⟩, hg.2⟩) f.mem⟩
  invFun g := restrictMap _ _ g
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma inflateHomEquiv_toLin {N N' : GrBimod (A i) B} (f : inflate A i N ⟶ inflate A i N') :
    (inflateHomEquiv f).toLin = f.toLin := rfl

@[simp] lemma inflateHomEquiv_symm_toLin {N N' : GrBimod (A i) B} (g : N ⟶ N') :
    (inflateHomEquiv.symm g : inflate A i N ⟶ inflate A i N').toLin = g.toLin := rfl

lemma inflateHomEquiv_isHomogeneous {N N' : GrBimod (A i) B} {f : inflate A i N ⟶ inflate A i N'}
    {d : ℤ} : (inflateHomEquiv f).IsHomogeneous d ↔ f.IsHomogeneous d := Iff.rfl

variable (A i B)

/-- Inflation as a functor `GrBimod (A i) B ⥤ GrBimod (∏ A) B`. -/
@[simps!]
noncomputable def inflateFunctor : GrBimod (A i) B ⥤ GrBimod (GrAlg.pi A) B :=
  restrictFunctor (GrAlg.pi.proj A i) (GrAlg.Hom.id B)

instance : (inflateFunctor A B i).Additive where
  map_add := rfl

instance : (inflateFunctor A B i).Linear k where
  map_smul _ _ := rfl

instance : (inflateFunctor A B i).Faithful where
  map_injective h := by
    have := congrArg Hom.toLin h
    exact Hom.ext this

instance : (inflateFunctor A B i).Full where
  map_surjective f := ⟨inflateHomEquiv f, rfl⟩

/-- Inflation is fully faithful. -/
noncomputable def inflateFullyFaithful : (inflateFunctor A B i).FullyFaithful :=
  .ofFullyFaithful _

variable {A i B}

/-- Morphisms between inflations from different factors vanish. -/
lemma inflate_hom_eq_zero {j : ι} (hij : i ≠ j) {N : GrBimod (A i) B} {N' : GrBimod (A j) B}
    (f : inflate A i N ⟶ inflate A j N') : f = 0 := by
  ext x
  have hx : (inflate A i N).lact (GrAlg.pi.idem A i) x = x := by
    rw [inflate_lact_apply, GrAlg.pi.idem_apply_self, map_one]; rfl
  rw [← hx, Hom.map_lact]
  show N'.lact (GrAlg.pi.idem A i j) (f.toLin x) = 0
  rw [GrAlg.pi.idem_apply_ne (Ne.symm hij), map_zero]; rfl

end Inflate

/-! ### Inflation on the right -/

section InflateRight

variable (A) (i : ι) {C : GrAlg k}

/-- A `(C, A_i)`-bimodule, seen as a `(C, ∏_j A_j)`-bimodule through the projection. -/
noncomputable abbrev inflateRight (N : GrBimod C (A i)) : GrBimod C (GrAlg.pi A) :=
  restrict (GrAlg.Hom.id C) (GrAlg.pi.proj A i) N

variable {A i}

@[simp] lemma inflateRight_lact_apply (N : GrBimod C (A i)) (c : C) (x : inflateRight A i N) :
    (inflateRight A i N).lact c x = N.lact c x := rfl

@[simp] lemma inflateRight_ract_apply (N : GrBimod C (A i)) (a : GrAlg.pi A) (x : inflateRight A i N) :
    (inflateRight A i N).ract a x = N.ract (a i) x := rfl

@[simp] lemma inflateRight_deg (N : GrBimod C (A i)) (d : ℤ) :
    (inflateRight A i N).deg d = N.deg d := rfl

/-- The morphisms `inflateRight N ⟶ inflateRight N'` are the morphisms `N ⟶ N'`. -/
noncomputable def inflateRightHomEquiv {N N' : GrBimod C (A i)} :
    (inflateRight A i N ⟶ inflateRight A i N') ≃ (N ⟶ N') where
  toFun f := ⟨f.toLin, mem_homAll_of_homDeg (M := inflateRight A i N) (N := inflateRight A i N')
    (M' := N) (N' := N') LinearMap.id id
    (fun _ g hg => ⟨⟨fun c x => hg.1.1 c x, fun b x => by
        have := hg.1.2 (GrAlg.pi.single A i b) x
        change g (N.ract (GrAlg.pi.single A i b i) x) =
          N'.ract (GrAlg.pi.single A i b i) (g x) at this
        rw [GrAlg.pi.single_apply_self] at this
        exact this⟩, hg.2⟩) f.mem⟩
  invFun g := restrictMap _ _ g
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma inflateRightHomEquiv_toLin {N N' : GrBimod C (A i)}
    (f : inflateRight A i N ⟶ inflateRight A i N') : (inflateRightHomEquiv f).toLin = f.toLin :=
  rfl

variable (A i C)

/-- Inflation on the right as a functor `GrBimod C (A i) ⥤ GrBimod C (∏ A)`. -/
@[simps!]
noncomputable def inflateRightFunctor : GrBimod C (A i) ⥤ GrBimod C (GrAlg.pi A) :=
  restrictFunctor (GrAlg.Hom.id C) (GrAlg.pi.proj A i)

instance : (inflateRightFunctor A i C).Additive where
  map_add := rfl

instance : (inflateRightFunctor A i C).Linear k where
  map_smul _ _ := rfl

instance : (inflateRightFunctor A i C).Faithful where
  map_injective h := by
    have := congrArg Hom.toLin h
    exact Hom.ext this

instance : (inflateRightFunctor A i C).Full where
  map_surjective f := ⟨inflateRightHomEquiv f, rfl⟩

/-- Inflation on the right is fully faithful. -/
noncomputable def inflateRightFullyFaithful : (inflateRightFunctor A i C).FullyFaithful :=
  .ofFullyFaithful _

end InflateRight

/-! ### Weight pieces -/

section Piece

variable (M : GrBimod (GrAlg.pi A) B) (i : ι)

/-- The `i`-th weight piece `e_i M = {x | e_i x = x}` of `M`, as a `k`-submodule. -/
noncomputable def pieceSub : Submodule k M where
  carrier := {x | M.lact (GrAlg.pi.idem A i) x = x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hx, hy]
  zero_mem' := map_zero _
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hx]

variable {M i}

lemma mem_pieceSub {x : M} : x ∈ pieceSub M i ↔ M.lact (GrAlg.pi.idem A i) x = x := Iff.rfl

variable (M i)

lemma lact_idem_mem (x : M) : M.lact (GrAlg.pi.idem A i) x ∈ pieceSub M i := by
  rw [mem_pieceSub, ← lact_mul_apply, GrAlg.pi.idem_mul_idem]

lemma lact_single_mem (b : A i) (x : M) : M.lact (GrAlg.pi.single A i b) x ∈ pieceSub M i := by
  rw [mem_pieceSub, ← lact_mul_apply, GrAlg.pi.idem_mul_single]

lemma lact_idem_isHomogeneousOfDegree :
    IsHomogeneousOfDegree M M (M.lact (GrAlg.pi.idem A i)) 0 := fun d x hx => by
  have := M.lact_mem (GrAlg.pi.idem_mem_deg_zero i) hx
  rwa [zero_add, ← add_zero d] at this

lemma proj_mem_pieceSub (d : ℤ) {x : M} (hx : x ∈ pieceSub M i) : M.proj d x ∈ pieceSub M i := by
  rw [mem_pieceSub]
  have := proj_map_of_isHomogeneousOfDegree (lact_idem_isHomogeneousOfDegree M i) d x
  rw [add_zero, mem_pieceSub.1 hx] at this
  exact this.symm

/-- The action of `A_i` on the `i`-th piece, through `b ↦ Pi.single i b`. -/
noncomputable def pieceLact : A i →ₐ[k] Module.End k (pieceSub M i) where
  toFun b := (M.lact (GrAlg.pi.single A i b)).restrict fun x _ => lact_single_mem M i b x
  map_one' := LinearMap.ext fun x => Subtype.ext x.2
  map_mul' b c := LinearMap.ext fun x => Subtype.ext (by
    show M.lact (GrAlg.pi.single A i (b * c)) x = M.lact (GrAlg.pi.single A i b)
      (M.lact (GrAlg.pi.single A i c) x)
    rw [← lact_mul_apply, GrAlg.pi.single_mul_single])
  map_zero' := LinearMap.ext fun x => Subtype.ext (by
    show M.lact (GrAlg.pi.single A i 0) x = 0
    rw [GrAlg.pi.single_zero, map_zero]; rfl)
  map_add' b c := LinearMap.ext fun x => Subtype.ext (by
    show M.lact (GrAlg.pi.single A i (b + c)) x = M.lact (GrAlg.pi.single A i b) x +
      M.lact (GrAlg.pi.single A i c) x
    rw [GrAlg.pi.single_add, map_add]; rfl)
  commutes' c := LinearMap.ext fun x => Subtype.ext (by
    show M.lact (GrAlg.pi.single A i (algebraMap k (A i) c)) x = c • (x : M)
    rw [GrAlg.pi.single_algebraMap, map_smul, LinearMap.smul_apply, mem_pieceSub.1 x.2])

/-- The action of `B` on the `i`-th piece. -/
noncomputable def pieceRact : B →ₐ[k] Module.End k (pieceSub M i) where
  toFun b := (M.ract b).restrict fun x hx => by
    rw [mem_pieceSub, M.lact_ract, mem_pieceSub.1 hx]
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    show M.ract 1 x = x
    rw [map_one]; rfl)
  map_mul' b c := LinearMap.ext fun x => Subtype.ext (ract_mul_apply M b c x)
  map_zero' := LinearMap.ext fun x => Subtype.ext (by
    show M.ract 0 x = 0
    rw [map_zero]; rfl)
  map_add' b c := LinearMap.ext fun x => Subtype.ext (by
    show M.ract (b + c) x = M.ract b x + M.ract c x
    rw [map_add]; rfl)
  commutes' c := LinearMap.ext fun x => Subtype.ext (by
    show M.ract (algebraMap k B c) x = c • (x : M)
    rw [AlgHom.commutes]; rfl)

/-- The `i`-th weight piece `e_i M` of a `(∏_j A_j, B)`-bimodule `M`: an `(A_i, B)`-bimodule,
with `A_i` acting through `b ↦ Pi.single i b`. -/
noncomputable def piece : GrBimod (A i) B where
  carrier := pieceSub M i
  lact := pieceLact M i
  ract := pieceRact M i
  lact_ract _ _ x := Subtype.ext (M.lact_ract _ _ (x : M))
  deg d := (M.deg d).comap (pieceSub M i).subtype
  decomposition := decompositionOfProj _
    (fun d => (M.proj d).restrict fun x hx => proj_mem_pieceSub M i d hx)
    (fun _ _ hx => Subtype.ext (proj_of_mem_same hx))
    (fun _ _ _ hx hne => Subtype.ext (proj_of_mem_ne hx hne))
    (fun x => by
      classical
      have hsum : x = ∑ d ∈ (DirectSum.decompose M.deg (x : M)).support,
          (⟨M.proj d x, proj_mem_pieceSub M i d x.2⟩ : pieceSub M i) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact (DirectSum.sum_support_decompose M.deg (x : M)).symm
      rw [hsum]
      exact Submodule.sum_mem _ fun d _ => Submodule.mem_iSup_of_mem d (M.proj_mem d (x : M)))
  lact_mem hb hx := M.lact_mem (GrAlg.pi.single_mem_deg hb) hx
  ract_mem hb hx := M.ract_mem hb hx

variable {M i}

/-- The underlying element of `M` of an element of the piece `e_i M`. -/
noncomputable def pieceVal : piece M i →ₗ[k] M := (pieceSub M i).subtype

/-- An element of `M` fixed by `e_i`, as an element of the piece `e_i M`. -/
noncomputable def pieceMk (x : M) (hx : x ∈ pieceSub M i) : piece M i := (⟨x, hx⟩ : pieceSub M i)

@[simp] lemma pieceVal_mk (x : M) (hx : x ∈ pieceSub M i) : pieceVal (pieceMk x hx) = x := rfl

@[simp] lemma pieceMk_val (x : piece M i) : pieceMk (pieceVal x) (Subtype.prop (p := (· ∈ pieceSub M i)) x) = x :=
  rfl

lemma pieceVal_mem (x : piece M i) : pieceVal x ∈ pieceSub M i :=
  Subtype.prop (p := (· ∈ pieceSub M i)) x

lemma pieceVal_injective : Function.Injective (pieceVal : piece M i → M) :=
  Subtype.val_injective (p := (· ∈ pieceSub M i))

@[ext] lemma piece_ext {x y : piece M i} (h : pieceVal x = pieceVal y) : x = y :=
  pieceVal_injective h

@[simp] lemma pieceVal_lact (b : A i) (x : piece M i) :
    pieceVal ((piece M i).lact b x) = M.lact (GrAlg.pi.single A i b) (pieceVal x) := rfl

@[simp] lemma pieceVal_ract (b : B) (x : piece M i) :
    pieceVal ((piece M i).ract b x) = M.ract b (pieceVal x) := rfl

lemma mem_piece_deg {d : ℤ} {x : piece M i} : x ∈ (piece M i).deg d ↔ pieceVal x ∈ M.deg d :=
  Iff.rfl

variable (M)

/-- The linear isomorphism `M ≃ ⨁_i e_i M`, `x ↦ (e_i x)_i`. -/
noncomputable def pieceEquiv :
    M ≃ₗ[k] (directSum fun i => inflate A i (piece M i)) where
  toFun x := fun i => pieceMk (M.lact (GrAlg.pi.idem A i) x) (lact_idem_mem M i x)
  map_add' x y := funext fun i => piece_ext (by
    show M.lact _ (x + y) = M.lact _ x + M.lact _ y
    exact map_add _ x y)
  map_smul' c x := funext fun i => piece_ext (by
    show M.lact _ (c • x) = c • M.lact _ x
    exact map_smul _ c x)
  invFun y := ∑ i, pieceVal ((y : ∀ j, piece M j) i)
  left_inv x := by
    show ∑ i, M.lact (GrAlg.pi.idem A i) x = x
    rw [← LinearMap.sum_apply, ← map_sum, GrAlg.pi.sum_idem, map_one]; rfl
  right_inv y := funext fun j => piece_ext (by
    show M.lact (GrAlg.pi.idem A j) (∑ i, pieceVal ((y : ∀ j, piece M j) i)) =
      pieceVal ((y : ∀ j, piece M j) j)
    rw [map_sum, Finset.sum_eq_single j]
    · exact pieceVal_mem _
    · intro i _ hij
      rw [← mem_pieceSub.1 (pieceVal_mem ((y : ∀ j, piece M j) i)), ← lact_mul_apply,
        GrAlg.pi.idem_mul_idem_ne (Ne.symm hij), map_zero]; rfl
    · intro h; exact absurd (Finset.mem_univ j) h)

@[simp] lemma pieceEquiv_apply (x : M) (i : ι) :
    pieceVal ((pieceEquiv M x : ∀ j, piece M j) i) = M.lact (GrAlg.pi.idem A i) x := rfl

lemma pieceEquiv_symm_apply (y : directSum fun i => inflate A i (piece M i)) :
    (pieceEquiv M).symm y = ∑ i, pieceVal ((y : ∀ j, piece M j) i) := rfl

lemma pieceEquiv_isBimodMap : IsBimodMap M _ (pieceEquiv M).toLinearMap := by
  refine ⟨fun a x => funext fun i => piece_ext ?_, fun b x => funext fun i => piece_ext ?_⟩
  · show M.lact (GrAlg.pi.idem A i) (M.lact a x) =
      M.lact (GrAlg.pi.single A i (a i)) (M.lact (GrAlg.pi.idem A i) x)
    rw [← lact_mul_apply, ← lact_mul_apply, ← GrAlg.pi.idem_mul, mul_assoc, mul_comm a,
      ← mul_assoc, GrAlg.pi.idem_mul_idem]
  · show M.lact (GrAlg.pi.idem A i) (M.ract b x) = M.ract b (M.lact (GrAlg.pi.idem A i) x)
    exact M.lact_ract _ _ _

lemma pieceEquiv_isHomogeneousOfDegree :
    IsHomogeneousOfDegree M _ (pieceEquiv M).toLinearMap 0 := fun d x hx =>
  (mem_directSum_deg _).2 fun i => lact_idem_isHomogeneousOfDegree M i d x hx

/-- **Weight decomposition** (Definition 4.2 (R1), `𝒱 = ⨁_λ 𝒱_λ`): a `(∏_i A_i, B)`-bimodule is
the direct sum of the inflations of its weight pieces (an isomorphism of degree `0`). -/
noncomputable def pieceIso : M ≅ directSum fun i => inflate A i (piece M i) :=
  isoOfLinearEquiv (pieceEquiv M) (pieceEquiv_isBimodMap M) 0 (pieceEquiv_isHomogeneousOfDegree M)

lemma pieceIso_hom_isHomogeneous : (pieceIso M).hom.IsHomogeneous 0 :=
  isoOfLinearEquiv_hom_isHomogeneous _ _ _ _

lemma pieceIso_inv_isHomogeneous : (pieceIso M).inv.IsHomogeneous 0 := by
  have := Iso.inv_isHomogeneous (pieceIso M) (pieceIso_hom_isHomogeneous M)
  rwa [neg_zero] at this

@[simp] lemma pieceIso_hom_toLin : (pieceIso M).hom.toLin = (pieceEquiv M).toLinearMap := rfl

@[simp] lemma pieceIso_inv_toLin : (pieceIso M).inv.toLin = (pieceEquiv M).symm.toLinearMap := rfl

/-- The weight decomposition in the degree-zero category `GrBimod₀`. -/
noncomputable def pieceIso₀ :
    GrBimod₀.of M ≅ GrBimod₀.of (directSum fun i => inflate A i (piece M i)) :=
  GrBimod₀.isoMk (pieceIso M) (pieceIso_hom_isHomogeneous M)

/-! #### Pieces of inflations -/

variable (N : GrBimod (A i) B)

lemma mem_pieceSub_inflate_self (x : inflate A i N) : x ∈ pieceSub (inflate A i N) i := by
  rw [mem_pieceSub]
  change N.lact (GrAlg.pi.idem A i i) x = x
  rw [GrAlg.pi.idem_apply_self, map_one]; rfl

/-- The linear isomorphism `e_i (inflate A i N) ≃ N`. -/
noncomputable def pieceInflateEquiv : piece (inflate A i N) i ≃ₗ[k] N where
  toFun x := pieceVal x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := pieceMk (M := inflate A i N) x (mem_pieceSub_inflate_self N x)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `e_i (inflate A i N) ≅ N`, in degree `0`. -/
noncomputable def pieceInflateIso : piece (inflate A i N) i ≅ N :=
  isoOfLinearEquiv (pieceInflateEquiv N)
    ⟨fun b x => by
      change N.lact (GrAlg.pi.single A i b i) (pieceVal x) = N.lact b (pieceVal x)
      rw [GrAlg.pi.single_apply_self], fun _ _ => rfl⟩ 0
    (fun d x hx => by rw [add_zero]; exact hx)

lemma pieceInflateIso_hom_isHomogeneous : (pieceInflateIso N).hom.IsHomogeneous 0 :=
  isoOfLinearEquiv_hom_isHomogeneous _ _ _ _

@[simp] lemma pieceInflateIso_hom_apply (x : piece (inflate A i N) i) :
    (pieceInflateIso N).hom.toLin x = pieceVal x := rfl

@[simp] lemma pieceInflateIso_inv_apply (x : N) :
    pieceVal ((pieceInflateIso N).inv.toLin x) = x := rfl

lemma eq_zero_of_mem_pieceSub_inflate {j : ι} (hij : j ≠ i) {x : inflate A i N}
    (hx : x ∈ pieceSub (inflate A i N) j) : x = 0 := by
  rw [mem_pieceSub] at hx
  change N.lact (GrAlg.pi.idem A j i) x = x at hx
  rw [GrAlg.pi.idem_apply_ne (Ne.symm hij), map_zero] at hx
  exact hx.symm

lemma subsingleton_piece_inflate {j : ι} (hij : j ≠ i) :
    Subsingleton (piece (inflate A i N) j) :=
  ⟨fun x y => piece_ext ((eq_zero_of_mem_pieceSub_inflate N hij (pieceVal_mem x)).trans
    (eq_zero_of_mem_pieceSub_inflate N hij (pieceVal_mem y)).symm)⟩

/-- `e_j (inflate A i N) = 0` for `j ≠ i`. -/
lemma isZero_piece_inflate {j : ι} (hij : j ≠ i) : IsZero (piece (inflate A i N) j) := by
  have := subsingleton_piece_inflate N hij
  exact (IsZero.iff_id_eq_zero _).2 (hom_ext_apply fun x => Subsingleton.elim _ _)

end Piece

end GrBimod

end CatSW

/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.Category
public import CategoricalSchurWeyl.Graded.Tensor
public import CategoricalSchurWeyl.DoubleCentralizer.Bicategory

/-!
# The bicategory of graded bimodules

We package graded commutative `k`-algebras (`CatSW.GrAlg k`) and graded bimodules
(`CatSW.GrBimod A B`) into a Mathlib `Bicategory`.  This is the ambient bicategory of the
paper's 2-category `𝒮Bim` of singular Soergel bimodules (Section 3.2).  The paper "implicitly
works with a strictification of this bicategory"; we do *not* strictify, and keep the
associators and unitors.

* objects: graded commutative `k`-algebras `A`;
* 1-morphisms `A ⟶ B`: graded `(A, B)`-bimodules; composition `M ≫ N := M ⊗_B N`
  (`GrBimod.tensor`), identity `𝟙 A := A` (`GrBimod.regular' A`);
* 2-morphisms `M ⟶ N`: morphisms of `GrBimod A B`, i.e. finite sums of homogeneous bimodule
  maps of all degrees.

Mathlib's composition of 1-morphisms is diagrammatic, which matches the order of the tensor
product of bimodules: for `M : A ⟶ B` and `N : B ⟶ C`, `M ≫ N = M ⊗_B N`.

## Main declarations

* `GrBimod.tensorHom f g : tensor M N ⟶ tensor M' N'`, `GrBimod.whiskerLeft`,
  `GrBimod.whiskerRight`, with functoriality, `k`-bilinearity and degree lemmas;
* `GrBimod.associatorIso`, `GrBimod.leftUnitorIso`, `GrBimod.rightUnitorIso`: the structural
  isomorphisms (homogeneous of degree `0`), with their naturality;
* `GrAlg.instBicategory : Bicategory.{u, u+1} (GrAlg k)`, with simp lemmas computing the
  bicategorical operations on pure tensors;
* `PreadditiveBicategory (GrAlg k)`, `LinearBicategory k (GrAlg k)`;
* ext principles `GrAlg.hom₂_ext_comp`, `GrAlg.hom₂_ext_comp₃_left`, `GrAlg.hom₂_ext_comp₃_right`;
* degree bookkeeping `GrAlg.whiskerLeft_isHomogeneous`, `GrAlg.associator_hom_isHomogeneous`, ….
-/

@[expose] public section

open CategoryTheory

namespace CatSW

universe u

variable {k : Type u} [CommRing k]

namespace GrBimod

variable {A B C D E : GrAlg k}

/-! ### Ext principles for morphisms out of tensor products -/

section Ext

variable {M : GrBimod A B} {N : GrBimod B C} {P : GrBimod C D}

/-- Two morphisms out of `M ⊗_B N` are equal if they agree on all pure tensors. -/
lemma tensor_hom_ext {X : GrBimod A C} {f g : tensor M N ⟶ X}
    (h : ∀ m n, f.toLin (tmul m n) = g.toLin (tmul m n)) : f = g :=
  hom_ext (tensor_ext h)

/-- Two morphisms out of `(M ⊗_B N) ⊗_C P` are equal if they agree on all `(m ⊗ n) ⊗ p`. -/
lemma tensor_hom_ext₃_left {X : GrBimod A D} {f g : tensor (tensor M N) P ⟶ X}
    (h : ∀ m n p, f.toLin (tmul (tmul m n) p) = g.toLin (tmul (tmul m n) p)) : f = g :=
  hom_ext (tensor_ext₃_left h)

/-- Two morphisms out of `M ⊗_B (N ⊗_C P)` are equal if they agree on all `m ⊗ (n ⊗ p)`. -/
lemma tensor_hom_ext₃_right {X : GrBimod A D} {f g : tensor M (tensor N P) ⟶ X}
    (h : ∀ m n p, f.toLin (tmul m (tmul n p)) = g.toLin (tmul m (tmul n p))) : f = g :=
  hom_ext (tensor_ext₃_right h)

/-- Two morphisms out of `((M ⊗ N) ⊗ P) ⊗ Q` are equal if they agree on all
`((m ⊗ n) ⊗ p) ⊗ q`. -/
lemma tensor_hom_ext₄ {Q : GrBimod D E} {X : GrBimod A E}
    {f g : tensor (tensor (tensor M N) P) Q ⟶ X}
    (h : ∀ m n p q, f.toLin (tmul (tmul (tmul m n) p) q) = g.toLin (tmul (tmul (tmul m n) p) q)) :
    f = g :=
  hom_ext (tensor_ext₄ h)

end Ext

/-! ### Tensor product of morphisms and whiskerings -/

section TensorHom

variable {M M' M'' : GrBimod A B} {N N' N'' : GrBimod B C}

/-- The tensor product `f ⊗ g : M ⊗_B N ⟶ M' ⊗_B N'` of two morphisms of graded bimodules. -/
def tensorHom (f : M ⟶ M') (g : N ⟶ N') : tensor M N ⟶ tensor M' N' :=
  ⟨tensorMap f.toLin g.toLin (isBimodMap_of_mem_homAll f.mem).2 (isBimodMap_of_mem_homAll g.mem).1,
    tensorMap_mem_homAll f.mem g.mem⟩

@[simp] lemma tensorHom_toLin_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    (tensorHom f g).toLin (tmul m n) = tmul (f.toLin m) (g.toLin n) := rfl

variable (M) in
/-- Left whiskering `M ◁ g = 𝟙 M ⊗ g : M ⊗_B N ⟶ M ⊗_B N'`. -/
def whiskerLeft (g : N ⟶ N') : tensor M N ⟶ tensor M N' := tensorHom (𝟙 M) g

variable (N) in
/-- Right whiskering `f ▷ N = f ⊗ 𝟙 N : M ⊗_B N ⟶ M' ⊗_B N`. -/
def whiskerRight (f : M ⟶ M') : tensor M N ⟶ tensor M' N := tensorHom f (𝟙 N)

@[simp] lemma whiskerLeft_toLin_tmul (g : N ⟶ N') (m : M) (n : N) :
    (whiskerLeft M g).toLin (tmul m n) = tmul m (g.toLin n) := rfl

@[simp] lemma whiskerRight_toLin_tmul (f : M ⟶ M') (m : M) (n : N) :
    (whiskerRight N f).toLin (tmul m n) = tmul (f.toLin m) n := rfl

@[simp] lemma tensorHom_id : tensorHom (𝟙 M) (𝟙 N) = 𝟙 (tensor M N) :=
  tensor_hom_ext fun _ _ => rfl

lemma tensorHom_comp (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    tensorHom (f ≫ f') (g ≫ g') = tensorHom f g ≫ tensorHom f' g' :=
  tensor_hom_ext fun _ _ => rfl

lemma tensorHom_def (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom f g = whiskerRight N f ≫ whiskerLeft M' g :=
  tensor_hom_ext fun _ _ => rfl

lemma tensorHom_def' (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom f g = whiskerLeft M g ≫ whiskerRight N' f :=
  tensor_hom_ext fun _ _ => rfl

variable (M) in
@[simp] lemma whiskerLeft_id : whiskerLeft M (𝟙 N) = 𝟙 (tensor M N) := tensorHom_id

variable (M) in
lemma whiskerLeft_comp (g : N ⟶ N') (g' : N' ⟶ N'') :
    whiskerLeft M (g ≫ g') = whiskerLeft M g ≫ whiskerLeft M g' :=
  tensor_hom_ext fun _ _ => rfl

variable (N) in
@[simp] lemma whiskerRight_id : whiskerRight N (𝟙 M) = 𝟙 (tensor M N) := tensorHom_id

variable (N) in
lemma whiskerRight_comp (f : M ⟶ M') (f' : M' ⟶ M'') :
    whiskerRight N (f ≫ f') = whiskerRight N f ≫ whiskerRight N f' :=
  tensor_hom_ext fun _ _ => rfl

/-- The exchange law. -/
lemma whisker_exchange (f : M ⟶ M') (g : N ⟶ N') :
    whiskerLeft M g ≫ whiskerRight N' f = whiskerRight N f ≫ whiskerLeft M' g :=
  tensor_hom_ext fun _ _ => rfl

/-! #### Bilinearity -/

@[simp] lemma tensorHom_add_left (f f' : M ⟶ M') (g : N ⟶ N') :
    tensorHom (f + f') g = tensorHom f g + tensorHom f' g :=
  tensor_hom_ext fun m n => by simp [tmul_add_left]

@[simp] lemma tensorHom_add_right (f : M ⟶ M') (g g' : N ⟶ N') :
    tensorHom f (g + g') = tensorHom f g + tensorHom f g' :=
  tensor_hom_ext fun m n => by simp [tmul_add_right]

@[simp] lemma tensorHom_smul_left (c : k) (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom (c • f) g = c • tensorHom f g :=
  tensor_hom_ext fun m n => by simp [tmul_smul_left]

@[simp] lemma tensorHom_smul_right (c : k) (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom f (c • g) = c • tensorHom f g :=
  tensor_hom_ext fun m n => by simp [tmul_smul_right]

@[simp] lemma tensorHom_zero_left (g : N ⟶ N') : tensorHom (0 : M ⟶ M') g = 0 :=
  tensor_hom_ext fun m n => by simp

@[simp] lemma tensorHom_zero_right (f : M ⟶ M') : tensorHom f (0 : N ⟶ N') = 0 :=
  tensor_hom_ext fun m n => by simp

@[simp] lemma tensorHom_neg_left (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom (-f) g = -tensorHom f g :=
  tensor_hom_ext fun m n => by simp [tmul_neg_left]

@[simp] lemma tensorHom_neg_right (f : M ⟶ M') (g : N ⟶ N') :
    tensorHom f (-g) = -tensorHom f g :=
  tensor_hom_ext fun m n => by simp [tmul_neg_right]

@[simp] lemma tensorHom_sub_left (f f' : M ⟶ M') (g : N ⟶ N') :
    tensorHom (f - f') g = tensorHom f g - tensorHom f' g :=
  tensor_hom_ext fun m n => by simp [tmul_sub_left]

@[simp] lemma tensorHom_sub_right (f : M ⟶ M') (g g' : N ⟶ N') :
    tensorHom f (g - g') = tensorHom f g - tensorHom f g' :=
  tensor_hom_ext fun m n => by simp [tmul_sub_right]

variable (M) in
@[simp] lemma whiskerLeft_add (g g' : N ⟶ N') :
    whiskerLeft M (g + g') = whiskerLeft M g + whiskerLeft M g' := tensorHom_add_right _ _ _

variable (M) in
@[simp] lemma whiskerLeft_smul (c : k) (g : N ⟶ N') :
    whiskerLeft M (c • g) = c • whiskerLeft M g := tensorHom_smul_right _ _ _

variable (M) in
@[simp] lemma whiskerLeft_zero : whiskerLeft M (0 : N ⟶ N') = 0 := tensorHom_zero_right _

variable (N) in
@[simp] lemma whiskerRight_add (f f' : M ⟶ M') :
    whiskerRight N (f + f') = whiskerRight N f + whiskerRight N f' := tensorHom_add_left _ _ _

variable (N) in
@[simp] lemma whiskerRight_smul (c : k) (f : M ⟶ M') :
    whiskerRight N (c • f) = c • whiskerRight N f := tensorHom_smul_left _ _ _

variable (N) in
@[simp] lemma whiskerRight_zero : whiskerRight N (0 : M ⟶ M') = 0 := tensorHom_zero_left _

/-! #### Degrees -/

/-- If `f` and `g` are homogeneous of degrees `d` and `e`, then `f ⊗ g` is homogeneous of
degree `d + e`. -/
lemma tensorHom_isHomogeneous {f : M ⟶ M'} {g : N ⟶ N'} {d e : ℤ} (hf : f.IsHomogeneous d)
    (hg : g.IsHomogeneous e) : (tensorHom f g).IsHomogeneous (d + e) :=
  tensorMap_isHomogeneousOfDegree _ _ f.isBimodMap.2 g.isBimodMap.1 hf hg

variable (M) in
/-- Left whiskering preserves homogeneity of a given degree. -/
lemma whiskerLeft_isHomogeneous {g : N ⟶ N'} {e : ℤ} (hg : g.IsHomogeneous e) :
    (whiskerLeft M g).IsHomogeneous e := by
  have := tensorHom_isHomogeneous (Hom.isHomogeneous_id M) hg
  rwa [zero_add] at this

variable (N) in
/-- Right whiskering preserves homogeneity of a given degree. -/
lemma whiskerRight_isHomogeneous {f : M ⟶ M'} {d : ℤ} (hf : f.IsHomogeneous d) :
    (whiskerRight N f).IsHomogeneous d := by
  have := tensorHom_isHomogeneous hf (Hom.isHomogeneous_id N)
  rwa [add_zero] at this

end TensorHom

/-! ### The structural isomorphisms -/

section Structural

variable (M : GrBimod A B) (N : GrBimod B C) (P : GrBimod C D)

/-- The associator `(M ⊗_B N) ⊗_C P ≅ M ⊗_B (N ⊗_C P)` (homogeneous of degree `0`). -/
def associatorIso : tensor (tensor M N) P ≅ tensor M (tensor N P) :=
  isoOfLinearEquiv (assoc M N P) (assoc_isBimodMap M N P) 0 (assoc_isHomogeneousOfDegree M N P)

/-- The left unitor `A ⊗_A M ≅ M` (homogeneous of degree `0`). -/
def leftUnitorIso : tensor (regular' A) M ≅ M :=
  isoOfLinearEquiv (leftUnitor M) (leftUnitor_isBimodMap M) 0 (leftUnitor_isHomogeneousOfDegree M)

/-- The right unitor `M ⊗_B B ≅ M` (homogeneous of degree `0`). -/
def rightUnitorIso : tensor M (regular' B) ≅ M :=
  isoOfLinearEquiv (rightUnitor M) (rightUnitor_isBimodMap M) 0
    (rightUnitor_isHomogeneousOfDegree M)

variable {M N P}

@[simp] lemma associatorIso_hom_toLin_tmul (m : M) (n : N) (p : P) :
    (associatorIso M N P).hom.toLin (tmul (tmul m n) p) = tmul m (tmul n p) := rfl

@[simp] lemma associatorIso_inv_toLin_tmul (m : M) (n : N) (p : P) :
    (associatorIso M N P).inv.toLin (tmul m (tmul n p)) = tmul (tmul m n) p := rfl

@[simp] lemma leftUnitorIso_hom_toLin_tmul (a : A) (m : M) :
    (leftUnitorIso M).hom.toLin (tmul (M := regular' A) a m) = M.lact a m := rfl

@[simp] lemma leftUnitorIso_inv_toLin (m : M) :
    (leftUnitorIso M).inv.toLin m = tmul (1 : regular' A) m := rfl

@[simp] lemma rightUnitorIso_hom_toLin_tmul (m : M) (b : B) :
    (rightUnitorIso M).hom.toLin (tmul (N := regular' B) m b) = M.ract b m := rfl

@[simp] lemma rightUnitorIso_inv_toLin (m : M) :
    (rightUnitorIso M).inv.toLin m = tmul m (1 : regular' B) := rfl

variable (M N P)

lemma associatorIso_hom_isHomogeneous : (associatorIso M N P).hom.IsHomogeneous 0 :=
  assoc_isHomogeneousOfDegree M N P

lemma associatorIso_inv_isHomogeneous : (associatorIso M N P).inv.IsHomogeneous 0 :=
  assoc_symm_isHomogeneousOfDegree M N P

lemma leftUnitorIso_hom_isHomogeneous : (leftUnitorIso M).hom.IsHomogeneous 0 :=
  leftUnitor_isHomogeneousOfDegree M

lemma leftUnitorIso_inv_isHomogeneous : (leftUnitorIso M).inv.IsHomogeneous 0 :=
  leftUnitor_symm_isHomogeneousOfDegree M

lemma rightUnitorIso_hom_isHomogeneous : (rightUnitorIso M).hom.IsHomogeneous 0 :=
  rightUnitor_isHomogeneousOfDegree M

lemma rightUnitorIso_inv_isHomogeneous : (rightUnitorIso M).inv.IsHomogeneous 0 :=
  rightUnitor_symm_isHomogeneousOfDegree M

/-! #### Naturality -/

variable {M N P} {M' : GrBimod A B} {N' : GrBimod B C} {P' : GrBimod C D}

lemma associatorIso_naturality (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') :
    tensorHom (tensorHom f g) h ≫ (associatorIso M' N' P').hom =
      (associatorIso M N P).hom ≫ tensorHom f (tensorHom g h) :=
  tensor_hom_ext₃_left fun _ _ _ => rfl

lemma associatorIso_inv_naturality (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') :
    tensorHom f (tensorHom g h) ≫ (associatorIso M' N' P').inv =
      (associatorIso M N P).inv ≫ tensorHom (tensorHom f g) h :=
  tensor_hom_ext₃_right fun _ _ _ => rfl

lemma leftUnitorIso_naturality (f : M ⟶ M') :
    whiskerLeft (regular' A) f ≫ (leftUnitorIso M').hom = (leftUnitorIso M).hom ≫ f :=
  tensor_hom_ext fun a m => (f.isBimodMap.1 a m).symm

lemma leftUnitorIso_inv_naturality (f : M ⟶ M') :
    f ≫ (leftUnitorIso M').inv = (leftUnitorIso M).inv ≫ whiskerLeft (regular' A) f := rfl

lemma rightUnitorIso_naturality (f : M ⟶ M') :
    whiskerRight (regular' B) f ≫ (rightUnitorIso M').hom = (rightUnitorIso M).hom ≫ f :=
  tensor_hom_ext fun m b => (f.isBimodMap.2 b m).symm

lemma rightUnitorIso_inv_naturality (f : M ⟶ M') :
    f ≫ (rightUnitorIso M').inv = (rightUnitorIso M).inv ≫ whiskerRight (regular' B) f := rfl

end Structural

end GrBimod

/-! ### Coherence for the concrete operations -/

namespace GrBimod

variable {A B C D E : GrAlg k}

lemma id_whiskerLeft {M M' : GrBimod A B} (f : M ⟶ M') :
    whiskerLeft (regular' A) f = (leftUnitorIso M).hom ≫ f ≫ (leftUnitorIso M').inv :=
  tensor_hom_ext fun a m => by
    change tmul a (f.toLin m) = tmul (1 : regular' A) (f.toLin (M.lact a m))
    rw [f.isBimodMap.1, ← tmul_ract, regular'_ract, mul_one]

lemma whiskerRight_id' {M M' : GrBimod A B} (f : M ⟶ M') :
    whiskerRight (regular' B) f = (rightUnitorIso M).hom ≫ f ≫ (rightUnitorIso M').inv :=
  tensor_hom_ext fun m b => by
    change tmul (f.toLin m) b = tmul (f.toLin (M.ract b m)) (1 : regular' B)
    rw [f.isBimodMap.2, tmul_ract, regular'_lact, mul_one]

lemma comp_whiskerLeft (M : GrBimod A B) (N : GrBimod B C) {P P' : GrBimod C D} (h : P ⟶ P') :
    whiskerLeft (tensor M N) h =
      (associatorIso M N P).hom ≫ whiskerLeft M (whiskerLeft N h) ≫ (associatorIso M N P').inv :=
  tensor_hom_ext₃_left fun _ _ _ => rfl

lemma whiskerRight_comp' {M M' : GrBimod A B} (f : M ⟶ M') (N : GrBimod B C) (P : GrBimod C D) :
    whiskerRight (tensor N P) f =
      (associatorIso M N P).inv ≫ whiskerRight P (whiskerRight N f) ≫ (associatorIso M' N P).hom :=
  tensor_hom_ext₃_right fun _ _ _ => rfl

lemma whisker_assoc (M : GrBimod A B) {N N' : GrBimod B C} (g : N ⟶ N') (P : GrBimod C D) :
    whiskerRight P (whiskerLeft M g) =
      (associatorIso M N P).hom ≫ whiskerLeft M (whiskerRight P g) ≫ (associatorIso M N' P).inv :=
  tensor_hom_ext₃_left fun _ _ _ => rfl

lemma pentagonIso (M : GrBimod A B) (N : GrBimod B C) (P : GrBimod C D) (Q : GrBimod D E) :
    whiskerRight Q (associatorIso M N P).hom ≫ (associatorIso M (tensor N P) Q).hom ≫
        whiskerLeft M (associatorIso N P Q).hom =
      (associatorIso (tensor M N) P Q).hom ≫ (associatorIso M N (tensor P Q)).hom :=
  tensor_hom_ext₄ fun _ _ _ _ => rfl

lemma triangleIso (M : GrBimod A B) (N : GrBimod B C) :
    (associatorIso M (regular' B) N).hom ≫ whiskerLeft M (leftUnitorIso N).hom =
      whiskerRight N (rightUnitorIso M).hom :=
  tensor_hom_ext₃_left fun m b n => (tmul_ract b m n).symm

end GrBimod

/-! ### The bicategory -/

namespace GrAlg

open Bicategory GrBimod

/-- The bicategory of graded commutative `k`-algebras, graded bimodules (1-morphisms, composed
by the tensor product) and morphisms of graded bimodules of all degrees (2-morphisms). -/
instance instBicategory : Bicategory.{u, u + 1} (GrAlg k) where
  Hom A B := GrBimod A B
  id A := regular' A
  comp M N := tensor M N
  homCategory A B := inferInstanceAs (Category (GrBimod A B))
  whiskerLeft M _ _ g := GrBimod.whiskerLeft M g
  whiskerRight f N := GrBimod.whiskerRight N f
  associator M N P := associatorIso M N P
  leftUnitor M := leftUnitorIso M
  rightUnitor M := rightUnitorIso M
  whiskerLeft_id M _ := GrBimod.whiskerLeft_id M
  whiskerLeft_comp M _ _ _ g g' := GrBimod.whiskerLeft_comp M g g'
  id_whiskerLeft f := GrBimod.id_whiskerLeft f
  comp_whiskerLeft M N _ _ h := GrBimod.comp_whiskerLeft M N h
  id_whiskerRight _ N := GrBimod.whiskerRight_id N
  comp_whiskerRight f f' N := GrBimod.whiskerRight_comp N f f'
  whiskerRight_id f := GrBimod.whiskerRight_id' f
  whiskerRight_comp f N P := GrBimod.whiskerRight_comp' f N P
  whisker_assoc M _ _ g P := GrBimod.whisker_assoc M g P
  whisker_exchange f g := GrBimod.whisker_exchange f g
  pentagon M N P Q := GrBimod.pentagonIso M N P Q
  triangle M N := GrBimod.triangleIso M N

variable {A B C D : GrAlg k}

/-! #### Unfolding lemmas -/

lemma hom_eq (A B : GrAlg k) : (A ⟶ B) = GrBimod A B := rfl

lemma comp_def (M : A ⟶ B) (N : B ⟶ C) : M ≫ N = tensor M N := rfl

lemma id_def (A : GrAlg k) : 𝟙 A = regular' A := rfl

lemma whiskerLeft_def (M : A ⟶ B) {N N' : B ⟶ C} (g : N ⟶ N') :
    M ◁ g = GrBimod.whiskerLeft M g := rfl

lemma whiskerRight_def {M M' : A ⟶ B} (f : M ⟶ M') (N : B ⟶ C) :
    f ▷ N = GrBimod.whiskerRight N f := rfl

lemma associator_def (M : A ⟶ B) (N : B ⟶ C) (P : C ⟶ D) :
    α_ M N P = associatorIso M N P := rfl

lemma leftUnitor_def (M : A ⟶ B) : λ_ M = leftUnitorIso M := rfl

lemma rightUnitor_def (M : A ⟶ B) : ρ_ M = rightUnitorIso M := rfl

/-- A 1-morphism `M : A ⟶ B` (a graded `(A, B)`-bimodule) can be used as a type: its
underlying carrier `M.carrier`. -/
instance instCoeSortHom (A B : GrAlg k) : CoeSort (A ⟶ B) (Type u) := ⟨fun M => GrBimod.carrier M⟩

/-! #### Vertical composition of 2-morphisms -/

@[simp] lemma id₂_toLin (M : A ⟶ B) : (𝟙 M : M ⟶ M).toLin = LinearMap.id := rfl

@[simp] lemma comp₂_toLin {M N P : A ⟶ B} (η : M ⟶ N) (θ : N ⟶ P) :
    (η ≫ θ).toLin = θ.toLin ∘ₗ η.toLin := rfl

lemma comp₂_toLin_apply {M N P : A ⟶ B} (η : M ⟶ N) (θ : N ⟶ P) (x : M.carrier) :
    (η ≫ θ).toLin x = θ.toLin (η.toLin x) := rfl

/-! #### Action on pure tensors -/

section Elements

variable {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D}

@[simp] lemma whiskerLeft_toLin_tmul {N' : B ⟶ C} (g : N ⟶ N') (x : M.carrier) (y : N.carrier) :
    (M ◁ g).toLin (tmul x y) = tmul x (g.toLin y) := rfl

@[simp] lemma whiskerRight_toLin_tmul {M' : A ⟶ B} (f : M ⟶ M') (x : M.carrier)
    (y : N.carrier) : (f ▷ N).toLin (tmul x y) = tmul (f.toLin x) y := rfl

@[simp] lemma associator_hom_toLin_tmul (x : M.carrier) (y : N.carrier) (z : P.carrier) :
    (α_ M N P).hom.toLin (tmul (tmul x y) z) = tmul x (tmul y z) := rfl

@[simp] lemma associator_inv_toLin_tmul (x : M.carrier) (y : N.carrier) (z : P.carrier) :
    (α_ M N P).inv.toLin (tmul x (tmul y z)) = tmul (tmul x y) z := rfl

@[simp] lemma leftUnitor_hom_toLin_tmul (a : A) (x : M.carrier) :
    (λ_ M).hom.toLin (tmul (M := regular' A) a x) = M.lact a x := rfl

@[simp] lemma leftUnitor_inv_toLin (x : M.carrier) :
    (λ_ M).inv.toLin x = tmul (1 : regular' A) x := rfl

@[simp] lemma rightUnitor_hom_toLin_tmul (x : M.carrier) (b : B) :
    (ρ_ M).hom.toLin (tmul (N := regular' B) x b) = M.ract b x := rfl

@[simp] lemma rightUnitor_inv_toLin (x : M.carrier) :
    (ρ_ M).inv.toLin x = tmul x (1 : regular' B) := rfl

end Elements

/-! #### Ext principles -/

/-- Two 2-morphisms out of `M ≫ N` (that is, out of `M ⊗_B N`) are equal if they agree on all
pure tensors `x ⊗ y`. -/
lemma hom₂_ext_comp {M : A ⟶ B} {N : B ⟶ C} {X : A ⟶ C} {η θ : M ≫ N ⟶ X}
    (h : ∀ (x : M.carrier) (y : N.carrier), η.toLin (tmul x y) = θ.toLin (tmul x y)) : η = θ :=
  tensor_hom_ext h

/-- Two 2-morphisms out of `(M ≫ N) ≫ P` are equal if they agree on all `(x ⊗ y) ⊗ z`. -/
lemma hom₂_ext_comp₃_left {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {X : A ⟶ D}
    {η θ : (M ≫ N) ≫ P ⟶ X}
    (h : ∀ (x : M.carrier) (y : N.carrier) (z : P.carrier),
      η.toLin (tmul (tmul x y) z) = θ.toLin (tmul (tmul x y) z)) : η = θ :=
  tensor_hom_ext₃_left h

/-- Two 2-morphisms out of `M ≫ (N ≫ P)` are equal if they agree on all `x ⊗ (y ⊗ z)`. -/
lemma hom₂_ext_comp₃_right {M : A ⟶ B} {N : B ⟶ C} {P : C ⟶ D} {X : A ⟶ D}
    {η θ : M ≫ N ≫ P ⟶ X}
    (h : ∀ (x : M.carrier) (y : N.carrier) (z : P.carrier),
      η.toLin (tmul x (tmul y z)) = θ.toLin (tmul x (tmul y z))) : η = θ :=
  tensor_hom_ext₃_right h

/-! #### Linearity -/

instance instPreadditiveHom (A B : GrAlg k) : Preadditive (A ⟶ B) := inferInstanceAs (Preadditive (GrBimod A B))

instance instLinearHom (A B : GrAlg k) : Linear k (A ⟶ B) := inferInstanceAs (Linear k (GrBimod A B))

instance instPreadditiveBicategory : PreadditiveBicategory (GrAlg k) where
  whiskerLeft_add M _ _ η θ := GrBimod.whiskerLeft_add M η θ
  add_whiskerRight η θ N := GrBimod.whiskerRight_add N η θ

instance instLinearBicategory : LinearBicategory k (GrAlg k) where
  whiskerLeft_smul M _ _ r η := GrBimod.whiskerLeft_smul M r η
  smul_whiskerRight r η N := GrBimod.whiskerRight_smul N r η

/-! #### Degrees -/

section Degrees

variable {M M' : A ⟶ B} {N N' : B ⟶ C}

/-- Left whiskering preserves homogeneity of a given degree. -/
lemma whiskerLeft_isHomogeneous (M : A ⟶ B) {g : N ⟶ N'} {e : ℤ} (hg : g.IsHomogeneous e) :
    (M ◁ g).IsHomogeneous e :=
  GrBimod.whiskerLeft_isHomogeneous M hg

/-- Right whiskering preserves homogeneity of a given degree. -/
lemma whiskerRight_isHomogeneous {f : M ⟶ M'} {d : ℤ} (hf : f.IsHomogeneous d) (N : B ⟶ C) :
    (f ▷ N).IsHomogeneous d :=
  GrBimod.whiskerRight_isHomogeneous N hf

/-- Horizontal composition adds degrees. -/
lemma horizontalComp_isHomogeneous {f : M ⟶ M'} {g : N ⟶ N'} {d e : ℤ}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) : (f ▷ N ≫ M' ◁ g).IsHomogeneous (d + e) :=
  (whiskerRight_isHomogeneous hf N).comp (whiskerLeft_isHomogeneous M' hg)

variable (M) (N) (P : C ⟶ D)

lemma associator_hom_isHomogeneous : (α_ M N P).hom.IsHomogeneous 0 :=
  associatorIso_hom_isHomogeneous M N P

lemma associator_inv_isHomogeneous : (α_ M N P).inv.IsHomogeneous 0 :=
  associatorIso_inv_isHomogeneous M N P

lemma leftUnitor_hom_isHomogeneous : (λ_ M).hom.IsHomogeneous 0 :=
  leftUnitorIso_hom_isHomogeneous M

lemma leftUnitor_inv_isHomogeneous : (λ_ M).inv.IsHomogeneous 0 :=
  leftUnitorIso_inv_isHomogeneous M

lemma rightUnitor_hom_isHomogeneous : (ρ_ M).hom.IsHomogeneous 0 :=
  rightUnitorIso_hom_isHomogeneous M

lemma rightUnitor_inv_isHomogeneous : (ρ_ M).inv.IsHomogeneous 0 :=
  rightUnitorIso_inv_isHomogeneous M

end Degrees

/-! #### Sanity checks -/

example (M : A ⟶ B) (N : B ⟶ C) {N' : B ⟶ C} (g : N ⟶ N') (x : M.carrier) (y : N.carrier) :
    (M ◁ g ≫ (ρ_ M).inv ▷ N').toLin (tmul x y) = tmul (tmul x (1 : regular' B)) (g.toLin y) := by
  simp

example (M : A ⟶ B) (N : B ⟶ C) {X : A ⟶ C} (η θ : M ≫ N ⟶ X)
    (h : ∀ x y, η.toLin (tmul x y) = θ.toLin (tmul x y)) : η = θ := by
  apply hom₂_ext_comp
  exact h

example (M : A ⟶ B) (N : B ⟶ C) {N' : B ⟶ C} (g g' : N ⟶ N') (r : k) :
    M ◁ (g + r • g') = M ◁ g + r • (M ◁ g') := by
  rw [PreadditiveBicategory.whiskerLeft_add, LinearBicategory.whiskerLeft_smul]

end GrAlg

end CatSW

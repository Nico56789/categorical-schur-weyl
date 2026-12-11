/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Graded bimodules over graded commutative algebras: basic definitions

The paper (Section 3) works with graded `(R^J, R^K)`-bimodules, where the `R^J` are graded
commutative `k`-algebras, "with bimodule maps of all degrees as morphisms"; precisely, the space
of morphisms from `M` to `N` is `⨁_{d ∈ ℤ} Hom^d(M, N)`, where `Hom^d(M, N)` consists of the
bimodule maps of degree `d`.  Section 7 uses the subcategories with the same objects and only
the morphisms of degree zero.

This file contains the basic definitions:

* `CatSW.GrAlg k` : bundled `ℤ`-graded commutative `k`-algebras;
* `CatSW.GrBimod A B` : bundled `ℤ`-graded `(A, B)`-bimodules.  Since all our rings are
  commutative, the left and right actions are recorded as two commuting `k`-algebra maps
  `lact : A →ₐ[k] End_k(M)` and `ract : B →ₐ[k] End_k(M)`; no `Module A M` instances are used,
  which avoids instance clashes when `A = B`;
* `CatSW.GrBimod.homDeg M N d` : the `k`-module `Hom^d(M, N)` of bimodule maps of degree `d`;
* `CatSW.GrBimod.homAll M N` : `⨁_d Hom^d(M, N)`, as a `k`-submodule of `M →ₗ[k] N`;
* `CatSW.GrBimod.Hom M N` : the morphisms of the paper's categories.

Grading convention: `M.deg d` is the homogeneous component `M_d`.  The paper's shift is
`(M{t})_d = M_{d+t}`.
-/

@[expose] public section

namespace CatSW

universe u

/-- A `ℤ`-graded commutative `k`-algebra. -/
structure GrAlg (k : Type u) [CommRing k] where
  /-- the underlying type -/
  carrier : Type u
  [commRing : CommRing carrier]
  [algebra : Algebra k carrier]
  /-- the homogeneous components -/
  deg : ℤ → Submodule k carrier
  [gradedAlgebra : GradedAlgebra deg]

namespace GrAlg

variable {k : Type u} [CommRing k]

instance : CoeSort (GrAlg k) (Type u) := ⟨GrAlg.carrier⟩

attribute [instance] GrAlg.commRing GrAlg.algebra GrAlg.gradedAlgebra

end GrAlg

variable {k : Type u} [CommRing k]

/-- A `ℤ`-graded `(A, B)`-bimodule, for graded commutative `k`-algebras `A` and `B`:
a `k`-module with commuting `k`-linear actions of `A` (on the left) and `B` (on the right),
and a grading compatible with both actions. -/
structure GrBimod (A B : GrAlg k) where
  /-- the underlying type -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  /-- the left action of `A` -/
  lact : A →ₐ[k] Module.End k carrier
  /-- the right action of `B` -/
  ract : B →ₐ[k] Module.End k carrier
  /-- the two actions commute: `a (x b) = (a x) b` -/
  lact_ract : ∀ (a : A) (b : B) (x : carrier), lact a (ract b x) = ract b (lact a x)
  /-- the homogeneous components -/
  deg : ℤ → Submodule k carrier
  [decomposition : DirectSum.Decomposition deg]
  /-- `A_i M_j ⊆ M_{i+j}` -/
  lact_mem : ∀ {i j : ℤ} {a : A} {x : carrier}, a ∈ A.deg i → x ∈ deg j → lact a x ∈ deg (i + j)
  /-- `M_j B_i ⊆ M_{j+i}` -/
  ract_mem : ∀ {i j : ℤ} {b : B} {x : carrier}, b ∈ B.deg i → x ∈ deg j → ract b x ∈ deg (j + i)

namespace GrBimod

variable {A B : GrAlg k}

instance : CoeSort (GrBimod A B) (Type u) := ⟨GrBimod.carrier⟩

attribute [instance] GrBimod.addCommGroup GrBimod.module GrBimod.decomposition

variable (M N P : GrBimod A B)

/-- A `k`-linear map is a bimodule map if it commutes with both actions. -/
def IsBimodMap (f : M →ₗ[k] N) : Prop :=
  (∀ (a : A) (x : M), f (M.lact a x) = N.lact a (f x)) ∧
    (∀ (b : B) (x : M), f (M.ract b x) = N.ract b (f x))

/-- A `k`-linear map is homogeneous of degree `d` if it maps `M_i` into `N_{i+d}`. -/
def IsHomogeneousOfDegree (f : M →ₗ[k] N) (d : ℤ) : Prop :=
  ∀ (i : ℤ) (x : M), x ∈ M.deg i → f x ∈ N.deg (i + d)

/-- `Hom^d(M, N)`: the bimodule maps of degree `d`, as a `k`-submodule of `M →ₗ[k] N`. -/
def homDeg (d : ℤ) : Submodule k (M →ₗ[k] N) where
  carrier := {f | IsBimodMap M N f ∧ IsHomogeneousOfDegree M N f d}
  add_mem' := by
    rintro f g ⟨⟨hf1, hf2⟩, hf3⟩ ⟨⟨hg1, hg2⟩, hg3⟩
    refine ⟨⟨fun a x => ?_, fun b x => ?_⟩, fun i x hx => ?_⟩
    · simp [hf1, hg1]
    · simp [hf2, hg2]
    · exact (N.deg (i + d)).add_mem (hf3 i x hx) (hg3 i x hx)
  zero_mem' := ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun i _ _ => (N.deg (i + d)).zero_mem⟩
  smul_mem' := by
    rintro c f ⟨⟨hf1, hf2⟩, hf3⟩
    refine ⟨⟨fun a x => ?_, fun b x => ?_⟩, fun i x hx => ?_⟩
    · simp [hf1]
    · simp [hf2]
    · exact (N.deg (i + d)).smul_mem c (hf3 i x hx)

/-- `⨁_{d ∈ ℤ} Hom^d(M, N)`: the bimodule maps which are finite sums of homogeneous bimodule
maps.  These are the morphisms from `M` to `N` in the paper's categories of graded bimodules
"with bimodule maps of all degrees as morphisms". -/
def homAll : Submodule k (M →ₗ[k] N) := ⨆ d : ℤ, homDeg M N d

/-- A morphism of graded bimodules in the sense of the paper: an element of
`⨁_d Hom^d(M, N)`. -/
@[ext]
structure Hom where
  /-- the underlying `k`-linear map -/
  toLin : M →ₗ[k] N
  mem : toLin ∈ homAll M N

end GrBimod

end CatSW

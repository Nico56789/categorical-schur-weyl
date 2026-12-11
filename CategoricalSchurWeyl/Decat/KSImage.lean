/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.TensorSums

/-!
# Images of homogeneous idempotents of graded bimodules

For a graded bimodule `N` and a degree-`0` idempotent `e : N ⟶ N`, the image of `e` is a graded
sub-bimodule `GrBimod.image e he hee`, which is a graded direct summand of `N` splitting `e`:
`GrBimod.exists_split_idempotent` (degree-`0` idempotents split in graded bimodules).
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe u

variable {k : Type u} [CommRing k]

/-- Restriction of an action `A →ₐ End X` to an invariant submodule. -/
@[simps]
def restrictAct {A X : Type*} [Semiring A] [Algebra k A] [AddCommGroup X] [Module k X]
    (f : A →ₐ[k] Module.End k X) (S : Submodule k X) (h : ∀ a, ∀ x ∈ S, f a x ∈ S) :
    A →ₐ[k] Module.End k S where
  toFun a := (f a).restrict (h a)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' a b := LinearMap.ext fun x => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_add' a b := LinearMap.ext fun x => Subtype.ext (by simp)
  commutes' r := LinearMap.ext fun x => Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one])

namespace GrBimod

variable {A B : GrAlg k} {N : GrBimod A B} (e : N ⟶ N) (he : e.IsHomogeneous 0)

include he in
lemma proj_mem_range (d : ℤ) {x : N} (hx : x ∈ LinearMap.range e.toLin) :
    N.proj d x ∈ LinearMap.range e.toLin := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨N.proj d y, ?_⟩
  have := he.proj_map d y
  rw [add_zero] at this
  exact this.symm

/-- The image of a degree-`0` endomorphism `e` (in the applications, an idempotent), as a graded
bimodule. -/
noncomputable def image : GrBimod A B where
  carrier := LinearMap.range e.toLin
  lact := restrictAct N.lact _ (fun a x ⟨y, hy⟩ => ⟨N.lact a y, by rw [Hom.map_lact, hy]⟩)
  ract := restrictAct N.ract _ (fun b x ⟨y, hy⟩ => ⟨N.ract b y, by rw [Hom.map_ract, hy]⟩)
  lact_ract a b x := Subtype.ext (N.lact_ract a b x)
  deg d := (N.deg d).comap (LinearMap.range e.toLin).subtype
  decomposition := decompositionOfProj _
    (fun d => (N.proj d).restrict (fun x hx => proj_mem_range e he d hx))
    (fun d x hx => Subtype.ext (proj_of_mem_same hx))
    (fun d d' x hx hne => Subtype.ext (proj_of_mem_ne hx hne))
    (fun x => by
      classical
      have hx : x = ∑ d ∈ (DirectSum.decompose N.deg (x : N)).support,
          (⟨N.proj d x, proj_mem_range e he d x.2⟩ : LinearMap.range e.toLin) := by
        apply Subtype.ext
        simp only [Submodule.coe_sum]
        exact (DirectSum.sum_support_decompose N.deg (x : N)).symm
      rw [hx]
      exact Submodule.sum_mem _ fun d _ => Submodule.mem_iSup_of_mem d (proj_mem N d x))
  lact_mem ha hx := N.lact_mem ha hx
  ract_mem hb hx := N.ract_mem hb hx

/-- The inclusion of the image. -/
noncomputable def imageι : image e he ⟶ N :=
  Hom.mk₀ (M := image e he) (LinearMap.range e.toLin).subtype
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ hx => hx)

/-- The projection onto the image. -/
noncomputable def imageπ : N ⟶ image e he :=
  Hom.mk₀ (N := image e he) e.toLin.rangeRestrict
    ⟨fun a x => Subtype.ext (Hom.map_lact e a x), fun b x => Subtype.ext (Hom.map_ract e b x)⟩
    (fun i x hx => by
      have := he i x hx
      rw [add_zero] at this
      exact this)

lemma imageι_isHomogeneous : (imageι e he).IsHomogeneous 0 := Hom.mk₀_isHomogeneous _ _ _

lemma imageπ_isHomogeneous : (imageπ e he).IsHomogeneous 0 := Hom.mk₀_isHomogeneous _ _ _

lemma imageπ_imageι : imageπ e he ≫ imageι e he = e := by
  ext x
  rfl

lemma imageι_imageπ (hee : e ≫ e = e) : imageι e he ≫ imageπ e he = 𝟙 _ := by
  ext ⟨x, y, rfl⟩
  exact Subtype.ext (congrArg (fun f => f.toLin y) hee)

include he in
/-- **Degree-`0` idempotents of graded bimodules split**, with degree-`0` structure maps. -/
theorem exists_split_idempotent (hee : e ≫ e = e) :
    ∃ (I : GrBimod A B) (i : I ⟶ N) (p : N ⟶ I), i.IsHomogeneous 0 ∧ p.IsHomogeneous 0 ∧
      i ≫ p = 𝟙 I ∧ p ≫ i = e :=
  ⟨image e he, imageι e he, imageπ e he, imageι_isHomogeneous e he, imageπ_isHomogeneous e he,
    imageι_imageπ e he hee, imageπ_imageι e he⟩

end GrBimod

end CatSW

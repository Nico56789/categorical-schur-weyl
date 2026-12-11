/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.TensorSums
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Graded bimodules finitely generated on the right, and finiteness of degree-zero homs

* `GrBimod.rspan M g`: the `k`-span of the `g i • b` (right action);
* `GrBimod.RightFG M`: `M` is generated as a right module by finitely many homogeneous elements;
  closure under graded summands, degree-`0` isomorphisms, shifts, finite direct sums and tensor
  products, and the regular bimodule;
* `RightFG.finiteDimensional_deg`: over a field, if the homogeneous components of `B` are
  finite-dimensional, so are those of `M`;
* **`RightFG.finiteDimensional_of_injective`**: a space of degree-`0` bimodule maps `M → N`
  between such bimodules is finite-dimensional.
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe u

namespace GrBimod

section CommRing

variable {k : Type u} [CommRing k] {A A' B C : GrAlg k}

/-- The `k`-span of the `g i • b`, `b ∈ B` (right action). -/
def rspan (M : GrBimod A B) {ι : Type*} (g : ι → M) : Submodule k M :=
  Submodule.span k {y | ∃ i b, y = M.ract b (g i)}

lemma ract_mem_rspan (M : GrBimod A B) {ι : Type*} (g : ι → M) (i : ι) (b : B) :
    M.ract b (g i) ∈ rspan M g :=
  Submodule.subset_span ⟨i, b, rfl⟩

/-- `rspan` is stable under the right action. -/
lemma ract_mem_rspan_of_mem (M : GrBimod A B) {ι : Type*} (g : ι → M) (b : B) {x : M}
    (hx : x ∈ rspan M g) : M.ract b x ∈ rspan M g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, b', rfl⟩ := hy
    rw [← mul_apply_eq_comp, ← map_mul]
    exact ract_mem_rspan M g i _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- A `k`-linear map commuting with the right actions maps `rspan` into `rspan`. -/
lemma map_mem_rspan {M : GrBimod A B} {N : GrBimod A' B} {ι : Type*} {g : ι → M}
    (f : M →ₗ[k] N) (hf : ∀ b y, f (M.ract b y) = N.ract b (f y)) {x : M} (hx : x ∈ rspan M g) :
    f x ∈ rspan N (fun i => f (g i)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, b, rfl⟩ := hy
    rw [hf]
    exact ract_mem_rspan N _ i b
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma rspan_mono (M : GrBimod A B) {ι κ : Type*} {g : ι → M} {g' : κ → M}
    (h : ∀ i, ∃ j, g i = g' j) : rspan M g ≤ rspan M g' := by
  apply Submodule.span_le.2
  rintro _ ⟨i, b, rfl⟩
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact ract_mem_rspan M g' j b

/-- `M` is generated as a right `B`-module by finitely many homogeneous elements. -/
def RightFG (M : GrBimod A B) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → M) (d : ι → ℤ), (∀ i, g i ∈ M.deg (d i)) ∧
    ∀ x : M, x ∈ rspan M g

namespace RightFG

/-- `RightFG` from generators indexed by an arbitrary finite type. -/
lemma of_fintype {M : GrBimod A B} {ι : Type*} [Fintype ι] (g : ι → M) (d : ι → ℤ)
    (hg : ∀ i, g i ∈ M.deg (d i)) (hgen : ∀ x : M, x ∈ rspan M g) : RightFG M := by
  let e := Fintype.equivFin ι
  refine ⟨Fin (Fintype.card ι), inferInstance, fun i => g (e.symm i), fun i => d (e.symm i),
    fun i => hg _, fun x => ?_⟩
  exact rspan_mono M (fun i => ⟨e i, by simp⟩) (hgen x)

lemma of_isGradedSummand {N M : GrBimod A B} (hM : RightFG M) (h : IsGradedSummand N M) :
    RightFG N := by
  obtain ⟨ι, _, g, d, hg, hgen⟩ := hM
  obtain ⟨i, p, -, hp, hip⟩ := h
  refine ⟨ι, inferInstance, fun j => p.toLin (g j), d, fun j => ?_, fun x => ?_⟩
  · have := hp (d j) (g j) (hg j)
    rwa [add_zero] at this
  · have h1 : x = p.toLin (i.toLin x) := (congrArg (fun f => f.toLin x) hip).symm
    rw [h1]
    exact map_mem_rspan p.toLin (fun b y => Hom.map_ract p b y) (hgen _)

lemma of_iso {N M : GrBimod A B} (hM : RightFG M) (e : N ≅ M) (he : e.hom.IsHomogeneous 0) :
    RightFG N :=
  hM.of_isGradedSummand (IsGradedSummand.of_iso e he)

lemma shift {M : GrBimod A B} (hM : RightFG M) (t : ℤ) : RightFG (M.shift t) := by
  obtain ⟨ι, _, g, d, hg, hgen⟩ := hM
  refine ⟨ι, inferInstance, g, fun i => d i - t, fun i => ?_, hgen⟩
  rw [shift_deg, sub_add_cancel]
  exact hg i

lemma directSum {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → GrBimod A B}
    (hM : ∀ j, RightFG (M j)) : RightFG (GrBimod.directSum M) := by
  choose κ _ g d hg hgen using hM
  refine ⟨Σ j, κ j, inferInstance, fun p => (directSumι M p.1).toLin (g p.1 p.2),
    fun p => d p.1 p.2, fun p => ?_, fun x => ?_⟩
  · have := directSumι_isHomogeneous M p.1 (d p.1 p.2) _ (hg p.1 p.2)
    rwa [add_zero] at this
  · have hx : x = ∑ j, (directSumι M j).toLin (x j) := by
      simp only [directSumι_toLin_apply]
      exact (Finset.univ_sum_single x).symm
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    have := map_mem_rspan (directSumι M j).toLin (fun b y => Hom.map_ract _ b y) (hgen j (x j))
    exact rspan_mono (GrBimod.directSum M) (g := fun i => (directSumι M j).toLin (g j i))
      (g' := fun p : (Σ j, κ j) => (directSumι M p.1).toLin (g p.1 p.2))
      (fun i => ⟨⟨j, i⟩, rfl⟩) this

lemma tensor {M : GrBimod A B} {N : GrBimod B C} (hM : RightFG M) (hN : RightFG N) :
    RightFG (GrBimod.tensor M N) := by
  obtain ⟨ι, _, g, d, hg, hgen⟩ := hM
  obtain ⟨κ, _, h, e, hh, hhgen⟩ := hN
  refine ⟨ι × κ, inferInstance, fun p => tmul (g p.1) (h p.2), fun p => d p.1 + e p.2,
    fun p => tmul_mem_deg (hg p.1) (hh p.2), fun x => ?_⟩
  -- elements `tmul (g i) n` lie in the span
  have key : ∀ (i : ι) (n : N), tmul (g i) n ∈ rspan (GrBimod.tensor M N)
      (fun p : ι × κ => tmul (g p.1) (h p.2)) := by
    intro i n
    have hn := hhgen n
    induction hn using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, c, rfl⟩ := hy
      rw [← tensor_ract_tmul]
      exact ract_mem_rspan _ _ (i, j) c
    | zero => simp
    | add x y _ _ hx hy => rw [tmul_add_right]; exact add_mem hx hy
    | smul c x _ hx => rw [tmul_smul_right]; exact Submodule.smul_mem _ c hx
  induction x using tensor_induction with
  | tmul m n =>
    have hm := hgen m
    induction hm using Submodule.span_induction generalizing n with
    | mem y hy =>
      obtain ⟨i, b, rfl⟩ := hy
      rw [tmul_ract]
      exact key i _
    | zero => simp
    | add x y _ _ hx hy => rw [tmul_add_left]; exact add_mem (hx n) (hy n)
    | smul c x _ hx => rw [tmul_smul_left]; exact Submodule.smul_mem _ c (hx n)
  | add x y hx hy => exact add_mem hx hy
  | zero => exact zero_mem _

lemma regular' (A : GrAlg k) : RightFG (GrBimod.regular' A) := by
  refine ⟨Unit, inferInstance, fun _ => (1 : A), fun _ => 0,
    fun _ => SetLike.GradedOne.one_mem, fun x => ?_⟩
  have : x = (GrBimod.regular' A).ract x (1 : A) := by simp
  rw [this]
  exact ract_mem_rspan _ _ () x

end RightFG

/-- Homogeneous components of elements of `rspan`. -/
lemma proj_mem_span_of_mem_rspan (M : GrBimod A B) {ι : Type*} (g : ι → M) (dg : ι → ℤ)
    (hg : ∀ i, g i ∈ M.deg (dg i)) (d : ℤ) {x : M} (hx : x ∈ rspan M g) :
    M.proj d x ∈ ⨆ i, (B.deg (d - dg i)).map ((M.ract.toLinearMap.flip) (g i)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, b, rfl⟩ := hy
    classical
    -- decompose `b` into homogeneous components
    rw [← DirectSum.sum_support_decompose B.deg b]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single (d - dg i)]
    · refine Submodule.mem_iSup_of_mem i ⟨_, (DirectSum.decompose B.deg b (d - dg i)).2, ?_⟩
      have hmem : M.ract (DirectSum.decompose B.deg b (d - dg i) : B) (g i) ∈ M.deg d := by
        have := M.ract_mem (DirectSum.decompose B.deg b (d - dg i)).2 (hg i)
        rwa [add_sub_cancel] at this
      simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply]
      exact (proj_of_mem_same hmem).symm
    · intro e _ he
      have hmem : M.ract (DirectSum.decompose B.deg b e : B) (g i) ∈ M.deg (dg i + e) :=
        M.ract_mem (DirectSum.decompose B.deg b e).2 (hg i)
      exact proj_of_mem_ne (j := d) hmem (by omega)
    · intro h
      rw [DFinsupp.notMem_support_iff] at h
      rw [h]
      simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end CommRing

section Field

variable {k : Type u} [Field k] {A B : GrAlg k}

/-- Over a field, if `B` has finite-dimensional homogeneous components and `M` is finitely
generated on the right by homogeneous elements, the homogeneous components of `M` are
finite-dimensional. -/
theorem RightFG.finiteDimensional_deg (hB : ∀ d, FiniteDimensional k (B.deg d))
    {M : GrBimod A B} (hM : RightFG M) (d : ℤ) : FiniteDimensional k (M.deg d) := by
  obtain ⟨ι, _, g, dg, hg, hgen⟩ := hM
  have hle : M.deg d ≤ ⨆ i, (B.deg (d - dg i)).map ((M.ract.toLinearMap.flip) (g i)) := by
    intro x hx
    rw [← proj_of_mem_same hx]
    exact proj_mem_span_of_mem_rspan M g dg hg d (hgen x)
  have : FiniteDimensional k
      (⨆ i, (B.deg (d - dg i)).map ((M.ract.toLinearMap.flip) (g i)) : Submodule k M) := by
    infer_instance
  exact Submodule.finiteDimensional_of_le hle

/-- **Finiteness of degree-`0` homs.**  Let `V` be a `k`-vector space of degree-`0` bimodule maps
`M → N` (given by an injective linear map `F`), where `M`, `N` are finitely generated on the
right by homogeneous elements and `B` has finite-dimensional homogeneous components.  Then `V` is
finite-dimensional. -/
theorem RightFG.finiteDimensional_of_injective (hB : ∀ d, FiniteDimensional k (B.deg d))
    {M N : GrBimod A B} (hM : RightFG M) (hN : RightFG N) {V : Type*} [AddCommGroup V]
    [Module k V] (F : V →ₗ[k] (M →ₗ[k] N)) (hF : Function.Injective F)
    (hbim : ∀ v, IsBimodMap M N (F v)) (hdeg : ∀ v, IsHomogeneousOfDegree M N (F v) 0) :
    FiniteDimensional k V := by
  obtain ⟨ι, _, g, dg, hg, hgen⟩ := hM
  have hN' := hN.finiteDimensional_deg hB
  let Ψ : V →ₗ[k] ∀ i, N.deg (dg i) :=
    { toFun := fun v i => ⟨F v (g i), by have := hdeg v (dg i) (g i) (hg i); rwa [add_zero] at this⟩
      map_add' := fun v w => by funext i; ext; simp
      map_smul' := fun c v => by funext i; ext; simp }
  have hΨ : Function.Injective Ψ := by
    intro v w hvw
    apply hF
    apply LinearMap.ext
    intro x
    have hx := hgen x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, b, rfl⟩ := hy
      rw [(hbim v).2, (hbim w).2]
      have := congrArg (fun φ => (φ i : N)) hvw
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [this]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, map_smul, hx]
  exact Module.Finite.of_injective Ψ hΨ

end Field

end GrBimod

end CatSW

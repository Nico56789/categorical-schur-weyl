/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.DirectSum.Module

/-!
# Tensor product of graded bimodules

For a graded `(A, B)`-bimodule `M` and a graded `(B, C)`-bimodule `N` we construct the graded
`(A, C)`-bimodule `M ⊗_B N` (`CatSW.GrBimod.tensor M N`).

Since bimodules are encoded by `k`-modules with two commuting actions (see
`CatSW.GrBimod`), no `Module B M` instance is available or used.  The underlying `k`-module is
the quotient of the `k`-tensor product `M ⊗[k] N` by the `k`-span of the elements
`(m b) ⊗ n - m ⊗ (b n)` (`CatSW.GrBimod.balancedSubmodule`).  The degree `d` part is the span
of the pure tensors `m ⊗ n` with `m ∈ M_i`, `n ∈ N_j`, `i + j = d`; the decomposition
`M ⊗_B N = ⨁_d (M ⊗_B N)_d` is constructed explicitly, by sending `m ⊗ n` to
`∑_{i,j} m_i ⊗ n_j` placed in degree `i + j`.

## Main definitions and results

* `GrBimod.tensor M N`, `GrBimod.tmul m n`, `GrBimod.tmul_ract`, `GrBimod.tensor_induction`,
  `GrBimod.tensor_ext`, `GrBimod.lift`;
* `GrBimod.tensorMap f g hf hg` (functoriality), with `tensorMap_id`, `tensorMap_comp`,
  additivity / linearity in each variable, `tensorMap_isBimodMap`,
  `tensorMap_isHomogeneousOfDegree`, `tensorMap_mem_homDeg`, `tensorMap_mem_homAll`;
* `GrBimod.assoc M N P : tensor (tensor M N) P ≃ₗ[k] tensor M (tensor N P)`;
* `GrBimod.regular' A`, `GrBimod.leftUnitor`, `GrBimod.rightUnitor`;
* `GrBimod.pentagon`, `GrBimod.triangle`.

All statements are about `k`-linear maps; the categorical packaging is done elsewhere.
-/

@[expose] public section

namespace CatSW

universe u

namespace GrBimod

open TensorProduct DirectSum

variable {k : Type u} [CommRing k] {A B C D E : GrAlg k}

/-! ### The underlying `k`-module -/

section Carrier

variable (M : GrBimod A B) (N : GrBimod B C)

/-- The `k`-submodule of `M ⊗[k] N` spanned by the elements `(m b) ⊗ n - m ⊗ (b n)`. -/
def balancedSubmodule : Submodule k (M ⊗[k] N) :=
  Submodule.span k {x | ∃ (b : B) (m : M) (n : N), x = M.ract b m ⊗ₜ n - m ⊗ₜ N.lact b n}

/-- The underlying `k`-module of `M ⊗_B N`: the quotient of `M ⊗[k] N` by the balanced
relations. -/
abbrev tensorCarrier : Type u := (M ⊗[k] N) ⧸ balancedSubmodule M N

namespace TensorCarrier

/-- The (internal) bilinear map `(m, n) ↦ m ⊗ n` into `tensorCarrier M N`. -/
def tmulₗ : M →ₗ[k] N →ₗ[k] tensorCarrier M N :=
  (TensorProduct.mk k M N).compr₂ (balancedSubmodule M N).mkQ

variable {M N}

/-- (Internal) pure tensors in `tensorCarrier M N`. -/
def tmul (m : M) (n : N) : tensorCarrier M N := tmulₗ M N m n

theorem tmul_ract (b : B) (m : M) (n : N) : tmul (M.ract b m) n = tmul m (N.lact b n) := by
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨b, m, n, rfl⟩

theorem induction {motive : tensorCarrier M N → Prop} (tmul : ∀ m n, motive (tmul m n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (_zero : motive 0)
    (x : tensorCarrier M N) :
    motive x := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    induction z using TensorProduct.inductionOn with
    | tmul m n => exact tmul m n
    | add x y hx hy => exact add _ _ hx hy

theorem ext {Q : Type*} [AddCommGroup Q] [Module k Q] {f g : tensorCarrier M N →ₗ[k] Q}
    (h : ∀ m n, f (tmul m n) = g (tmul m n)) : f = g :=
  Submodule.linearMap_qext _ (TensorProduct.ext' h)

/-- (Internal) universal property. -/
def lift {Q : Type*} [AddCommGroup Q] [Module k Q] (f : M →ₗ[k] N →ₗ[k] Q)
    (hf : ∀ (b : B) (m : M) (n : N), f (M.ract b m) n = f m (N.lact b n)) :
    tensorCarrier M N →ₗ[k] Q :=
  (balancedSubmodule M N).liftQ (TensorProduct.lift f) <| by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, m, n, rfl⟩
    simp [hf]

theorem lift_tmul {Q : Type*} [AddCommGroup Q] [Module k Q] (f : M →ₗ[k] N →ₗ[k] Q)
    (hf : ∀ (b : B) (m : M) (n : N), f (M.ract b m) n = f m (N.lact b n)) (m : M) (n : N) :
    lift f hf (tmul m n) = f m n := rfl

@[simp] theorem tmul_add_left (m m' : M) (n : N) : tmul (m + m') n = tmul m n + tmul m' n := by
  simp [tmul]

@[simp] theorem tmul_add_right (m : M) (n n' : N) : tmul m (n + n') = tmul m n + tmul m n' := by
  simp [tmul]

@[simp] theorem tmul_smul_left (c : k) (m : M) (n : N) : tmul (c • m) n = c • tmul m n := by
  simp [tmul]

@[simp] theorem tmul_smul_right (c : k) (m : M) (n : N) : tmul m (c • n) = c • tmul m n := by
  simp [tmul]

@[simp] theorem tmul_zero_left (n : N) : tmul (0 : M) n = 0 := by simp [tmul]

@[simp] theorem tmul_zero_right (m : M) : tmul m (0 : N) = 0 := by simp [tmul]

/-- (Internal) functoriality. -/
def map {M' : GrBimod A B} {N' : GrBimod B C} (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n)) :
    tensorCarrier M N →ₗ[k] tensorCarrier M' N' :=
  lift ((tmulₗ M' N').compl₁₂ f g) fun b m n => by
    simp only [LinearMap.compl₁₂_apply, hf, hg]
    exact tmul_ract _ _ _

theorem map_tmul {M' : GrBimod A B} {N' : GrBimod B C} (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n)) (m : M) (n : N) :
    map f g hf hg (tmul m n) = tmul (f m) (g n) := rfl

variable (M N)

/-- (Internal) the left action of `A` on `tensorCarrier M N`. -/
def lact : A →ₐ[k] Module.End k (tensorCarrier M N) :=
  AlgHom.ofLinearMap
    { toFun := fun a => map (M.lact a) LinearMap.id (fun b m => M.lact_ract a b m)
        (fun _ _ => rfl)
      map_add' := fun a a' => ext fun m n => by
        simp [map_tmul]
      map_smul' := fun c a => ext fun m n => by
        simp [map_tmul] }
    (ext fun m n => by simp [map_tmul])
    (fun a a' => ext fun m n => by simp [map_tmul])

/-- (Internal) the right action of `C` on `tensorCarrier M N`. -/
def ract : C →ₐ[k] Module.End k (tensorCarrier M N) :=
  AlgHom.ofLinearMap
    { toFun := fun c => map LinearMap.id (N.ract c) (fun _ _ => rfl)
        (fun b n => (N.lact_ract b c n).symm)
      map_add' := fun c c' => ext fun m n => by
        simp [map_tmul]
      map_smul' := fun r c => ext fun m n => by
        simp [map_tmul] }
    (ext fun m n => by simp [map_tmul])
    (fun c c' => ext fun m n => by simp [map_tmul])

variable {M N}

theorem lact_tmul (a : A) (m : M) (n : N) : lact M N a (tmul m n) = tmul (M.lact a m) n := rfl

theorem ract_tmul (c : C) (m : M) (n : N) : ract M N c (tmul m n) = tmul m (N.ract c n) := rfl

theorem lact_ract (a : A) (c : C) (x : tensorCarrier M N) :
    lact M N a (ract M N c x) = ract M N c (lact M N a x) := by
  have : lact M N a ∘ₗ ract M N c = ract M N c ∘ₗ lact M N a :=
    ext fun m n => by simp [lact_tmul, ract_tmul]
  exact LinearMap.congr_fun this x

/-! #### The grading -/

variable (M N) in
/-- (Internal) the degree `d` part: the span of the `m ⊗ n` with `m ∈ M_i`, `n ∈ N_j`,
`i + j = d`. -/
def deg (d : ℤ) : Submodule k (tensorCarrier M N) :=
  Submodule.span k {x | ∃ (i j : ℤ) (m : M) (n : N),
    m ∈ M.deg i ∧ n ∈ N.deg j ∧ i + j = d ∧ tmul m n = x}

theorem tmul_mem_deg {i j d : ℤ} {m : M} {n : N} (hm : m ∈ M.deg i) (hn : n ∈ N.deg j)
    (h : i + j = d) : tmul m n ∈ deg M N d :=
  Submodule.subset_span ⟨i, j, m, n, hm, hn, h, rfl⟩

variable (M N) in
/-- (Internal) for fixed degrees `i`, `j`: `M_i × N_j → ⨁_d (M ⊗_B N)_d`,
`(m, n) ↦ m ⊗ n` placed in degree `i + j`. -/
def decompPiece (i j : ℤ) : M.deg i →ₗ[k] N.deg j →ₗ[k] ⨁ d, deg M N d :=
  LinearMap.mk₂ k
    (fun m n => lof k ℤ (fun d => deg M N d) (i + j) ⟨tmul m n, tmul_mem_deg m.2 n.2 rfl⟩)
    (fun m m' n => by rw [← map_add]; exact congrArg _ (Subtype.ext (by simp)))
    (fun c m n => by rw [← map_smul]; exact congrArg _ (Subtype.ext (by simp)))
    (fun m n n' => by rw [← map_add]; exact congrArg _ (Subtype.ext (by simp)))
    (fun c m n => by rw [← map_smul]; exact congrArg _ (Subtype.ext (by simp)))

variable (M N) in
/-- (Internal) the bilinear map `(m, n) ↦ ∑_{i,j} m_i ⊗ n_j` (placed in degree `i + j`). -/
def decompBilin : M →ₗ[k] N →ₗ[k] ⨁ d, deg M N d :=
  ((toModule k ℤ _ fun j => (toModule k ℤ _ fun i => decompPiece M N i j).flip).flip).compl₁₂
    (decomposeLinearEquiv M.deg).toLinearMap (decomposeLinearEquiv N.deg).toLinearMap

theorem decompBilin_of_mem {i j d : ℤ} {m : M} {n : N} (hm : m ∈ M.deg i) (hn : n ∈ N.deg j)
    (h : i + j = d) :
    decompBilin M N m n = lof k ℤ (fun d => deg M N d) d ⟨tmul m n, tmul_mem_deg hm hn h⟩ := by
  subst h
  have h1 : decomposeLinearEquiv M.deg m = lof k ℤ (fun i => M.deg i) i ⟨m, hm⟩ :=
    decomposeLinearEquiv_apply_coe M.deg i ⟨m, hm⟩
  have h2 : decomposeLinearEquiv N.deg n = lof k ℤ (fun i => N.deg i) j ⟨n, hn⟩ :=
    decomposeLinearEquiv_apply_coe N.deg j ⟨n, hn⟩
  simp only [decompBilin, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h1, h2,
    LinearMap.flip_apply, toModule_lof]
  rfl

theorem decompBilin_balanced (b : B) (m : M) (n : N) :
    decompBilin M N (M.ract b m) n = decompBilin M N m (N.lact b n) := by
  induction b using DirectSum.Decomposition.inductionOn B.deg generalizing m n with
  | zero => simp
  | add b b' hb hb' => simp [hb, hb']
  | @homogeneous l b =>
    induction m using DirectSum.Decomposition.inductionOn M.deg generalizing n with
    | zero => simp
    | add m m' hm hm' => simp [hm, hm']
    | @homogeneous i m =>
      induction n using DirectSum.Decomposition.inductionOn N.deg with
      | zero => simp
      | add n n' hn hn' => simp [hn, hn']
      | @homogeneous j n =>
        rw [decompBilin_of_mem (M.ract_mem b.2 m.2) n.2 rfl,
          decompBilin_of_mem m.2 (N.lact_mem b.2 n.2) (add_assoc i l j).symm]
        congr 1
        exact Subtype.ext (tmul_ract _ _ _)

variable (M N) in
/-- (Internal) the decomposition map of `tensorCarrier M N`. -/
def decompose : tensorCarrier M N →ₗ[k] ⨁ d, deg M N d :=
  lift (M := M) (N := N) (Q := ⨁ d, deg M N d) (decompBilin M N) decompBilin_balanced

theorem coe_decompBilin (m : M) (n : N) :
    coeLinearMap (deg M N) (decompBilin M N m n) = tmul m n := by
  induction m using DirectSum.Decomposition.inductionOn M.deg generalizing n with
  | zero => simp
  | add m m' hm hm' => simp [hm, hm']
  | @homogeneous i m =>
    induction n using DirectSum.Decomposition.inductionOn N.deg with
    | zero => simp
    | add n n' hn hn' => simp [hn, hn']
    | @homogeneous j n =>
      rw [decompBilin_of_mem m.2 n.2 rfl, coeLinearMap_lof]

theorem decompose_of_mem {d : ℤ} {x : tensorCarrier M N} (hx : x ∈ deg M N d) :
    decompose M N x = lof k ℤ (fun d => deg M N d) d ⟨x, hx⟩ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, m, n, hm, hn, h, rfl⟩ := hx
    exact decompBilin_of_mem hm hn h
  | zero => rw [map_zero]; exact (map_zero _).symm
  | add x y hx hy ihx ihy => rw [map_add, ihx, ihy, ← map_add]; rfl
  | smul c x hx ihx => rw [map_smul, ihx, ← map_smul]; rfl

variable (M N) in
/-- (Internal) the decomposition `M ⊗_B N = ⨁_d (M ⊗_B N)_d`. -/
@[instance_reducible]
def decomposition : DirectSum.Decomposition (deg M N) :=
  DirectSum.Decomposition.ofLinearMap _ (decompose M N)
    (ext fun m n => coe_decompBilin m n)
    (linearMap_ext k fun d => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, coeLinearMap_lof, LinearMap.id_comp]
      exact decompose_of_mem x.2)

theorem lact_mem {i j : ℤ} {a : A} {x : tensorCarrier M N} (ha : a ∈ A.deg i)
    (hx : x ∈ deg M N j) : lact M N a x ∈ deg M N (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, m, n, hm, hn, h, rfl⟩ := hx
    exact tmul_mem_deg (M.lact_mem ha hm) hn (by rw [← h, add_assoc])
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem ract_mem {i j : ℤ} {c : C} {x : tensorCarrier M N} (hc : c ∈ C.deg i)
    (hx : x ∈ deg M N j) : ract M N c x ∈ deg M N (j + i) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, m, n, hm, hn, h, rfl⟩ := hx
    exact tmul_mem_deg hm (N.ract_mem hc hn) (by rw [← h, add_assoc])
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c' x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c' hx

end TensorCarrier

end Carrier

/-! ### The tensor product bimodule -/

/-- The tensor product `M ⊗_B N` of a graded `(A, B)`-bimodule and a graded
`(B, C)`-bimodule, as a graded `(A, C)`-bimodule. -/
def tensor (M : GrBimod A B) (N : GrBimod B C) : GrBimod A C where
  carrier := tensorCarrier M N
  lact := TensorCarrier.lact M N
  ract := TensorCarrier.ract M N
  lact_ract := TensorCarrier.lact_ract
  deg := TensorCarrier.deg M N
  decomposition := TensorCarrier.decomposition M N
  lact_mem := TensorCarrier.lact_mem
  ract_mem := TensorCarrier.ract_mem

/-! ### Elementary API of the tensor product -/

section API

variable {M : GrBimod A B} {N : GrBimod B C}

variable (M N) in
/-- The `k`-bilinear map `(m, n) ↦ m ⊗ n`. -/
def tmulₗ : M →ₗ[k] N →ₗ[k] tensor M N := TensorCarrier.tmulₗ M N

/-- The pure tensor `m ⊗ n ∈ M ⊗_B N`. -/
def tmul (m : M) (n : N) : tensor M N := tmulₗ M N m n

@[simp] theorem tmulₗ_apply (m : M) (n : N) : tmulₗ M N m n = tmul m n := rfl

/-- The balancing relation `(m b) ⊗ n = m ⊗ (b n)`. -/
theorem tmul_ract (b : B) (m : M) (n : N) : tmul (M.ract b m) n = tmul m (N.lact b n) :=
  TensorCarrier.tmul_ract b m n

@[simp] theorem tmul_add_left (m m' : M) (n : N) : tmul (m + m') n = tmul m n + tmul m' n :=
  (tmulₗ M N).map_add₂ m m' n

@[simp] theorem tmul_add_right (m : M) (n n' : N) : tmul m (n + n') = tmul m n + tmul m n' :=
  map_add (tmulₗ M N m) n n'

@[simp] theorem tmul_smul_left (c : k) (m : M) (n : N) : tmul (c • m) n = c • tmul m n :=
  (tmulₗ M N).map_smul₂ c m n

@[simp] theorem tmul_smul_right (c : k) (m : M) (n : N) : tmul m (c • n) = c • tmul m n :=
  map_smul (tmulₗ M N m) c n

@[simp] theorem tmul_zero_left (n : N) : tmul (0 : M) n = 0 := (tmulₗ M N).map_zero₂ n

@[simp] theorem tmul_zero_right (m : M) : tmul m (0 : N) = 0 := map_zero (tmulₗ M N m)

@[simp] theorem tmul_neg_left (m : M) (n : N) : tmul (-m) n = -tmul m n :=
  (tmulₗ M N).map_neg₂ m n

@[simp] theorem tmul_neg_right (m : M) (n : N) : tmul m (-n) = -tmul m n :=
  map_neg (tmulₗ M N m) n

@[simp] theorem tmul_sub_left (m m' : M) (n : N) : tmul (m - m') n = tmul m n - tmul m' n :=
  (tmulₗ M N).map_sub₂ m m' n

@[simp] theorem tmul_sub_right (m : M) (n n' : N) : tmul m (n - n') = tmul m n - tmul m n' :=
  map_sub (tmulₗ M N m) n n'

/-- Induction principle: every element of `M ⊗_B N` is a finite sum of pure tensors. -/
@[elab_as_elim]
theorem tensor_induction {motive : tensor M N → Prop} (tmul : ∀ m n, motive (tmul m n))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (zero : motive 0) (x : tensor M N) :
    motive x :=
  TensorCarrier.induction tmul add zero x

/-- Two `k`-linear maps out of `M ⊗_B N` agreeing on pure tensors are equal. -/
@[ext]
theorem tensor_ext {Q : Type*} [AddCommMonoid Q] [Module k Q] {f g : tensor M N →ₗ[k] Q}
    (h : ∀ m n, f (tmul m n) = g (tmul m n)) : f = g :=
  LinearMap.ext fun x => by
    induction x using tensor_induction with
    | tmul m n => exact h m n
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | zero => rw [map_zero, map_zero]

/-- Universal property of `M ⊗_B N`: a `B`-balanced `k`-bilinear map `f` induces a `k`-linear
map `M ⊗_B N → Q`. -/
def lift {Q : Type*} [AddCommGroup Q] [Module k Q] (f : M →ₗ[k] N →ₗ[k] Q)
    (hf : ∀ (b : B) (m : M) (n : N), f (M.ract b m) n = f m (N.lact b n)) :
    tensor M N →ₗ[k] Q :=
  TensorCarrier.lift f hf

@[simp] theorem lift_tmul {Q : Type*} [AddCommGroup Q] [Module k Q] (f : M →ₗ[k] N →ₗ[k] Q)
    (hf : ∀ (b : B) (m : M) (n : N), f (M.ract b m) n = f m (N.lact b n)) (m : M) (n : N) :
    lift f hf (tmul m n) = f m n := rfl

@[simp] theorem tensor_lact_tmul (a : A) (m : M) (n : N) :
    (tensor M N).lact a (tmul m n) = tmul (M.lact a m) n := rfl

@[simp] theorem tensor_ract_tmul (c : C) (m : M) (n : N) :
    (tensor M N).ract c (tmul m n) = tmul m (N.ract c n) := rfl

/-! #### Degrees -/

variable (M N) in
theorem tensor_deg (d : ℤ) : (tensor M N).deg d = Submodule.span k {x | ∃ (i j : ℤ) (m : M)
    (n : N), m ∈ M.deg i ∧ n ∈ N.deg j ∧ i + j = d ∧ tmul m n = x} := rfl

theorem tmul_mem_deg' {i j d : ℤ} {m : M} {n : N} (hm : m ∈ M.deg i) (hn : n ∈ N.deg j)
    (h : i + j = d) : tmul m n ∈ (tensor M N).deg d :=
  TensorCarrier.tmul_mem_deg hm hn h

theorem tmul_mem_deg {i j : ℤ} {m : M} {n : N} (hm : m ∈ M.deg i) (hn : n ∈ N.deg j) :
    tmul m n ∈ (tensor M N).deg (i + j) :=
  tmul_mem_deg' hm hn rfl

/-- Induction principle for the elements of `(M ⊗_B N)_d`. -/
@[elab_as_elim]
theorem tensor_deg_induction {d : ℤ} {motive : tensor M N → Prop}
    (tmul : ∀ (i j : ℤ) (m : M) (n : N), m ∈ M.deg i → n ∈ N.deg j → i + j = d →
      motive (tmul m n))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : k) x, motive x → motive (c • x)) {x : tensor M N}
    (hx : x ∈ (tensor M N).deg d) : motive x := by
  rw [tensor_deg] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, m, n, hm, hn, h, rfl⟩ := hx
    exact tmul i j m n hm hn h
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul c x _ hx => exact smul c x hx

/-- A `k`-linear map out of `M ⊗_B N` is homogeneous of degree `e` as soon as it sends
`m ⊗ n` into degree `i + j + e` for `m ∈ M_i`, `n ∈ N_j`. -/
theorem isHomogeneousOfDegree_of_tmul {X : GrBimod A C} (f : tensor M N →ₗ[k] X) (e : ℤ)
    (h : ∀ (i j : ℤ) (m : M) (n : N), m ∈ M.deg i → n ∈ N.deg j →
      f (tmul m n) ∈ X.deg (i + j + e)) :
    IsHomogeneousOfDegree (tensor M N) X f e := by
  intro d x hx
  refine tensor_deg_induction (motive := fun x => f x ∈ X.deg (d + e)) ?_ ?_ ?_ ?_ hx
  · intro i j m n hm hn hd; subst hd; exact h i j m n hm hn
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy
  · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

end API

/-! ### Functoriality -/

section Functoriality

variable {M M' M'' : GrBimod A B} {N N' N'' : GrBimod B C}

/-- The tensor product `f ⊗ g : M ⊗_B N → M' ⊗_B N'` of `k`-linear maps commuting with the
middle actions of `B`. -/
def tensorMap (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n)) :
    tensor M N →ₗ[k] tensor M' N' :=
  lift ((tmulₗ M' N').compl₁₂ f g) fun b m n => by
    simp only [LinearMap.compl₁₂_apply, hf, hg, tmulₗ_apply]
    exact tmul_ract _ _ _

@[simp] theorem tensorMap_tmul (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n)) (m : M) (n : N) :
    tensorMap f g hf hg (tmul m n) = tmul (f m) (g n) := rfl

@[simp] theorem tensorMap_id :
    tensorMap (LinearMap.id : M →ₗ[k] M) (LinearMap.id : N →ₗ[k] N) (fun _ _ => rfl)
      (fun _ _ => rfl) = LinearMap.id :=
  tensor_ext fun _ _ => rfl

theorem tensorMap_comp (f : M →ₗ[k] M') (g : N →ₗ[k] N') (f' : M' →ₗ[k] M'')
    (g' : N' →ₗ[k] N'')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n))
    (hf' : ∀ (b : B) (m : M'), f' (M'.ract b m) = M''.ract b (f' m))
    (hg' : ∀ (b : B) (n : N'), g' (N'.lact b n) = N''.lact b (g' n))
    (hff : ∀ (b : B) (m : M), (f' ∘ₗ f) (M.ract b m) = M''.ract b ((f' ∘ₗ f) m))
    (hgg : ∀ (b : B) (n : N), (g' ∘ₗ g) (N.lact b n) = N''.lact b ((g' ∘ₗ g) n)) :
    tensorMap (f' ∘ₗ f) (g' ∘ₗ g) hff hgg = tensorMap f' g' hf' hg' ∘ₗ tensorMap f g hf hg :=
  tensor_ext fun _ _ => rfl

theorem tensorMap_add_left (f₁ f₂ : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf₁ : ∀ (b : B) (m : M), f₁ (M.ract b m) = M'.ract b (f₁ m))
    (hf₂ : ∀ (b : B) (m : M), f₂ (M.ract b m) = M'.ract b (f₂ m))
    (hf : ∀ (b : B) (m : M), (f₁ + f₂) (M.ract b m) = M'.ract b ((f₁ + f₂) m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n)) :
    tensorMap (f₁ + f₂) g hf hg = tensorMap f₁ g hf₁ hg + tensorMap f₂ g hf₂ hg :=
  tensor_ext fun _ _ => by simp

theorem tensorMap_add_right (f : M →ₗ[k] M') (g₁ g₂ : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg₁ : ∀ (b : B) (n : N), g₁ (N.lact b n) = N'.lact b (g₁ n))
    (hg₂ : ∀ (b : B) (n : N), g₂ (N.lact b n) = N'.lact b (g₂ n))
    (hg : ∀ (b : B) (n : N), (g₁ + g₂) (N.lact b n) = N'.lact b ((g₁ + g₂) n)) :
    tensorMap f (g₁ + g₂) hf hg = tensorMap f g₁ hf hg₁ + tensorMap f g₂ hf hg₂ :=
  tensor_ext fun _ _ => by simp

theorem tensorMap_smul_left (c : k) (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hcf : ∀ (b : B) (m : M), (c • f) (M.ract b m) = M'.ract b ((c • f) m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n)) :
    tensorMap (c • f) g hcf hg = c • tensorMap f g hf hg :=
  tensor_ext fun _ _ => by simp

theorem tensorMap_smul_right (c : k) (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n))
    (hcg : ∀ (b : B) (n : N), (c • g) (N.lact b n) = N'.lact b ((c • g) n)) :
    tensorMap f (c • g) hf hcg = c • tensorMap f g hf hg :=
  tensor_ext fun _ _ => by simp

@[simp] theorem tensorMap_zero_left (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), (0 : M →ₗ[k] M') (M.ract b m) = M'.ract b ((0 : M →ₗ[k] M') m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n)) :
    tensorMap 0 g hf hg = 0 :=
  tensor_ext fun _ _ => by simp

@[simp] theorem tensorMap_zero_right (f : M →ₗ[k] M')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), (0 : N →ₗ[k] N') (N.lact b n) = N'.lact b ((0 : N →ₗ[k] N') n)) :
    tensorMap f 0 hf hg = 0 :=
  tensor_ext fun _ _ => by simp

/-- `f ⊗ g` commutes with the left action of `A` if `f` does. -/
theorem tensorMap_lact (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n))
    (hfA : ∀ (a : A) (m : M), f (M.lact a m) = M'.lact a (f m)) (a : A) (x : tensor M N) :
    tensorMap f g hf hg ((tensor M N).lact a x) = (tensor M' N').lact a (tensorMap f g hf hg x) :=
  LinearMap.congr_fun (f := tensorMap f g hf hg ∘ₗ (tensor M N).lact a)
    (g := (tensor M' N').lact a ∘ₗ tensorMap f g hf hg) (tensor_ext fun m n => by simp [hfA]) x

/-- `f ⊗ g` commutes with the right action of `C` if `g` does. -/
theorem tensorMap_ract (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n))
    (hgC : ∀ (c : C) (n : N), g (N.ract c n) = N'.ract c (g n)) (c : C) (x : tensor M N) :
    tensorMap f g hf hg ((tensor M N).ract c x) = (tensor M' N').ract c (tensorMap f g hf hg x) :=
  LinearMap.congr_fun (f := tensorMap f g hf hg ∘ₗ (tensor M N).ract c)
    (g := (tensor M' N').ract c ∘ₗ tensorMap f g hf hg) (tensor_ext fun m n => by simp [hgC]) x

/-- The tensor product of bimodule maps is a bimodule map. -/
theorem tensorMap_isBimodMap {f : M →ₗ[k] M'} {g : N →ₗ[k] N'} (hf : IsBimodMap M M' f)
    (hg : IsBimodMap N N' g) :
    IsBimodMap (tensor M N) (tensor M' N') (tensorMap f g hf.2 hg.1) :=
  ⟨tensorMap_lact f g hf.2 hg.1 hf.1, tensorMap_ract f g hf.2 hg.1 hg.2⟩

/-- The tensor product of maps homogeneous of degrees `d` and `e` is homogeneous of degree
`d + e`. -/
theorem tensorMap_isHomogeneousOfDegree (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hg : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n)) {d e : ℤ}
    (hfd : IsHomogeneousOfDegree M M' f d) (hge : IsHomogeneousOfDegree N N' g e) :
    IsHomogeneousOfDegree (tensor M N) (tensor M' N') (tensorMap f g hf hg) (d + e) :=
  isHomogeneousOfDegree_of_tmul _ _ fun i j m n hm hn =>
    tmul_mem_deg' (hfd i m hm) (hge j n hn) (by abel)

theorem tensorMap_mem_homDeg {f : M →ₗ[k] M'} {g : N →ₗ[k] N'} {d e : ℤ}
    (hf : f ∈ homDeg M M' d) (hg : g ∈ homDeg N N' e) :
    tensorMap f g hf.1.2 hg.1.1 ∈ homDeg (tensor M N) (tensor M' N') (d + e) :=
  ⟨tensorMap_isBimodMap hf.1 hg.1, tensorMap_isHomogeneousOfDegree _ _ _ _ hf.2 hg.2⟩

/-- Elements of `⨁_d Hom^d(M, N)` are bimodule maps. -/
theorem isBimodMap_of_mem_homAll {X Y : GrBimod A B} {f : X →ₗ[k] Y} (hf : f ∈ homAll X Y) :
    IsBimodMap X Y f := by
  refine Submodule.iSup_induction _ (motive := fun f => IsBimodMap X Y f) hf
    (fun d f hf => hf.1) ⟨fun _ _ => by simp, fun _ _ => by simp⟩ ?_
  intro f g hf hg
  exact ⟨fun a x => by simp [hf.1, hg.1], fun b x => by simp [hf.2, hg.2]⟩

/-- The tensor product of two morphisms of the paper's categories (elements of
`⨁_d Hom^d`) is again such a morphism. -/
theorem tensorMap_mem_homAll {f : M →ₗ[k] M'} {g : N →ₗ[k] N'} (hf : f ∈ homAll M M')
    (hg : g ∈ homAll N N') :
    tensorMap f g (isBimodMap_of_mem_homAll hf).2 (isBimodMap_of_mem_homAll hg).1 ∈
      homAll (tensor M N) (tensor M' N') := by
  induction hf using Submodule.iSup_induction' with
  | mem d f hfd =>
    induction hg using Submodule.iSup_induction' with
    | mem e g hge =>
      exact Submodule.mem_iSup_of_mem (d + e) (tensorMap_mem_homDeg hfd hge)
    | zero => rw [tensorMap_zero_right]; exact zero_mem _
    | add g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
      rw [tensorMap_add_right (hg₁ := (isBimodMap_of_mem_homAll hg₁).1)
        (hg₂ := (isBimodMap_of_mem_homAll hg₂).1)]
      exact add_mem ih₁ ih₂
  | zero => rw [tensorMap_zero_left]; exact zero_mem _
  | add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    rw [tensorMap_add_left (hf₁ := (isBimodMap_of_mem_homAll hf₁).2)
      (hf₂ := (isBimodMap_of_mem_homAll hf₂).2)]
    exact add_mem ih₁ ih₂

end Functoriality

/-! ### Triple tensor products -/

section Triple

variable {M : GrBimod A B} {N : GrBimod B C} {P : GrBimod C D}

/-- Two `k`-linear maps out of `(M ⊗_B N) ⊗_C P` agreeing on the `(m ⊗ n) ⊗ p` are equal. -/
theorem tensor_ext₃_left {Q : Type*} [AddCommMonoid Q] [Module k Q]
    {f g : tensor (tensor M N) P →ₗ[k] Q}
    (h : ∀ m n p, f (tmul (tmul m n) p) = g (tmul (tmul m n) p)) : f = g :=
  tensor_ext fun x p => by
    induction x using tensor_induction with
    | tmul m n => exact h m n p
    | add x y hx hy => rw [tmul_add_left, map_add, map_add, hx, hy]
    | zero => rw [tmul_zero_left, map_zero, map_zero]

/-- Two `k`-linear maps out of `M ⊗_B (N ⊗_C P)` agreeing on the `m ⊗ (n ⊗ p)` are equal. -/
theorem tensor_ext₃_right {Q : Type*} [AddCommMonoid Q] [Module k Q]
    {f g : tensor M (tensor N P) →ₗ[k] Q}
    (h : ∀ m n p, f (tmul m (tmul n p)) = g (tmul m (tmul n p))) : f = g :=
  tensor_ext fun m y => by
    induction y using tensor_induction with
    | tmul n p => exact h m n p
    | add x y hx hy => rw [tmul_add_right, map_add, map_add, hx, hy]
    | zero => rw [tmul_zero_right, map_zero, map_zero]

/-- Two `k`-linear maps out of `((M ⊗ N) ⊗ P) ⊗ Q` agreeing on the `((m ⊗ n) ⊗ p) ⊗ q`
are equal. -/
theorem tensor_ext₄ {E : GrAlg k} {Q : GrBimod D E} {R : Type*} [AddCommMonoid R] [Module k R]
    {f g : tensor (tensor (tensor M N) P) Q →ₗ[k] R}
    (h : ∀ m n p q, f (tmul (tmul (tmul m n) p) q) = g (tmul (tmul (tmul m n) p) q)) :
    f = g :=
  tensor_ext fun y q => by
    induction y using tensor_induction with
    | tmul x p =>
      induction x using tensor_induction with
      | tmul m n => exact h m n p q
      | add x y hx hy => rw [tmul_add_left, tmul_add_left, map_add, map_add, hx, hy]
      | zero => rw [tmul_zero_left, tmul_zero_left, map_zero, map_zero]
    | add x y hx hy => rw [tmul_add_left, map_add, map_add, hx, hy]
    | zero => rw [tmul_zero_left, map_zero, map_zero]

/-- A trilinear map out of `M × N × P`, balanced in the two middle positions, induces a linear
map out of `(M ⊗_B N) ⊗_C P`. -/
def liftLeft₃ {Q : Type*} [AddCommGroup Q] [Module k Q] (F : M →ₗ[k] N →ₗ[k] P →ₗ[k] Q)
    (h₁ : ∀ (b : B) m n p, F (M.ract b m) n p = F m (N.lact b n) p)
    (h₂ : ∀ (c : C) m n p, F m (N.ract c n) p = F m n (P.lact c p)) :
    tensor (tensor M N) P →ₗ[k] Q :=
  lift (lift F fun b m n => LinearMap.ext (h₁ b m n)) fun c x p => by
    induction x using tensor_induction with
    | tmul m n => simp [h₂]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | zero => simp

@[simp] theorem liftLeft₃_tmul {Q : Type*} [AddCommGroup Q] [Module k Q]
    (F : M →ₗ[k] N →ₗ[k] P →ₗ[k] Q)
    (h₁ : ∀ (b : B) m n p, F (M.ract b m) n p = F m (N.lact b n) p)
    (h₂ : ∀ (c : C) m n p, F m (N.ract c n) p = F m n (P.lact c p)) (m : M) (n : N) (p : P) :
    liftLeft₃ F h₁ h₂ (tmul (tmul m n) p) = F m n p := rfl

/-- A trilinear map out of `M × N × P`, balanced in the two middle positions, induces a linear
map out of `M ⊗_B (N ⊗_C P)`. -/
def liftRight₃ {Q : Type*} [AddCommGroup Q] [Module k Q] (F : M →ₗ[k] N →ₗ[k] P →ₗ[k] Q)
    (h₁ : ∀ (b : B) m n p, F (M.ract b m) n p = F m (N.lact b n) p)
    (h₂ : ∀ (c : C) m n p, F m (N.ract c n) p = F m n (P.lact c p)) :
    tensor M (tensor N P) →ₗ[k] Q :=
  lift
    { toFun := fun m => lift (F m) (h₂ · m)
      map_add' := fun m m' => tensor_ext fun n p => by simp
      map_smul' := fun c m => tensor_ext fun n p => by simp }
    fun b m y => by
      induction y using tensor_induction with
      | tmul n p => simp [h₁]
      | add x y hx hy => simp only [map_add, hx, hy]
      | zero => simp

@[simp] theorem liftRight₃_tmul {Q : Type*} [AddCommGroup Q] [Module k Q]
    (F : M →ₗ[k] N →ₗ[k] P →ₗ[k] Q)
    (h₁ : ∀ (b : B) m n p, F (M.ract b m) n p = F m (N.lact b n) p)
    (h₂ : ∀ (c : C) m n p, F m (N.ract c n) p = F m n (P.lact c p)) (m : M) (n : N) (p : P) :
    liftRight₃ F h₁ h₂ (tmul m (tmul n p)) = F m n p := rfl

end Triple

/-! ### The associator -/

section Assoc

variable (M : GrBimod A B) (N : GrBimod B C) (P : GrBimod C D)

/-- The trilinear map `(m, n, p) ↦ m ⊗ (n ⊗ p)`. -/
def assocTrilin : M →ₗ[k] N →ₗ[k] P →ₗ[k] tensor M (tensor N P) where
  toFun m := (tmulₗ N P).compr₂ (tmulₗ M (tensor N P) m)
  map_add' m m' := by ext n p; simp
  map_smul' c m := by ext n p; simp

/-- The trilinear map `(m, n, p) ↦ (m ⊗ n) ⊗ p`. -/
def assocInvTrilin : M →ₗ[k] N →ₗ[k] P →ₗ[k] tensor (tensor M N) P where
  toFun m := (LinearMap.llcomp k N (tensor M N) (P →ₗ[k] tensor (tensor M N) P)
    (tmulₗ (tensor M N) P)) (tmulₗ M N m)
  map_add' m m' := by ext n p; simp
  map_smul' c m := by ext n p; simp

/-- The associator `(M ⊗_B N) ⊗_C P ≃ M ⊗_B (N ⊗_C P)`, `(m ⊗ n) ⊗ p ↦ m ⊗ (n ⊗ p)`. -/
def assoc : tensor (tensor M N) P ≃ₗ[k] tensor M (tensor N P) :=
  LinearEquiv.ofLinearMap
    (liftLeft₃ (assocTrilin M N P)
      (fun b m n p => by simp [assocTrilin, tmul_ract])
      (fun c m n p => by simp [assocTrilin, tmul_ract]))
    (liftRight₃ (assocInvTrilin M N P)
      (fun b m n p => by simp [assocInvTrilin, tmul_ract])
      (fun c m n p => by simp [assocInvTrilin, ← tensor_ract_tmul, tmul_ract]))
    (tensor_ext₃_right fun _ _ _ => rfl)
    (tensor_ext₃_left fun _ _ _ => rfl)

variable {M N P}

@[simp] theorem assoc_tmul (m : M) (n : N) (p : P) :
    assoc M N P (tmul (tmul m n) p) = tmul m (tmul n p) := rfl

@[simp] theorem assoc_symm_tmul (m : M) (n : N) (p : P) :
    (assoc M N P).symm (tmul m (tmul n p)) = tmul (tmul m n) p := rfl

theorem assoc_lact (a : A) (x : tensor (tensor M N) P) :
    assoc M N P ((tensor (tensor M N) P).lact a x) =
      (tensor M (tensor N P)).lact a (assoc M N P x) :=
  LinearMap.congr_fun (f := (assoc M N P).toLinearMap ∘ₗ (tensor (tensor M N) P).lact a)
    (g := (tensor M (tensor N P)).lact a ∘ₗ (assoc M N P).toLinearMap)
    (tensor_ext₃_left fun _ _ _ => rfl) x

theorem assoc_ract (d : D) (x : tensor (tensor M N) P) :
    assoc M N P ((tensor (tensor M N) P).ract d x) =
      (tensor M (tensor N P)).ract d (assoc M N P x) :=
  LinearMap.congr_fun (f := (assoc M N P).toLinearMap ∘ₗ (tensor (tensor M N) P).ract d)
    (g := (tensor M (tensor N P)).ract d ∘ₗ (assoc M N P).toLinearMap)
    (tensor_ext₃_left fun _ _ _ => rfl) x

theorem assoc_symm_lact (a : A) (x : tensor M (tensor N P)) :
    (assoc M N P).symm ((tensor M (tensor N P)).lact a x) =
      (tensor (tensor M N) P).lact a ((assoc M N P).symm x) :=
  LinearMap.congr_fun (f := (assoc M N P).symm.toLinearMap ∘ₗ (tensor M (tensor N P)).lact a)
    (g := (tensor (tensor M N) P).lact a ∘ₗ (assoc M N P).symm.toLinearMap)
    (tensor_ext₃_right fun _ _ _ => rfl) x

theorem assoc_symm_ract (d : D) (x : tensor M (tensor N P)) :
    (assoc M N P).symm ((tensor M (tensor N P)).ract d x) =
      (tensor (tensor M N) P).ract d ((assoc M N P).symm x) :=
  LinearMap.congr_fun (f := (assoc M N P).symm.toLinearMap ∘ₗ (tensor M (tensor N P)).ract d)
    (g := (tensor (tensor M N) P).ract d ∘ₗ (assoc M N P).symm.toLinearMap)
    (tensor_ext₃_right fun _ _ _ => rfl) x

variable (M N P)

theorem assoc_isBimodMap :
    IsBimodMap (tensor (tensor M N) P) (tensor M (tensor N P)) (assoc M N P).toLinearMap :=
  ⟨assoc_lact, assoc_ract⟩

theorem assoc_symm_isBimodMap :
    IsBimodMap (tensor M (tensor N P)) (tensor (tensor M N) P) (assoc M N P).symm.toLinearMap :=
  ⟨assoc_symm_lact, assoc_symm_ract⟩

theorem assoc_isHomogeneousOfDegree :
    IsHomogeneousOfDegree (tensor (tensor M N) P) (tensor M (tensor N P))
      (assoc M N P).toLinearMap 0 := by
  refine isHomogeneousOfDegree_of_tmul _ _ fun i j x p hx hp => ?_
  refine tensor_deg_induction
    (motive := fun x => assoc M N P (tmul x p) ∈ (tensor M (tensor N P)).deg (i + j + 0))
    ?_ ?_ ?_ ?_ hx
  · intro i' j' m n hm hn h
    exact tmul_mem_deg' hm (tmul_mem_deg hn hp) (by omega)
  · rw [tmul_zero_left, map_zero]; exact zero_mem _
  · intro x y hx hy; rw [tmul_add_left, map_add]; exact add_mem hx hy
  · intro c x hx; rw [tmul_smul_left, map_smul]; exact Submodule.smul_mem _ c hx

theorem assoc_symm_isHomogeneousOfDegree :
    IsHomogeneousOfDegree (tensor M (tensor N P)) (tensor (tensor M N) P)
      (assoc M N P).symm.toLinearMap 0 := by
  refine isHomogeneousOfDegree_of_tmul _ _ fun i j m y hm hy => ?_
  refine tensor_deg_induction
    (motive := fun y => (assoc M N P).symm (tmul m y) ∈ (tensor (tensor M N) P).deg (i + j + 0))
    ?_ ?_ ?_ ?_ hy
  · intro i' j' n p hn hp h
    exact tmul_mem_deg' (tmul_mem_deg hm hn) hp (by omega)
  · rw [tmul_zero_right, map_zero]; exact zero_mem _
  · intro x y hx hy; rw [tmul_add_right, map_add]; exact add_mem hx hy
  · intro c x hx; rw [tmul_smul_right, map_smul]; exact Submodule.smul_mem _ c hx

theorem assoc_mem_homDeg :
    (assoc M N P).toLinearMap ∈ homDeg (tensor (tensor M N) P) (tensor M (tensor N P)) 0 :=
  ⟨assoc_isBimodMap M N P, assoc_isHomogeneousOfDegree M N P⟩

theorem assoc_symm_mem_homDeg :
    (assoc M N P).symm.toLinearMap ∈ homDeg (tensor M (tensor N P)) (tensor (tensor M N) P) 0 :=
  ⟨assoc_symm_isBimodMap M N P, assoc_symm_isHomogeneousOfDegree M N P⟩

/-- Naturality of the associator. -/
theorem assoc_naturality {M' : GrBimod A B} {N' : GrBimod B C} {P' : GrBimod C D}
    (f : M →ₗ[k] M') (g : N →ₗ[k] N') (h : P →ₗ[k] P')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m))
    (hgB : ∀ (b : B) (n : N), g (N.lact b n) = N'.lact b (g n))
    (hgC : ∀ (c : C) (n : N), g (N.ract c n) = N'.ract c (g n))
    (hh : ∀ (c : C) (p : P), h (P.lact c p) = P'.lact c (h p)) :
    (assoc M' N' P').toLinearMap ∘ₗ
        tensorMap (tensorMap f g hf hgB) h (tensorMap_ract f g hf hgB hgC) hh =
      tensorMap f (tensorMap g h hgC hh) hf (tensorMap_lact g h hgC hh hgB) ∘ₗ
        (assoc M N P).toLinearMap :=
  tensor_ext₃_left fun _ _ _ => rfl

end Assoc

/-! ### The regular bimodule and the unitors -/

section Unitors

variable (A) in
/-- The regular graded `(A, A)`-bimodule `A`.  Both actions are by multiplication (`A` is
commutative); with our conventions the right action of `b` sends `x` to `b * x`.
(This is reducible, so that `(regular' A : Type u)` is reducibly `A`.) -/
abbrev regular' : GrBimod A A where
  carrier := A
  lact := Algebra.lmul k A
  ract := Algebra.lmul k A
  lact_ract a b x := by simp [mul_left_comm]
  deg := A.deg
  lact_mem ha hx := SetLike.GradedMul.mul_mem ha hx
  ract_mem hb hx := by rw [add_comm]; exact SetLike.GradedMul.mul_mem hb hx

@[simp] theorem regular'_lact (a x : A) : (regular' A).lact a x = a * x := rfl

@[simp] theorem regular'_ract (b x : A) : (regular' A).ract b x = b * x := rfl

theorem regular'_deg : (regular' A).deg = A.deg := rfl

variable (M : GrBimod A B)

/-- The left unitor `A ⊗_A M ≃ M`, `a ⊗ m ↦ a m`. -/
def leftUnitor : tensor (regular' A) M ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap
    (lift M.lact.toLinearMap fun b a m => by
      change M.lact (b * a) m = M.lact a (M.lact b m)
      rw [mul_comm, map_mul]; rfl)
    (tmulₗ (regular' A) M 1)
    (LinearMap.ext fun m => by change M.lact 1 m = m; simp)
    (tensor_ext fun a m => by
      change tmul 1 (M.lact a m) = tmul a m
      rw [← tmul_ract, regular'_ract, mul_one])

/-- The right unitor `M ⊗_B B ≃ M`, `m ⊗ b ↦ m b`. -/
def rightUnitor : tensor M (regular' B) ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap
    (lift (M.ract.toLinearMap : B →ₗ[k] Module.End k M).flip fun b m b' => by
      change M.ract b' (M.ract b m) = M.ract (b * b') m
      rw [mul_comm, map_mul]; rfl)
    ((tmulₗ M (regular' B)).flip 1)
    (LinearMap.ext fun m => by change M.ract 1 m = m; simp)
    (tensor_ext fun m b => by
      change tmul (N := regular' B) (M.ract b m) 1 = tmul m b
      rw [tmul_ract, regular'_lact, mul_one])

variable {M}

@[simp] theorem leftUnitor_tmul (a : A) (m : M) : leftUnitor M (tmul a m) = M.lact a m := rfl

@[simp] theorem leftUnitor_symm_apply (m : M) :
    (leftUnitor M).symm m = tmul (1 : regular' A) m := rfl

@[simp] theorem rightUnitor_tmul (m : M) (b : B) : rightUnitor M (tmul m b) = M.ract b m := rfl

@[simp] theorem rightUnitor_symm_apply (m : M) :
    (rightUnitor M).symm m = tmul m (1 : regular' B) := rfl

/-- If a linear equivalence is a bimodule map, so is its inverse. -/
theorem isBimodMap_symm {X Y : GrBimod A B} (e : X ≃ₗ[k] Y)
    (he : IsBimodMap X Y e.toLinearMap) : IsBimodMap Y X e.symm.toLinearMap := by
  refine ⟨fun a y => e.injective ?_, fun b y => e.injective ?_⟩
  · have := he.1 a (e.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm
  · have := he.2 b (e.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm

variable (M)

theorem leftUnitor_isBimodMap :
    IsBimodMap (tensor (regular' A) M) M (leftUnitor M).toLinearMap := by
  refine ⟨fun a x => ?_, fun b x => ?_⟩
  · exact LinearMap.congr_fun (f := (leftUnitor M).toLinearMap ∘ₗ (tensor (regular' A) M).lact a)
      (g := M.lact a ∘ₗ (leftUnitor M).toLinearMap)
      (tensor_ext fun a' m => by simp [map_mul]) x
  · exact LinearMap.congr_fun (f := (leftUnitor M).toLinearMap ∘ₗ (tensor (regular' A) M).ract b)
      (g := M.ract b ∘ₗ (leftUnitor M).toLinearMap)
      (tensor_ext fun a' m => by simp [M.lact_ract]) x

theorem rightUnitor_isBimodMap :
    IsBimodMap (tensor M (regular' B)) M (rightUnitor M).toLinearMap := by
  refine ⟨fun a x => ?_, fun b x => ?_⟩
  · exact LinearMap.congr_fun (f := (rightUnitor M).toLinearMap ∘ₗ (tensor M (regular' B)).lact a)
      (g := M.lact a ∘ₗ (rightUnitor M).toLinearMap)
      (tensor_ext fun m b' => by simp [M.lact_ract]) x
  · exact LinearMap.congr_fun (f := (rightUnitor M).toLinearMap ∘ₗ (tensor M (regular' B)).ract b)
      (g := M.ract b ∘ₗ (rightUnitor M).toLinearMap)
      (tensor_ext fun m b' => by simp [map_mul]) x

theorem leftUnitor_symm_isBimodMap :
    IsBimodMap M (tensor (regular' A) M) (leftUnitor M).symm.toLinearMap :=
  isBimodMap_symm _ (leftUnitor_isBimodMap M)

theorem rightUnitor_symm_isBimodMap :
    IsBimodMap M (tensor M (regular' B)) (rightUnitor M).symm.toLinearMap :=
  isBimodMap_symm _ (rightUnitor_isBimodMap M)

theorem leftUnitor_isHomogeneousOfDegree :
    IsHomogeneousOfDegree (tensor (regular' A) M) M (leftUnitor M).toLinearMap 0 :=
  isHomogeneousOfDegree_of_tmul _ _ fun i j a m ha hm => by
    rw [add_zero]; exact M.lact_mem ha hm

theorem rightUnitor_isHomogeneousOfDegree :
    IsHomogeneousOfDegree (tensor M (regular' B)) M (rightUnitor M).toLinearMap 0 :=
  isHomogeneousOfDegree_of_tmul _ _ fun i j m b hm hb => by
    rw [add_zero]; exact M.ract_mem hb hm

theorem leftUnitor_symm_isHomogeneousOfDegree :
    IsHomogeneousOfDegree M (tensor (regular' A) M) (leftUnitor M).symm.toLinearMap 0 :=
  fun i m hm => tmul_mem_deg' (i := 0) (j := i) (SetLike.GradedOne.one_mem (A := A.deg)) hm
    (by omega)

theorem rightUnitor_symm_isHomogeneousOfDegree :
    IsHomogeneousOfDegree M (tensor M (regular' B)) (rightUnitor M).symm.toLinearMap 0 :=
  fun i m hm => tmul_mem_deg' (i := i) (j := 0) hm (SetLike.GradedOne.one_mem (A := B.deg))
    (by omega)

theorem leftUnitor_mem_homDeg :
    (leftUnitor M).toLinearMap ∈ homDeg (tensor (regular' A) M) M 0 :=
  ⟨leftUnitor_isBimodMap M, leftUnitor_isHomogeneousOfDegree M⟩

theorem leftUnitor_symm_mem_homDeg :
    (leftUnitor M).symm.toLinearMap ∈ homDeg M (tensor (regular' A) M) 0 :=
  ⟨leftUnitor_symm_isBimodMap M, leftUnitor_symm_isHomogeneousOfDegree M⟩

theorem rightUnitor_mem_homDeg :
    (rightUnitor M).toLinearMap ∈ homDeg (tensor M (regular' B)) M 0 :=
  ⟨rightUnitor_isBimodMap M, rightUnitor_isHomogeneousOfDegree M⟩

theorem rightUnitor_symm_mem_homDeg :
    (rightUnitor M).symm.toLinearMap ∈ homDeg M (tensor M (regular' B)) 0 :=
  ⟨rightUnitor_symm_isBimodMap M, rightUnitor_symm_isHomogeneousOfDegree M⟩

variable {M}

/-- Naturality of the left unitor. -/
theorem leftUnitor_naturality {M' : GrBimod A B} (f : M →ₗ[k] M')
    (hf : ∀ (a : A) (m : M), f (M.lact a m) = M'.lact a (f m)) :
    (leftUnitor M').toLinearMap ∘ₗ tensorMap LinearMap.id f (fun _ _ => rfl) hf =
      f ∘ₗ (leftUnitor M).toLinearMap :=
  tensor_ext fun a m => by simp [hf]

/-- Naturality of the right unitor. -/
theorem rightUnitor_naturality {M' : GrBimod A B} (f : M →ₗ[k] M')
    (hf : ∀ (b : B) (m : M), f (M.ract b m) = M'.ract b (f m)) :
    (rightUnitor M').toLinearMap ∘ₗ tensorMap f LinearMap.id hf (fun _ _ => rfl) =
      f ∘ₗ (rightUnitor M).toLinearMap :=
  tensor_ext fun m b => by simp [hf]

end Unitors

/-! ### Coherence -/

section Coherence

variable (M : GrBimod A B) (N : GrBimod B C) (P : GrBimod C D) (Q : GrBimod D E)

/-- The pentagon identity:
`(1 ⊗ α) ∘ α ∘ (α ⊗ 1) = α ∘ α : ((M ⊗ N) ⊗ P) ⊗ Q → M ⊗ (N ⊗ (P ⊗ Q))`. -/
theorem pentagon :
    tensorMap LinearMap.id (assoc N P Q).toLinearMap (fun _ _ => rfl) (fun b x => assoc_lact b x) ∘ₗ
        (assoc M (tensor N P) Q).toLinearMap ∘ₗ
          tensorMap (assoc M N P).toLinearMap LinearMap.id (fun d x => assoc_ract d x)
            (fun _ _ => rfl) =
      (assoc M N (tensor P Q)).toLinearMap ∘ₗ (assoc (tensor M N) P Q).toLinearMap :=
  tensor_ext₄ fun _ _ _ _ => rfl

/-- The triangle identity: `(1 ⊗ λ) ∘ α = ρ ⊗ 1 : (M ⊗ B) ⊗ N → M ⊗ N`. -/
theorem triangle :
    tensorMap LinearMap.id (leftUnitor N).toLinearMap (fun _ _ => rfl)
        (leftUnitor_isBimodMap N).1 ∘ₗ (assoc M (regular' B) N).toLinearMap =
      tensorMap (rightUnitor M).toLinearMap LinearMap.id (rightUnitor_isBimodMap M).2
        (fun _ _ => rfl) :=
  tensor_ext₃_left fun m b n => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, assoc_tmul, tensorMap_tmul,
      LinearMap.id_apply, leftUnitor_tmul, rightUnitor_tmul]
    exact (tmul_ract b m n).symm

end Coherence

end GrBimod

end CatSW

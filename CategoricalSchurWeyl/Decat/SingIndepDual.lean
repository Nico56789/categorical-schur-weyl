/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.KSFinite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Eigen-functionals on graded bimodules (an additive invariant, ungraded)

Auxiliary material for `Decat/SingIndep.lean` (lower bound for the rank of `[^J𝓑^∅]`).

Let `M` be a graded `(A, B)`-bimodule, `Q` a field which is a `k`-algebra, `ι : B → Q` a
`k`-algebra map, `a ∈ A` and `c ∈ Q`.  The *eigen-functionals*

  `eigDual ι M a c = {f : M →ₗ[k] Q | f(x b) = f(x) ι(b), f(a x) = c f(x)}`

form a `Q`-vector space (`f ↦ q f`).  This is `Hom_{(k[a], B)}(M, Q_c)`, where `Q_c` is `Q` with
`a` acting by `c` and `B` acting through `ι`.  It is

* contravariantly functorial in bimodule maps of **any** degree (`eigDual.pull`), additive;
* hence invariant under isomorphisms (`eigDual.equivOfIso`) and additive on biproducts
  (`eigDual.equivProd`, `finrank_eigDual_pt`);
* finite-dimensional if `M` is finitely generated as a right `B`-module
  (`finiteDimensional_eigDual`).

No grading is used: the invariant `dim_Q eigDual` is insensitive to grading shifts.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits

universe u v

namespace GrBimod

variable {k : Type u} [CommRing k] {A B : GrAlg k} {Q : Type v} [Field Q] [Algebra k Q]
  (ι : B →ₐ[k] Q)

/-- The eigen-functionals `f : M → Q` with `f(x b) = f(x) ι(b)` and `f(a x) = c f(x)`. -/
def eigDual (M : GrBimod A B) (a : A) (c : Q) : Submodule Q (M →ₗ[k] Q) where
  carrier := {f | (∀ b x, f (M.ract b x) = f x * ι b) ∧ ∀ x, f (M.lact a x) = c * f x}
  add_mem' {f g} hf hg := ⟨fun b x => by simp [hf.1, hg.1, add_mul],
    fun x => by simp [hf.2, hg.2, mul_add]⟩
  zero_mem' := ⟨fun b x => by simp, fun x => by simp⟩
  smul_mem' q f hf := ⟨fun b x => by simp [hf.1, mul_assoc],
    fun x => by simp [hf.2, mul_left_comm]⟩

variable {ι}

lemma mem_eigDual {M : GrBimod A B} {a : A} {c : Q} {f : M →ₗ[k] Q} :
    f ∈ eigDual ι M a c ↔ (∀ b x, f (M.ract b x) = f x * ι b) ∧ ∀ x, f (M.lact a x) = c * f x :=
  Iff.rfl

namespace eigDual

variable {M N P : GrBimod A B} {a : A} {c : Q}

/-- Pull-back of eigen-functionals along a bimodule map (of any degree). -/
def pull (g : M ⟶ N) : eigDual ι N a c →ₗ[Q] eigDual ι M a c where
  toFun f := ⟨(f : N →ₗ[k] Q) ∘ₗ g.toLin, fun b x => by
      simp only [LinearMap.coe_comp, Function.comp_apply]
      rw [Hom.map_ract g, f.2.1],
    fun x => by
      simp only [LinearMap.coe_comp, Function.comp_apply]
      rw [Hom.map_lact g, f.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma pull_apply (g : M ⟶ N) (f : eigDual ι N a c) (x : M) :
    (pull g f : M →ₗ[k] Q) x = (f : N →ₗ[k] Q) (g.toLin x) := rfl

lemma pull_id (f : eigDual ι M a c) : pull (𝟙 M) f = f := rfl

lemma pull_comp (g : M ⟶ N) (h : N ⟶ P) (f : eigDual ι P a c) :
    pull (g ≫ h) f = pull g (pull h f) := rfl

lemma pull_add (g g' : M ⟶ N) (f : eigDual ι N a c) :
    pull (g + g') f = pull g f + pull g' f := by
  ext x; simp

lemma pull_zero (f : eigDual ι N a c) : pull (0 : M ⟶ N) f = 0 := by
  ext x; simp

/-- Isomorphic bimodules (isomorphisms of any degree) have isomorphic spaces of
eigen-functionals. -/
def equivOfIso (e : M ≅ N) : eigDual ι N a c ≃ₗ[Q] eigDual ι M a c :=
  LinearEquiv.ofLinearMap (pull e.hom) (pull e.inv)
    (by ext f x; rw [LinearMap.comp_apply, ← pull_comp, e.hom_inv_id]; rfl)
    (by ext f x; rw [LinearMap.comp_apply, ← pull_comp, e.inv_hom_id]; rfl)

/-- Eigen-functionals on a biproduct: `eigDual (X ⊕ Y) ≅ eigDual X × eigDual Y`. -/
def equivProd {X Y : GrBimod A B} (b : BinaryBicone X Y)
    (total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) :
    eigDual ι b.pt a c ≃ₗ[Q] eigDual ι X a c × eigDual ι Y a c :=
  LinearEquiv.ofLinearMap ((pull b.inl).prod (pull b.inr))
    ((pull b.fst).coprod (pull b.snd))
    (by
      ext f x <;> simp [← pull_comp, pull_zero])
    (by
      ext f x
      have h := congrArg (fun g => (pull (ι := ι) (a := a) (c := c) g f : b.pt →ₗ[k] Q) x) total
      simp only [pull_add, pull_comp, Submodule.coe_add, LinearMap.add_apply] at h
      simpa using h)

end eigDual

variable (ι)

/-- **Finite-dimensionality**: if `M` is finitely generated as a right `B`-module, its space of
eigen-functionals is finite-dimensional over `Q` (a functional is determined by its values on
generators). -/
lemma finiteDimensional_eigDual {M : GrBimod A B} (hM : RightFG M) (a : A) (c : Q) :
    FiniteDimensional Q (eigDual ι M a c) := by
  obtain ⟨n, _, g, -, -, hgen⟩ := hM
  let φ : eigDual ι M a c →ₗ[Q] (n → Q) :=
    { toFun := fun f i => (f : M →ₗ[k] Q) (g i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective φ fun f f' h => ?_
  ext x
  have hx := hgen x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, b, rfl⟩ := hy
    rw [f.2.1, f'.2.1]
    exact congrArg (· * ι b) (congrFun h i)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx =>
    simp only [map_smul]
    exact congrArg (r • ·) hx

/-- **Additivity** of `dim_Q eigDual` on biproducts of finitely generated bimodules. -/
lemma finrank_eigDual_pt {X Y : GrBimod A B} (b : BinaryBicone X Y)
    (total : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) (hX : RightFG X) (hY : RightFG Y)
    (a : A) (c : Q) :
    Module.finrank Q (eigDual ι b.pt a c) =
      Module.finrank Q (eigDual ι X a c) + Module.finrank Q (eigDual ι Y a c) := by
  have := finiteDimensional_eigDual ι hX a c
  have := finiteDimensional_eigDual ι hY a c
  have := Module.Free.of_divisionRing Q (eigDual ι X a c)
  have := Module.Free.of_divisionRing Q (eigDual ι Y a c)
  rw [(eigDual.equivProd b total).finrank_eq, Module.finrank_prod]

/-- **Invariance** of `dim_Q eigDual` under isomorphisms (of any degree). -/
lemma finrank_eigDual_iso {M N : GrBimod A B} (e : M ≅ N) (a : A) (c : Q) :
    Module.finrank Q (eigDual ι M a c) = Module.finrank Q (eigDual ι N a c) :=
  (eigDual.equivOfIso e).finrank_eq.symm

end GrBimod

end CatSW

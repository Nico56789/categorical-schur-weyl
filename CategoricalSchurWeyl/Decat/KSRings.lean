/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.KSFinite
public import CategoricalSchurWeyl.Soergel.BottSamelson
public import CategoricalSchurWeyl.Soergel.Freeness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Finiteness properties of the rings `R^J` and of singular Soergel bimodules

Let `k` be a field.

* `invariants_fg`, `isNoetherianRing_invariants`: `R^J` is a finitely generated `k`-algebra,
  hence Noetherian;
* `isIntegral_X`, `finite_invariants`: `R` is a finite `R^J`-module (each variable is a root of
  `∏_j (T - x_j)`, whose coefficients are symmetric);
* `exists_invariants_gens`: for `I ⊆ J'`, `R^I` is a finitely generated `R^{J'}`-module;
* `Rinv.finiteDimensional_deg`: the homogeneous components of `R^J` are finite-dimensional;
* `stepBimod_rightFG`, `BS_rightFG`, **`IsSingSoergel.rightFG`**: singular Soergel bimodules are
  finitely generated as right modules by homogeneous elements.
-/

@[expose] public section

namespace CatSW

open MvPolynomial GrBimod

universe u

variable (k : Type u) [Field k] (m : ℕ)

/-- `R^J` is a finitely generated `k`-algebra. -/
lemma invariants_fg (J : Set (Fin (m - 1))) : (invariants k m J).FG := by
  rw [invariants_eq_adjoin_esymm]
  have hfin : {g | ∃ a r, 1 ≤ r ∧ r ≤ (blockOf J a).card ∧
      g = (esymmOn (blockOf J a) r : MvPolynomial (Fin m) k)}.Finite := by
    refine (Set.finite_range fun p : Fin m × Fin (m + 1) =>
      (esymmOn (blockOf J p.1) p.2 : MvPolynomial (Fin m) k)).subset ?_
    rintro _ ⟨a, r, -, hr, rfl⟩
    have : r < m + 1 := by
      have := Finset.card_le_univ (blockOf J a)
      simp only [Fintype.card_fin] at this
      omega
    exact ⟨(a, ⟨r, this⟩), rfl⟩
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩

/-- `R^J` is Noetherian. -/
lemma isNoetherianRing_invariants (J : Set (Fin (m - 1))) :
    IsNoetherianRing (invariants k m J) := by
  have : Algebra.FiniteType k (invariants k m J) :=
    (Subalgebra.fg_iff_finiteType _).1 (invariants_fg k m J)
  exact Algebra.FiniteType.isNoetherianRing k _

/-- Each variable is integral over `R^J`. -/
lemma isIntegral_X (J : Set (Fin (m - 1))) (i : Fin m) :
    IsIntegral (invariants k m J) (X i : MvPolynomial (Fin m) k) := by
  classical
  let p : Polynomial (MvPolynomial (Fin m) k) :=
    ∏ j : Fin m, (Polynomial.X - Polynomial.C (X j))
  have hp : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
  have hinv : ∀ σ : Equiv.Perm (Fin m),
      p.map (rename σ : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m) k).toRingHom = p := by
    intro σ
    simp only [p, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    exact Equiv.prod_comp σ (fun j => Polynomial.X - Polynomial.C (X j))
  have hlifts : p ∈ Polynomial.lifts (algebraMap (invariants k m J) (MvPolynomial (Fin m) k)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨p.coeff n, fun j _ => ?_⟩, rfl⟩
    have := congrArg (fun q => q.coeff n) (hinv (simpleSwap m j))
    simpa [Polynomial.coeff_map] using this
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hp
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq]
  simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- `R` is a finite `R^J`-module. -/
lemma finite_invariants (J : Set (Fin (m - 1))) :
    Module.Finite (invariants k m J) (MvPolynomial (Fin m) k) := by
  have hint : Algebra.IsIntegral (invariants k m J) (MvPolynomial (Fin m) k) := by
    constructor
    intro f
    have h : Algebra.adjoin k (Set.range (X : Fin m → MvPolynomial (Fin m) k)) ≤
        (integralClosure (invariants k m J) (MvPolynomial (Fin m) k)).restrictScalars k :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact isIntegral_X k m J i)
    rw [adjoin_range_X] at h
    exact h (Algebra.mem_top (x := f))
  have : Algebra.FiniteType (invariants k m J) (MvPolynomial (Fin m) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  exact Algebra.IsIntegral.finite

/-- For `I ⊆ J'`, `R^I` is a finitely generated `R^{J'}`-module. -/
lemma exists_invariants_gens {I J' : Set (Fin (m - 1))} (h : I ⊆ J') :
    ∃ s : Finset (MvPolynomial (Fin m) k), (∀ f ∈ s, f ∈ invariants k m I) ∧
      ∀ x ∈ invariants k m I, ∃ a : s → MvPolynomial (Fin m) k,
        (∀ f, a f ∈ invariants k m J') ∧ x = ∑ f : s, (f : MvPolynomial (Fin m) k) * a f := by
  have := isNoetherianRing_invariants k m J'
  have := finite_invariants k m J'
  let S : Submodule (invariants k m J') (MvPolynomial (Fin m) k) :=
    { carrier := invariants k m I
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := fun a x hx => by
        rw [Subalgebra.smul_def]
        exact mul_mem (invariants_antitone h a.2) hx }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian S
  refine ⟨s, fun f hf => ?_, fun x hx => ?_⟩
  · have : f ∈ S := by rw [← hs]; exact Submodule.subset_span hf
    exact this
  · have hxS : x ∈ Submodule.span (invariants k m J') (s : Set (MvPolynomial (Fin m) k)) := by
      rw [hs]; exact hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 hxS
    refine ⟨fun f => c f, fun f => (c f).2, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [mul_comm]
    exact Subalgebra.smul_def _ _

/-- The polynomials of degree `d` (for `deg x_i = 2`) form a finite-dimensional space. -/
lemma finiteDimensional_polyDeg (d : ℤ) : FiniteDimensional k (polyDeg k m d) := by
  show FiniteDimensional k (weightedHomogeneousSubmodule k (twoWeight m) d)
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  have hfin : {s : Fin m →₀ ℕ | Finsupp.weight (twoWeight m) s = d}.Finite := by
    refine (Finsupp.finite_of_nat_weight_eq (fun _ : Fin m => 1) (fun _ => one_ne_zero)
      (d / 2).toNat).subset ?_
    intro s hs
    simp only [Set.mem_ofPred_eq, weight_twoWeight] at hs ⊢
    have : Finsupp.weight (fun _ : Fin m => (1 : ℕ)) s = s.degree := by
      rw [Finsupp.weight_apply, Finsupp.degree_apply]
      simp [Finsupp.sum]
    rw [this]
    omega
  have := hfin.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport k _)

/-- The homogeneous components of `R^J` are finite-dimensional. -/
lemma Rinv.finiteDimensional_deg (J : Set (Fin (m - 1))) (d : ℤ) :
    FiniteDimensional k ((Rinv k m J).deg d) := by
  have := finiteDimensional_polyDeg k m d
  let f : (Rinv k m J).deg d →ₗ[k] polyDeg k m d :=
    { toFun := fun x => ⟨((x : Rinv k m J) : MvPolynomial (Fin m) k), x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f (fun x y hxy => by
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact this)

variable {k m}

/-- The step bimodules are finitely generated on the right by homogeneous elements. -/
lemma stepBimod_rightFG (J J' : Set (Fin (m - 1))) : RightFG (stepBimod k m J J') := by
  classical
  obtain ⟨s, hs, hgen⟩ := exists_invariants_gens k m (I := J ∩ J') (J' := J')
    Set.inter_subset_right
  let D := s.sup totalDegree
  let g : s × Fin (D + 1) → Rinv k m (J ∩ J') := fun p =>
    (Rinv.mk (homogeneousComponent p.2 (p.1 : MvPolynomial (Fin m) k))
      (homogeneousComponent_mem_invariants (hs _ p.1.2) _) : Rinv k m (J ∩ J'))
  refine RightFG.of_fintype (M := stepBimod k m J J') g (fun p => 2 * (p.2 : ℤ)) (fun p => ?_) (fun x => ?_)
  · exact mem_polyDeg_two_mul.2 (homogeneousComponent_isHomogeneous _ _)
  · let x' : Rinv k m (J ∩ J') := x
    obtain ⟨a, ha, hx⟩ := hgen (x' : MvPolynomial (Fin m) k) (Rinv.coe_mem x')
    have hx' : x' = ∑ p : s × Fin (D + 1), g p *
        Rinv.incl Set.inter_subset_right (Rinv.mk (a p.1) (ha p.1) : Rinv k m J') := by
      apply Rinv.ext
      rw [hx, Rinv.coe_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [Rinv.coe_mul, Rinv.coe_incl, Rinv.coe_mk, g]
      rw [← Finset.sum_mul]
      congr 1
      have hdeg : (f : MvPolynomial (Fin m) k).totalDegree ≤ D := Finset.le_sup f.2
      rw [Fin.sum_univ_eq_sum_range
        (fun e => homogeneousComponent e (f : MvPolynomial (Fin m) k)) (D + 1)]
      conv_lhs => rw [← sum_homogeneousComponent (f : MvPolynomial (Fin m) k)]
      apply Finset.sum_subset
      · intro e he
        simp only [Finset.mem_range] at he ⊢
        omega
      · intro e _ he
        simp only [Finset.mem_range, not_lt] at he
        exact homogeneousComponent_eq_zero _ _ (by omega)
    have hmem : x' ∈ rspan (stepBimod k m J J') g := by
      rw [hx']
      exact Submodule.sum_mem _ fun p _ => by
        have := ract_mem_rspan (stepBimod k m J J') g p (Rinv.mk (a p.1) (ha p.1))
        rwa [stepBimod_ract_apply] at this
    exact hmem

/-- Bott–Samelson bimodules are finitely generated on the right by homogeneous elements. -/
lemma BS_rightFG {J K : Set (Fin (m - 1))} (e : SingExpr m J K) : RightFG (BS k e) := by
  induction e with
  | nil J => exact RightFG.regular' _
  | cons h e ih => exact RightFG.tensor (stepBimod_rightFG _ _) ih

/-- **Singular Soergel bimodules are finitely generated on the right by homogeneous
elements.** -/
lemma IsSingSoergel.rightFG {J K : Set (Fin (m - 1))} {M : Rinv k m J ⟶ Rinv k m K}
    (hM : IsSingSoergel k m J K M) : RightFG M := by
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, he⟩ := hM
  refine RightFG.of_iso (RightFG.directSum fun j => ?_) e he
  obtain ⟨ej, hej⟩ := hX j
  refine RightFG.shift (RightFG.of_isGradedSummand ?_ (hN j)) _
  rw [← hej]
  exact BS_rightFG ej

end CatSW

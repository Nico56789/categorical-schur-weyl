/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Graded.Pi
public import CategoricalSchurWeyl.Soergel.WeakComp
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# The graded rings `R^J` of the paper (Sections 3.1 and 5.1)

Let `k` be a commutative ring and `R = k[x_1, …, x_m] = MvPolynomial (Fin m) k`, graded by
`deg x_i = 2` (paper, Section 3.1).

* `CatSW.polyDeg k m d` : the degree-`d` part of `R` for this grading (as a weighted homogeneous
  submodule with all weights `2`); it is `0` when `d` is odd or negative, and consists of the
  polynomials homogeneous of usual degree `e` when `d = 2 e` (`mem_polyDeg_two_mul`).
* `CatSW.Rinv k m J : GrAlg k` : the graded ring `R^J` of `J`-invariant polynomials.
* `CatSW.Rinv.incl h : GrAlg.Hom (Rinv k m J') (Rinv k m J)` for `h : J ⊆ J'` : the inclusion
  `R^{J'} ⊆ R^J`.
* `CatSW.RR k m = Rinv k m ∅` : the polynomial ring `R` itself, with `RR.equiv : RR k m ≃ₐ[k] R`
  and the variables `RR.X i`.
* `CatSW.AA k n m = ∏_{μ} R^{L(μ)}` : the total algebra of weights (Definition 4.2 (R1)).
* Elementary and complete homogeneous symmetric polynomials of blocks: `Rinv.esymm`,
  `hsymmOn`, `Rinv.hsymm`, and the identity `∑_{j=0}^{r} (-1)^j e_j(T) h_{r-j}(T) = 0` for
  `r ≥ 1` (`sum_neg_one_pow_esymmOn_mul_hsymmOn`).
-/

@[expose] public section

open MvPolynomial

namespace CatSW

universe u

/-! ### The grading `deg x_i = 2` on the polynomial ring -/

section PolyDeg

variable (k : Type u) [CommRing k] (m : ℕ)

/-- The weights `deg x_i = 2`. -/
abbrev twoWeight : Fin m → ℤ := fun _ => 2

/-- The degree-`d` part of `R = k[x_1, …, x_m]` for the grading `deg x_i = 2`. -/
abbrev polyDeg (d : ℤ) : Submodule k (MvPolynomial (Fin m) k) :=
  weightedHomogeneousSubmodule k (twoWeight m) d

variable {k m}

lemma weight_twoWeight (s : Fin m →₀ ℕ) :
    Finsupp.weight (twoWeight m) s = 2 * (s.degree : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, mul_comm]

lemma mem_polyDeg {d : ℤ} {f : MvPolynomial (Fin m) k} :
    f ∈ polyDeg k m d ↔ ∀ s : Fin m →₀ ℕ, f.coeff s ≠ 0 → 2 * (s.degree : ℤ) = d := by
  rw [mem_weightedHomogeneousSubmodule]
  simp only [IsWeightedHomogeneous, weight_twoWeight]

lemma isHomogeneous_iff_coeff {f : MvPolynomial (Fin m) k} {e : ℕ} :
    f.IsHomogeneous e ↔ ∀ s : Fin m →₀ ℕ, f.coeff s ≠ 0 → s.degree = e := by
  simp only [IsHomogeneous, IsWeightedHomogeneous]
  refine ⟨fun h s hs => ?_, fun h s hs => ?_⟩
  · rw [Finsupp.degree_eq_weight_one]; exact h hs
  · have := h s hs
    rw [Finsupp.degree_eq_weight_one] at this
    exact this

/-- In degree `2 e`, the grading `deg x_i = 2` consists of the polynomials homogeneous of
(usual) degree `e`. -/
lemma mem_polyDeg_two_mul {e : ℕ} {f : MvPolynomial (Fin m) k} :
    f ∈ polyDeg k m (2 * e) ↔ f.IsHomogeneous e := by
  rw [mem_polyDeg, isHomogeneous_iff_coeff]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  omega

/-- The odd and the negative degrees are zero. -/
lemma eq_zero_of_mem_polyDeg {d : ℤ} (hd : ¬ ∃ e : ℕ, d = 2 * e) {f : MvPolynomial (Fin m) k}
    (hf : f ∈ polyDeg k m d) : f = 0 := by
  ext s
  rw [show (0 : MvPolynomial (Fin m) k).coeff s = 0 by simp]
  by_contra hs
  exact hd ⟨s.degree, (mem_polyDeg.1 hf s hs).symm⟩

lemma polyDeg_eq_bot {d : ℤ} (hd : ¬ ∃ e : ℕ, d = 2 * e) : polyDeg k m d = ⊥ :=
  eq_bot_iff.2 fun _ hf => (Submodule.mem_bot k).2 (eq_zero_of_mem_polyDeg hd hf)

lemma X_mem_polyDeg (a : Fin m) : (X a : MvPolynomial (Fin m) k) ∈ polyDeg k m 2 := by
  have := (mem_polyDeg_two_mul (k := k) (m := m) (e := 1)).2 (isHomogeneous_X k a)
  simpa using this

lemma weightedHomogeneousComponent_two_mul (e : ℕ) (f : MvPolynomial (Fin m) k) :
    weightedHomogeneousComponent (twoWeight m) (2 * (e : ℤ)) f = homogeneousComponent e f := by
  classical
  ext s
  rw [coeff_weightedHomogeneousComponent, coeff_homogeneousComponent, weight_twoWeight]
  congr 1
  apply propext
  omega

lemma weightedHomogeneousComponent_twoWeight_eq_zero {d : ℤ} (hd : ¬ ∃ e : ℕ, d = 2 * e)
    (f : MvPolynomial (Fin m) k) : weightedHomogeneousComponent (twoWeight m) d f = 0 := by
  classical
  ext s
  rw [coeff_weightedHomogeneousComponent, weight_twoWeight]
  simp only [show ¬ (2 * (s.degree : ℤ) = d) from fun h => hd ⟨s.degree, h.symm⟩, ↓reduceIte]
  simp

/-- The homogeneous components (for `deg x_i = 2`) of an invariant polynomial are invariant. -/
lemma weightedHomogeneousComponent_mem_invariants {J : Set (Fin (m - 1))}
    {f : MvPolynomial (Fin m) k} (hf : f ∈ invariants k m J) (d : ℤ) :
    weightedHomogeneousComponent (twoWeight m) d f ∈ invariants k m J := by
  by_cases hd : ∃ e : ℕ, d = 2 * e
  · obtain ⟨e, rfl⟩ := hd
    rw [weightedHomogeneousComponent_two_mul]
    exact homogeneousComponent_mem_invariants hf e
  · rw [weightedHomogeneousComponent_twoWeight_eq_zero hd]
    exact zero_mem _

end PolyDeg

/-! ### The graded rings `R^J` -/

section Rinv

variable (k : Type u) [CommRing k] (m : ℕ) (J : Set (Fin (m - 1)))

/-- The grading of `R^J`: `(R^J)_d = R^J ∩ R_d`. -/
noncomputable def rinvDeg (d : ℤ) : Submodule k (invariants k m J) :=
  (polyDeg k m d).comap (invariants k m J).val.toLinearMap

instance rinvDeg.gradedMonoid : SetLike.GradedMonoid (rinvDeg k m J) where
  one_mem := show ((1 : invariants k m J) : MvPolynomial (Fin m) k) ∈ polyDeg k m 0 from
    isWeightedHomogeneous_one k _
  mul_mem := fun _ _ a b ha hb =>
    show ((a * b : invariants k m J) : MvPolynomial (Fin m) k) ∈ polyDeg k m _ from
      IsWeightedHomogeneous.mul ha hb

/-- The projection of `R^J` onto its component of degree `d`. -/
noncomputable def rinvProj (d : ℤ) : invariants k m J →ₗ[k] invariants k m J where
  toFun x := ⟨weightedHomogeneousComponent (twoWeight m) d x,
    weightedHomogeneousComponent_mem_invariants x.2 d⟩
  map_add' x y := Subtype.ext (map_add _ (x : MvPolynomial (Fin m) k) y)
  map_smul' c x := Subtype.ext (map_smul _ c (x : MvPolynomial (Fin m) k))

/-- The decomposition of `R^J` into its homogeneous components. -/
@[instance_reducible]
noncomputable def rinvDecomposition : DirectSum.Decomposition (rinvDeg k m J) :=
  GrBimod.decompositionOfProj (rinvDeg k m J) (rinvProj k m J)
    (fun _ _ hx => Subtype.ext (weightedHomogeneousComponent_eq_self hx))
    (fun d _ _ hx hne => Subtype.ext (hx.weightedHomogeneousComponent_ne d (Ne.symm hne)))
    (fun x => by
      have hx : x = ∑ e ∈ Finset.range ((x : MvPolynomial (Fin m) k).totalDegree + 1),
          (⟨homogeneousComponent e (x : MvPolynomial (Fin m) k),
            homogeneousComponent_mem_invariants x.2 e⟩ : invariants k m J) := by
        apply Subtype.ext
        show _ = (invariants k m J).val _
        rw [map_sum]
        exact (sum_homogeneousComponent _).symm
      rw [hx]
      refine Submodule.sum_mem _ fun e _ => Submodule.mem_iSup_of_mem (2 * (e : ℤ)) ?_
      show homogeneousComponent e (x : MvPolynomial (Fin m) k) ∈ polyDeg k m (2 * e)
      exact mem_polyDeg_two_mul.2 (homogeneousComponent_isHomogeneous e _))

/-- The paper's graded ring `R^J` of `J`-invariant polynomials, graded by `deg x_i = 2`. -/
noncomputable def Rinv : GrAlg k where
  carrier := invariants k m J
  deg := rinvDeg k m J
  gradedAlgebra :=
    { toDecomposition := rinvDecomposition k m J
      toGradedMonoid := rinvDeg.gradedMonoid k m J }

namespace Rinv

variable {k m J}

/-- The underlying polynomial of an element of `R^J`. -/
@[coe] noncomputable def toPoly (a : Rinv k m J) : MvPolynomial (Fin m) k :=
  Subtype.val (p := (· ∈ invariants k m J)) a

noncomputable instance : CoeOut (Rinv k m J) (MvPolynomial (Fin m) k) := ⟨toPoly⟩

/-- An invariant polynomial as an element of `R^J`. -/
noncomputable def mk (f : MvPolynomial (Fin m) k) (hf : f ∈ invariants k m J) : Rinv k m J :=
  (⟨f, hf⟩ : invariants k m J)

@[simp] lemma coe_mk (f : MvPolynomial (Fin m) k) (hf : f ∈ invariants k m J) :
    ((mk f hf : Rinv k m J) : MvPolynomial (Fin m) k) = f := rfl

lemma coe_mem (a : Rinv k m J) : (a : MvPolynomial (Fin m) k) ∈ invariants k m J :=
  Subtype.prop (p := (· ∈ invariants k m J)) a

@[simp] lemma mk_coe (a : Rinv k m J) : mk (a : MvPolynomial (Fin m) k) (coe_mem a) = a := rfl

lemma coe_injective : Function.Injective (toPoly : Rinv k m J → MvPolynomial (Fin m) k) :=
  Subtype.val_injective (p := (· ∈ invariants k m J))

@[ext] lemma ext {a b : Rinv k m J} (h : (a : MvPolynomial (Fin m) k) = b) : a = b :=
  coe_injective h

@[simp] lemma coe_inj {a b : Rinv k m J} : (a : MvPolynomial (Fin m) k) = b ↔ a = b :=
  coe_injective.eq_iff

@[simp] lemma coe_zero : ((0 : Rinv k m J) : MvPolynomial (Fin m) k) = 0 := rfl
@[simp] lemma coe_one : ((1 : Rinv k m J) : MvPolynomial (Fin m) k) = 1 := rfl
@[simp] lemma coe_add (a b : Rinv k m J) :
    ((a + b : Rinv k m J) : MvPolynomial (Fin m) k) = a + b := rfl
@[simp] lemma coe_mul (a b : Rinv k m J) :
    ((a * b : Rinv k m J) : MvPolynomial (Fin m) k) = a * b := rfl
@[simp] lemma coe_neg (a : Rinv k m J) :
    ((-a : Rinv k m J) : MvPolynomial (Fin m) k) = -a := rfl
@[simp] lemma coe_sub (a b : Rinv k m J) :
    ((a - b : Rinv k m J) : MvPolynomial (Fin m) k) = a - b := rfl
@[simp] lemma coe_smul (c : k) (a : Rinv k m J) :
    ((c • a : Rinv k m J) : MvPolynomial (Fin m) k) = c • (a : MvPolynomial (Fin m) k) := rfl
@[simp] lemma coe_pow (a : Rinv k m J) (n : ℕ) :
    ((a ^ n : Rinv k m J) : MvPolynomial (Fin m) k) = (a : MvPolynomial (Fin m) k) ^ n := rfl
@[simp] lemma coe_algebraMap (c : k) :
    ((algebraMap k (Rinv k m J) c : Rinv k m J) : MvPolynomial (Fin m) k) = C c := rfl

variable (k m J) in
/-- The inclusion `R^J ⊆ R` as a `k`-algebra map. -/
noncomputable def val : Rinv k m J →ₐ[k] MvPolynomial (Fin m) k := (invariants k m J).val

@[simp] lemma val_apply (a : Rinv k m J) : val k m J a = a := rfl

lemma val_injective : Function.Injective (val k m J) := coe_injective

@[simp] lemma coe_sum {ι : Type*} (s : Finset ι) (f : ι → Rinv k m J) :
    ((∑ i ∈ s, f i : Rinv k m J) : MvPolynomial (Fin m) k) = ∑ i ∈ s, (f i : MvPolynomial _ _) :=
  map_sum (val k m J) f s

@[simp] lemma coe_prod {ι : Type*} (s : Finset ι) (f : ι → Rinv k m J) :
    ((∏ i ∈ s, f i : Rinv k m J) : MvPolynomial (Fin m) k) = ∏ i ∈ s, (f i : MvPolynomial _ _) :=
  map_prod (val k m J) f s

lemma deg_eq (d : ℤ) : (Rinv k m J).deg d = rinvDeg k m J d := rfl

/-- The grading of `R^J`, in terms of the grading `deg x_i = 2` of `R`. -/
@[simp] lemma mem_deg {d : ℤ} {a : Rinv k m J} :
    a ∈ (Rinv k m J).deg d ↔ (a : MvPolynomial (Fin m) k) ∈ polyDeg k m d := Iff.rfl

/-- `(R^J)_{2e}` consists of the invariant polynomials homogeneous of degree `e`. -/
lemma mem_deg_two_mul {e : ℕ} {a : Rinv k m J} :
    a ∈ (Rinv k m J).deg (2 * e) ↔ (a : MvPolynomial (Fin m) k).IsHomogeneous e :=
  mem_polyDeg_two_mul

/-- `(R^J)_d = 0` for `d` odd or negative. -/
lemma deg_eq_bot {d : ℤ} (hd : ¬ ∃ e : ℕ, d = 2 * e) : (Rinv k m J).deg d = ⊥ :=
  eq_bot_iff.2 fun _ ha => (Submodule.mem_bot k).2 (ext (eq_zero_of_mem_polyDeg hd ha))

lemma eq_zero_of_mem_deg {d : ℤ} (hd : ¬ ∃ e : ℕ, d = 2 * e) {a : Rinv k m J}
    (ha : a ∈ (Rinv k m J).deg d) : a = 0 := by
  rw [deg_eq_bot hd] at ha
  exact (Submodule.mem_bot k).1 ha

@[simp] lemma one_mem_deg_zero : (1 : Rinv k m J) ∈ (Rinv k m J).deg 0 :=
  SetLike.GradedOne.one_mem

lemma algebraMap_mem_deg_zero (c : k) : algebraMap k (Rinv k m J) c ∈ (Rinv k m J).deg 0 :=
  SetLike.algebraMap_mem_graded _ c

/-- A variable `x_a` which is `J`-invariant, as an element of `R^J`. -/
noncomputable def X (a : Fin m) (h : (MvPolynomial.X a : MvPolynomial (Fin m) k) ∈ invariants k m J) :
    Rinv k m J :=
  mk (MvPolynomial.X a) h

@[simp] lemma coe_X (a : Fin m) (h : (MvPolynomial.X a : MvPolynomial (Fin m) k) ∈ invariants k m J) :
    ((X a h : Rinv k m J) : MvPolynomial (Fin m) k) = MvPolynomial.X a := rfl

lemma X_mem_deg (a : Fin m) (h : (MvPolynomial.X a : MvPolynomial (Fin m) k) ∈ invariants k m J) :
    X a h ∈ (Rinv k m J).deg 2 :=
  X_mem_polyDeg a

end Rinv

variable {k m}

/-- A variable `x_a` forming a `J`-block on its own is `J`-invariant. -/
lemma X_mem_invariants {J : Set (Fin (m - 1))} {a : Fin m}
    (h : ∀ c, SameBlock J a c → c = a) : (X a : MvPolynomial (Fin m) k) ∈ invariants k m J := by
  rw [mem_invariants_iff_swap]
  intro b c hbc
  rw [rename_X]
  congr 1
  by_cases hb : b = a
  · subst hb; rw [h c hbc, Equiv.swap_self, Equiv.refl_apply]
  · by_cases hc : c = a
    · subst hc; rw [h b hbc.symm, Equiv.swap_self, Equiv.refl_apply]
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm hc)

/-! ### Inclusions `R^{J'} ⊆ R^J` -/

namespace Rinv

/-- The inclusion `R^{J'} ⊆ R^J` for `J ⊆ J'`, a homomorphism of graded algebras. -/
noncomputable def incl {J J' : Set (Fin (m - 1))} (h : J ⊆ J') : GrAlg.Hom (Rinv k m J') (Rinv k m J) :=
  ⟨Subalgebra.inclusion (invariants_antitone h), fun ha => ha⟩

variable {J J' J'' : Set (Fin (m - 1))}

@[simp] lemma coe_incl (h : J ⊆ J') (a : Rinv k m J') :
    ((incl h a : Rinv k m J) : MvPolynomial (Fin m) k) = a := rfl

lemma incl_mk (h : J ⊆ J') (f : MvPolynomial (Fin m) k) (hf : f ∈ invariants k m J') :
    incl h (mk f hf) = mk f (invariants_antitone h hf) := rfl

@[simp] lemma incl_refl : incl (subset_refl J) = GrAlg.Hom.id (Rinv k m J) := rfl

lemma incl_id (h : J ⊆ J) : incl h = GrAlg.Hom.id (Rinv k m J) := rfl

@[simp] lemma incl_comp (h : J ⊆ J') (h' : J' ⊆ J'') :
    (incl h).comp (incl h') = incl (k := k) (h.trans h') := rfl

lemma incl_incl (h : J ⊆ J') (h' : J' ⊆ J'') (a : Rinv k m J'') :
    incl h (incl h' a) = incl (h.trans h') a := rfl

lemma incl_injective (h : J ⊆ J') : Function.Injective (incl (k := k) h) := fun _ _ hab =>
  ext (congrArg toPoly hab : _)

end Rinv

/-! ### The polynomial ring `R = R^∅` -/

variable (k m) in
/-- The polynomial ring `R = k[x_1, …, x_m]` itself, as the graded ring `R^∅`. -/
noncomputable abbrev RR : GrAlg k := Rinv k m ∅

namespace RR

/-- `R^∅` is the whole polynomial ring. -/
noncomputable def equiv : RR k m ≃ₐ[k] MvPolynomial (Fin m) k :=
  (Subalgebra.equivOfEq _ _ (invariants_empty (k := k) (m := m))).trans Subalgebra.topEquiv

@[simp] lemma equiv_apply (a : RR k m) : equiv a = (a : MvPolynomial (Fin m) k) := rfl

lemma mem_invariants_empty (f : MvPolynomial (Fin m) k) : f ∈ invariants k m ∅ :=
  fun j hj => absurd hj (Set.notMem_empty j)

@[simp] lemma coe_equiv_symm (f : MvPolynomial (Fin m) k) :
    ((equiv.symm f : RR k m) : MvPolynomial (Fin m) k) = f :=
  equiv.apply_symm_apply f

lemma equiv_symm_apply (f : MvPolynomial (Fin m) k) :
    (equiv.symm f : RR k m) = Rinv.mk f (mem_invariants_empty f) :=
  Rinv.ext (coe_equiv_symm f)

/-- The grading of `R^∅` is the grading `deg x_i = 2` of `R`. -/
lemma mem_deg_iff {d : ℤ} {a : RR k m} : a ∈ (RR k m).deg d ↔ equiv a ∈ polyDeg k m d := Iff.rfl

lemma equiv_symm_mem_deg {d : ℤ} {f : MvPolynomial (Fin m) k} (hf : f ∈ polyDeg k m d) :
    equiv.symm f ∈ (RR k m).deg d := by
  rw [mem_deg_iff, AlgEquiv.apply_symm_apply]; exact hf

/-- The variable `x_{i+1}` of `R`. -/
noncomputable def X (i : Fin m) : RR k m := Rinv.X i (mem_invariants_empty _)

@[simp] lemma coe_X (i : Fin m) : ((X i : RR k m) : MvPolynomial (Fin m) k) = MvPolynomial.X i :=
  rfl

@[simp] lemma equiv_X (i : Fin m) : equiv (X i : RR k m) = MvPolynomial.X i := rfl

lemma X_mem_deg (i : Fin m) : (X i : RR k m) ∈ (RR k m).deg 2 := Rinv.X_mem_deg i _

end RR

end Rinv

/-! ### The total algebra of weights -/

namespace WeakComp

/-- The entries of a weak composition of `m` are at most `m`. -/
lemma le_of_weakComp {n m : ℕ} (μ : WeakComp n m) (i : Fin (n + 1)) : μ.1 i ≤ m := by
  calc μ.1 i ≤ ∑ j, μ.1 j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = m := μ.2

/-- The weak compositions of `m` with `n + 1` parts form a finite type. -/
noncomputable instance instFintype (n m : ℕ) : Fintype (WeakComp n m) :=
  Fintype.ofInjective (fun μ : WeakComp n m => fun i : Fin (n + 1) =>
      (⟨μ.1 i, Nat.lt_succ_of_le (le_of_weakComp μ i)⟩ : Fin (m + 1)))
    (fun μ ν h => Subtype.ext (funext fun i => by
      have := congrFun h i
      simpa using this))

example (n m : ℕ) : DecidableEq (WeakComp n m) := inferInstance

end WeakComp

variable (k : Type u) [CommRing k] in
/-- The total algebra of weights `∏_{μ} R^{L(μ)}`, `μ` running over the weak compositions of `m`
with `n + 1` parts (Definition 4.2 (R1): `𝒱 = ⨁_μ 𝒱_μ`). -/
noncomputable abbrev AA (n m : ℕ) : GrAlg k :=
  GrAlg.pi (fun μ : WeakComp n m => Rinv k m (WeakComp.L μ))

/-! ### Elementary and complete homogeneous symmetric polynomials of blocks -/

section Symmetric

variable {k : Type u} [CommRing k] {m : ℕ}

lemma esymmOn_isHomogeneous (T : Finset (Fin m)) (r : ℕ) :
    (esymmOn T r : MvPolynomial (Fin m) k).IsHomogeneous r := by
  refine IsHomogeneous.sum _ _ _ fun t ht => ?_
  have := IsHomogeneous.prod t (fun i => (X i : MvPolynomial (Fin m) k)) (fun _ => 1)
    (fun i _ => isHomogeneous_X k i)
  simpa [(Finset.mem_powersetCard.1 ht).2] using this

/-- `e_r(Y)`, for the `J`-block `Y` of `a`, as an element of `R^J`, of degree `2 r`. -/
noncomputable def Rinv.esymm (J : Set (Fin (m - 1))) (a : Fin m) (r : ℕ) : Rinv k m J :=
  Rinv.mk (esymmOn (blockOf J a) r) (esymmOn_blockOf_mem_invariants J a r)

@[simp] lemma Rinv.coe_esymm (J : Set (Fin (m - 1))) (a : Fin m) (r : ℕ) :
    ((Rinv.esymm J a r : Rinv k m J) : MvPolynomial (Fin m) k) = esymmOn (blockOf J a) r := rfl

lemma Rinv.esymm_mem_deg (J : Set (Fin (m - 1))) (a : Fin m) (r : ℕ) :
    (Rinv.esymm J a r : Rinv k m J) ∈ (Rinv k m J).deg (2 * r) :=
  Rinv.mem_deg_two_mul.2 (esymmOn_isHomogeneous _ r)

/-- The complete homogeneous symmetric polynomial `h_r(T)`: the sum of all monomials of degree
`r` in the variables `x_i`, `i ∈ T`.  (The convention `h_r = 0` for `r < 0` is handled at the
call sites.) -/
noncomputable def hsymmOn (T : Finset (Fin m)) (r : ℕ) : MvPolynomial (Fin m) k :=
  ∑ s ∈ Finset.finsuppAntidiag T r, monomial s 1

lemma hsymmOn_eq_sum_prod (T : Finset (Fin m)) (r : ℕ) :
    (hsymmOn T r : MvPolynomial (Fin m) k) =
      ∑ s ∈ Finset.finsuppAntidiag T r, ∏ i ∈ T, X i ^ s i := by
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_finsuppAntidiag] at hs
  rw [monomial_eq, C_1, one_mul, Finsupp.prod]
  exact Finset.prod_subset hs.2 fun i _ hi => by
    rw [Finsupp.notMem_support_iff.1 hi, pow_zero]

@[simp] lemma hsymmOn_zero (T : Finset (Fin m)) : (hsymmOn T 0 : MvPolynomial (Fin m) k) = 1 := by
  have : Finset.finsuppAntidiag T (0 : ℕ) = {0} := by
    ext f
    simp only [Finset.mem_finsuppAntidiag, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      ext i
      by_cases hi : i ∈ T
      · exact (Finset.sum_eq_zero_iff.1 h1) i hi
      · exact Finsupp.notMem_support_iff.1 fun h => hi (h2 h)
    · rintro rfl; simp
  simp [hsymmOn, this]

lemma hsymmOn_isHomogeneous (T : Finset (Fin m)) (r : ℕ) :
    (hsymmOn T r : MvPolynomial (Fin m) k).IsHomogeneous r := by
  refine IsHomogeneous.sum _ _ _ fun s hs => isHomogeneous_monomial _ ?_
  rw [Finset.mem_finsuppAntidiag] at hs
  rw [Finsupp.degree_apply, ← hs.1]
  exact (Finset.sum_subset hs.2 fun i _ hi => Finsupp.notMem_support_iff.1 hi)

lemma rename_hsymmOn (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) (r : ℕ) :
    rename σ (hsymmOn T r : MvPolynomial (Fin m) k) = hsymmOn (T.map σ.toEmbedding) r := by
  rw [hsymmOn, hsymmOn, map_sum]
  simp only [rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain]
  refine Finset.sum_nbij' (fun s => Finsupp.equivMapDomain σ s)
    (fun s => Finsupp.equivMapDomain σ.symm s) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    simp only [Finset.mem_finsuppAntidiag] at hs ⊢
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_map]; simpa using hs.1
    · intro x hx
      rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hx
      rw [Finset.mem_map_equiv]
      exact hs.2 (Finsupp.mem_support_iff.2 hx)
  · intro s hs
    simp only [Finset.mem_finsuppAntidiag] at hs ⊢
    refine ⟨?_, ?_⟩
    · rw [← hs.1, Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ => by simp [Finsupp.equivMapDomain_apply]
    · intro x hx
      rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, Equiv.symm_symm] at hx
      have := hs.2 (Finsupp.mem_support_iff.2 hx)
      rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
  · intro s _
    ext x; simp
  · intro s _
    ext x; simp

/-- The complete homogeneous symmetric polynomials of a `J`-block are `J`-invariant. -/
lemma hsymmOn_blockOf_mem_invariants (J : Set (Fin (m - 1))) (a : Fin m) (r : ℕ) :
    (hsymmOn (blockOf J a) r : MvPolynomial (Fin m) k) ∈ invariants k m J := by
  rw [mem_invariants_iff_perm]
  intro σ hσ
  rw [rename_hsymmOn, blockOf_map_perm σ hσ]

/-- `h_r(Y)`, for the `J`-block `Y` of `a`, as an element of `R^J`, of degree `2 r`. -/
noncomputable def Rinv.hsymm (J : Set (Fin (m - 1))) (a : Fin m) (r : ℕ) : Rinv k m J :=
  Rinv.mk (hsymmOn (blockOf J a) r) (hsymmOn_blockOf_mem_invariants J a r)

@[simp] lemma Rinv.coe_hsymm (J : Set (Fin (m - 1))) (a : Fin m) (r : ℕ) :
    ((Rinv.hsymm J a r : Rinv k m J) : MvPolynomial (Fin m) k) = hsymmOn (blockOf J a) r := rfl

lemma Rinv.hsymm_mem_deg (J : Set (Fin (m - 1))) (a : Fin m) (r : ℕ) :
    (Rinv.hsymm J a r : Rinv k m J) ∈ (Rinv k m J).deg (2 * r) :=
  Rinv.mem_deg_two_mul.2 (hsymmOn_isHomogeneous _ r)

/-! #### The identity `∑_j (-1)^j e_j h_{r-j} = 0` -/

open PowerSeries in
/-- The generating series `∑_r h_r(T) t^r = ∏_{i ∈ T} 1/(1 - x_i t)`. -/
lemma mk_hsymmOn (T : Finset (Fin m)) :
    (PowerSeries.mk fun r => (hsymmOn T r : MvPolynomial (Fin m) k)) =
      ∏ i ∈ T, PowerSeries.mk fun n => (X i : MvPolynomial (Fin m) k) ^ n := by
  ext r
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod, hsymmOn_eq_sum_prod]
  simp

open PowerSeries in
/-- The generating series `∑_j (-1)^j e_j(T) t^j = ∏_{i ∈ T} (1 - x_i t)`. -/
lemma mk_esymmOn (T : Finset (Fin m)) :
    (PowerSeries.mk fun j => (-1) ^ j * (esymmOn T j : MvPolynomial (Fin m) k)) =
      ∏ i ∈ T, (1 - PowerSeries.C (X i : MvPolynomial (Fin m) k) * PowerSeries.X) := by
  induction T using Finset.induction_on with
  | empty =>
    ext j
    rcases j with _ | j
    · simp
    · have : Finset.powersetCard (j + 1) (∅ : Finset (Fin m)) = ∅ :=
        Finset.powersetCard_eq_empty.2 (by simp)
      simp [esymmOn, this]
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    ext j
    rcases j with _ | j
    · simp [sub_mul, mul_assoc]
    · rw [PowerSeries.coeff_mk, esymmOn_insert ha, sub_mul, one_mul, map_sub, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, pow_succ]
      ring_nf

open PowerSeries in
lemma geom_mul_one_sub (x : MvPolynomial (Fin m) k) :
    (PowerSeries.mk fun n => x ^ n) * (1 - PowerSeries.C x * PowerSeries.X) = 1 := by
  have := congrArg (rescale x) (mk_one_mul_one_sub_eq_one (MvPolynomial (Fin m) k))
  rw [map_mul, map_sub, map_one, rescale_X, rescale_mk] at this
  simpa only [Pi.one_apply, mul_one] using this

/-- The standard identity `∑_{j=0}^{r} (-1)^j e_j(T) h_{r-j}(T) = 0` for `r ≥ 1`. -/
theorem sum_neg_one_pow_esymmOn_mul_hsymmOn (T : Finset (Fin m)) {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range (r + 1),
      (-1) ^ j * (esymmOn T j : MvPolynomial (Fin m) k) * hsymmOn T (r - j) = 0 := by
  have h1 : (PowerSeries.mk fun j => (-1) ^ j * (esymmOn T j : MvPolynomial (Fin m) k)) *
      (PowerSeries.mk fun r => (hsymmOn T r : MvPolynomial (Fin m) k)) = 1 := by
    rw [mk_esymmOn, mk_hsymmOn, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [mul_comm, geom_mul_one_sub]
  have h2 := congrArg (PowerSeries.coeff r) h1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  simpa [PowerSeries.coeff_one, show r ≠ 0 by omega] using h2

end Symmetric

end CatSW

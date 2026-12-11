/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.SingIndepDual
public import CategoricalSchurWeyl.Decat.Concrete
public import CategoricalSchurWeyl.Decat.KSRings

/-!
# An additive invariant `[^J𝓑^∅] → ℤ` from eigen-functionals (generic fibre)

Auxiliary material for `Decat/SingIndep.lean`.  Let `Q = Frac(R)`, `R = k[x_1, …, x_m]`, and
`ι : R → Q` the inclusion.  For `a ∈ R^J` and `c ∈ Q`, and `M ∈ ^J𝓑^∅`, let

  `n_{a,c}(M) = dim_Q {f : M → Q | f(x r) = f(x) r, f(a x) = c f(x)}`

(`GrBimod.eigDual`).  It is finite (`IsSingSoergel.rightFG`), invariant under isomorphisms of
any degree, additive on direct sums, hence induces a group homomorphism
`nInv a c : [^J𝓑^∅] → ℤ` (`K0.lift`) with `nInv (p • x) = p(1) nInv x` (`nInv_smul`), where
`p(1)` is the value at `v = 1` of `p ∈ 𝒜 = ℤ[v, v⁻¹]` (`evalOne`).

We also prove the facts about `𝒜` used in the proof of linear independence: a Laurent polynomial
vanishing at `1` is divisible by `v - 1` (`dvd_of_evalOne_eq_zero`), and a nonzero Laurent
polynomial is not divisible by all powers of `v - 1` (`exists_not_dvd_pow`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits HomGrading GrBimod

universe u

namespace Vmn

/-! ### Laurent polynomials at `v = 1` -/

/-- Evaluation of `p ∈ 𝒜 = ℤ[v, v⁻¹]` at `v = 1`. -/
noncomputable def evalOne : LaurentPolynomial ℤ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

@[simp] lemma evalOne_C_mul_T (r n : ℤ) :
    evalOne (LaurentPolynomial.C r * LaurentPolynomial.T n) = r := by
  simp [evalOne]

@[simp] lemma evalOne_T (n : ℤ) : evalOne (LaurentPolynomial.T n) = 1 := by
  simp [evalOne, LaurentPolynomial.eval₂_T]

lemma evalOne_toLaurent (p : Polynomial ℤ) : evalOne (Polynomial.toLaurent p) = p.eval 1 := by
  rw [evalOne, LaurentPolynomial.eval₂_toLaurent]
  rfl

/-- A Laurent polynomial vanishing at `v = 1` is divisible by `v - 1`. -/
lemma dvd_of_evalOne_eq_zero {p : LaurentPolynomial ℤ} (hp : evalOne p = 0) :
    (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℤ) ∣ p := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  have h1 : f.eval 1 = 0 := by
    rw [← evalOne_toLaurent, hf, map_mul, hp, zero_mul]
  have h2 : (Polynomial.X - Polynomial.C 1) ∣ f := Polynomial.dvd_iff_isRoot.2 h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨Polynomial.toLaurent g * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
  have : p = Polynomial.toLaurent f * LaurentPolynomial.T (-(n : ℤ)) := by
    rw [hf, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      mul_one]
  rw [this, hg, map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_one,
    mul_assoc]

/-- A nonzero Laurent polynomial is not divisible by all powers of `v - 1`. -/
lemma exists_not_dvd_pow {p : LaurentPolynomial ℤ} (hp : p ≠ 0) :
    ∃ N : ℕ, ¬ (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℤ) ^ N ∣ p := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact hp ((IsUnit.mul_left_eq_zero (LaurentPolynomial.isUnit_T _)).1 hf.symm)
  refine ⟨f.natDegree + 1, fun ⟨u, hu⟩ => ?_⟩
  obtain ⟨j, g, hg⟩ := LaurentPolynomial.exists_T_pow u
  -- `f X^j = (X - 1)^N g X^n` in `ℤ[X]`
  have key : f * Polynomial.X ^ j =
      (Polynomial.X - Polynomial.C 1) ^ (f.natDegree + 1) * (g * Polynomial.X ^ n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, map_mul, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow,
      map_pow, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, map_one, hg, hf, hu]
    ring
  have hfX : f * Polynomial.X ^ j ≠ 0 := mul_ne_zero hf0 (pow_ne_zero _ Polynomial.X_ne_zero)
  have hdvd : (Polynomial.X - Polynomial.C 1) ^ (f.natDegree + 1) ∣ f * Polynomial.X ^ j :=
    ⟨_, key⟩
  rw [← Polynomial.le_rootMultiplicity_iff hfX, Polynomial.rootMultiplicity_mul hfX] at hdvd
  have hX : Polynomial.rootMultiplicity 1 (Polynomial.X ^ j : Polynomial ℤ) = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro h
    simp at h
  rw [hX, add_zero] at hdvd
  have hle : Polynomial.rootMultiplicity 1 f ≤ f.natDegree := by
    refine (Polynomial.rootMultiplicity_le_iff hf0 1 f.natDegree).2 fun hd => ?_
    have := Polynomial.natDegree_le_of_dvd hd hf0
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at this
    omega
  omega

/-! ### The invariant -/

variable (k : Type u) [Field k] (m : ℕ)

/-- `Q = Frac(k[x_1, …, x_m])`. -/
abbrev QF := FractionRing (MvPolynomial (Fin m) k)

/-- `ι : R = R^∅ → Q`. -/
noncomputable def ιQ : RR k m →ₐ[k] QF k m :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Fin m) k) (QF k m)).comp (Rinv.val k m ∅)

lemma ιQ_apply (r : RR k m) :
    ιQ k m r = algebraMap (MvPolynomial (Fin m) k) (QF k m) (r : MvPolynomial (Fin m) k) := rfl

variable {k m} {J : Set (Fin (m - 1))}

/-- `n_{a,c}(M) = dim_Q eigDual(M)`, on objects of `(^J𝓑^∅)^gr`. -/
noncomputable def nObj (a : Rinv k m J) (c : QF k m) (X : Deg0 (SBim k m J ∅)) : ℤ :=
  (Module.finrank (QF k m) (eigDual (ιQ k m) X.obj.obj a c) : ℤ)

lemma nObj_iso (a : Rinv k m J) (c : QF k m) {X Y : Deg0 (SBim k m J ∅)} (e : X ≅ Y) :
    nObj a c X = nObj a c Y := by
  unfold nObj
  exact congrArg Nat.cast
    (finrank_eigDual_iso (ιQ k m) ((IsSingSoergel k m J ∅).ι.mapIso (Deg0.isoObj e)) a c)

lemma nObj_bil (a : Rinv k m J) (c : QF k m) {X Y : Deg0 (SBim k m J ∅)} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) : nObj a c b.pt = nObj a c X + nObj a c Y := by
  have total := IsBilimit.binary_total hb
  let F : Deg0 (SBim k m J ∅) ⥤ GrBimod (Rinv k m J) (Rinv k m ∅) :=
    wideSubcategoryInclusion (deg0 (SBim k m J ∅)) ⋙ (IsSingSoergel k m J ∅).ι
  have htot : (F.mapBinaryBicone b).fst ≫ (F.mapBinaryBicone b).inl +
      (F.mapBinaryBicone b).snd ≫ (F.mapBinaryBicone b).inr = 𝟙 (F.mapBinaryBicone b).pt :=
    congrArg (fun f => f.hom.hom) total
  unfold nObj
  rw [← Nat.cast_add]
  congr 1
  exact finrank_eigDual_pt (ιQ k m) (F.mapBinaryBicone b) htot
    (IsSingSoergel.rightFG X.obj.property) (IsSingSoergel.rightFG Y.obj.property) a c

/-- **The additive invariant** `n_{a,c} : [^J𝓑^∅] → ℤ`. -/
noncomputable def nInv (a : Rinv k m J) (c : QF k m) : KSing k m J →+ ℤ :=
  K0.lift (nObj a c) (nObj_iso a c) (nObj_bil a c)

lemma nInv_mkGr (a : Rinv k m J) (c : QF k m) (M : SBim k m J ∅) :
    nInv a c (K0.mkGr M) = (Module.finrank (QF k m) (eigDual (ιQ k m) M.obj a c) : ℤ) :=
  K0.lift_mk _ _ _ _

lemma nInv_shiftHom (a : Rinv k m J) (c : QF k m) (t : ℤ) (x : KSing k m J) :
    nInv a c (K0.shiftHom t x) = nInv a c x := by
  induction x using K0.induction_on_gr with
  | zero => simp
  | neg x h => simp [h]
  | add x y hx hy => simp [hx, hy]
  | mk M =>
    rw [K0.shiftHom_mkGr, nInv_mkGr, nInv_mkGr]
    exact congrArg Nat.cast (finrank_eigDual_iso (ιQ k m)
      ((IsSingSoergel k m J ∅).ι.mapIso (HasShift.shiftIso M t)) a c)

/-- `n_{a,c}(p • x) = p(1) n_{a,c}(x)`: the invariant does not see grading shifts. -/
lemma nInv_smul (a : Rinv k m J) (c : QF k m) (p : LaurentPolynomial ℤ) (x : KSing k m J) :
    nInv a c (p • x) = evalOne p * nInv a c x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_mul]
  | C_mul_T n r =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, K0.single_smul, map_zsmul, nInv_shiftHom,
      LaurentPolynomial.single_eq_C_mul_T, evalOne_C_mul_T, smul_eq_mul]

end Vmn

end CatSW

/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.BottSamelson
public import CategoricalSchurWeyl.Soergel.ClassicalRJRPoly

/-!
# `R ⊗_{R^J} R` is a graded direct summand of a classical Bott–Samelson bimodule

The paper (§3.2, `\label{sec:singSoergel}`, main.tex l. 749) states that `^∅𝓑^∅` is the usual
category of Soergel bimodules ("by [W] and the proof of Lemma 7.4 over any field").  The core of
the inclusion `^∅𝓑^∅ ⊆ 𝓑` is that, for every `J ⊆ S`, the bimodule `R ⊗_{R^J} R` (the
Bott–Samelson bimodule `BS(∅, J, ∅) = R^{∅∩J} ⊗_{R^J} R^{J∩∅}`) is a graded direct summand of a
classical Bott–Samelson bimodule `R ⊗_{R^{s_1}} R ⊗ ⋯ ⊗_{R^{s_d}} R` (no shift is needed).
This is `RJR_isGradedSummand_classical` below (`k` a commutative domain, e.g. a field).

## Proof

1. (`ClassicalRJRPoly.lean`) There is a word `w = s_1 ⋯ s_d` in the letters of `J` such that the
   Demazure operator `T = ∂_w = ∂_{s_1} ∘ ⋯ ∘ ∂_{s_d}` is a Frobenius trace `R → R^J`: it is
   `R^J`-linear, homogeneous, and there are dual bases `b_j, b'_j` of `R` over `R^J` with
   `g = ∑_j T(g b'_j) b_j = ∑_j T(g b_j) b'_j`.
2. On `D = BS(w) = R ⊗_{R^{s_1}} ⋯ ⊗_{R^{s_d}} R` there is a left `R`-linear trace
   `t_D(a_0 ⊗ a_1 ⊗ ⋯ ⊗ a_d) = a_0 ∂_{s_1}(a_1 ∂_{s_2}(⋯ ∂_{s_d}(a_d)⋯))` (`bsTrace`), and with
   `d_0 = 1 ⊗ ⋯ ⊗ 1` we have `t_D(d_0 · g) = ∂_w(g) = T(g)`.
3. (Frobenius retraction, `isGradedSummand_of_trace`.) The maps
   `i(a ⊗ b) = a · d_0 · b` and `p(z) = ∑_j t_D(z · b'_j) ⊗ b_j` are degree-`0` bimodule maps
   `R ⊗_{R^J} R ⇄ D` with `p ∘ i = id`.

This is the standard Frobenius-extension argument, with the long Demazure operator replaced by
`∂_w` for the word `w` produced block by block.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory MvPolynomial GrBimod

universe u

variable {k : Type u} [CommRing k] {m : ℕ}

/-! ### Identifications `R^K = R` for `K` without elements -/

/-- If `K` has no elements, `R^K` is the whole polynomial ring. -/
noncomputable def Rinv.equivOfEmpty (K : Set (Fin (m - 1))) (hK : ∀ j, j ∉ K) :
    Rinv k m K ≃ₐ[k] MvPolynomial (Fin m) k :=
  (Subalgebra.equivOfEq _ ⊤ (eq_top_iff.2 fun _ _ j hj => absurd hj (hK j))).trans
    Subalgebra.topEquiv

@[simp] lemma Rinv.equivOfEmpty_apply (K : Set (Fin (m - 1))) (hK : ∀ j, j ∉ K)
    (a : Rinv k m K) : Rinv.equivOfEmpty K hK a = (a : MvPolynomial (Fin m) k) := rfl

@[simp] lemma Rinv.coe_equivOfEmpty_symm (K : Set (Fin (m - 1))) (hK : ∀ j, j ∉ K)
    (f : MvPolynomial (Fin m) k) :
    (((Rinv.equivOfEmpty K hK).symm f : Rinv k m K) : MvPolynomial (Fin m) k) = f :=
  (Rinv.equivOfEmpty K hK).apply_symm_apply f

@[simp] lemma RR.equiv_symm_coe (a : RR k m) : RR.equiv.symm (a : MvPolynomial (Fin m) k) = a :=
  RR.equiv.symm_apply_apply a

/-! ### The trace `t_D` on a classical Bott–Samelson bimodule -/

section Trace

variable (s : Fin (m - 1))

variable (k m) in
/-- The first factor `R` of `R ⊗_{R^s} N`, as an `(R, R^s)`-bimodule. -/
noncomputable abbrev headBimod : GrBimod (RR k m) (Rinv k m {s}) :=
  GrBimod.ofAlgHoms (GrAlg.Hom.id (RR k m)) (Rinv.incl (Set.empty_subset {s}))

/-- `N` viewed as an `(R^s, R)`-bimodule. -/
noncomputable abbrev tailBimod (N : GrBimod (RR k m) (RR k m)) : GrBimod (Rinv k m {s}) (RR k m) :=
  GrBimod.restrict (Rinv.incl (Set.empty_subset {s})) (GrAlg.Hom.id (RR k m)) N

/-- `classicalBSList (s :: l) = R ⊗_{R^s} BS(l)` (definitionally). -/
lemma classicalBSList_cons (l : List (Fin (m - 1))) :
    classicalBSList k m (s :: l) =
      GrBimod.tensor (headBimod k m s) (tailBimod s (classicalBSList k m l)) := rfl

/-- The underlying polynomial of an element of the first factor. -/
noncomputable def headVal : headBimod k m s →ₗ[k] MvPolynomial (Fin m) k :=
  (Rinv.val k m ∅).toLinearMap

lemma headVal_ract (b : Rinv k m {s}) (x : headBimod k m s) :
    headVal s ((headBimod k m s).ract b x) = (b : MvPolynomial (Fin m) k) * headVal s x := rfl

lemma headVal_lact (a : RR k m) (x : headBimod k m s) :
    headVal s ((headBimod k m s).lact a x) = (a : MvPolynomial (Fin m) k) * headVal s x := rfl

/-- The element `1` of the first factor. -/
noncomputable def headOne : headBimod k m s := (1 : RR k m)

lemma headVal_headOne : headVal (k := k) s (headOne s) = 1 := rfl

lemma headOne_mem : headOne (k := k) s ∈ (headBimod k m s).deg 0 := Rinv.one_mem_deg_zero

/-- An element of `N`, viewed in `N` as an `(R^s, R)`-bimodule. -/
def tailOf {N : GrBimod (RR k m) (RR k m)} (z : N) : tailBimod s N := z

lemma tailBimod_ract_tailOf {N : GrBimod (RR k m) (RR k m)} (g : RR k m) (z : N) :
    (tailBimod s N).ract g (tailOf s z) = tailOf s (N.ract g z) := rfl

lemma tailOf_mem {N : GrBimod (RR k m) (RR k m)} {z : N} {n : ℤ} (hz : z ∈ N.deg n) :
    tailOf s z ∈ (tailBimod s N).deg n := hz

variable [IsDomain k] (N : GrBimod (RR k m) (RR k m)) (tN : N →ₗ[k] MvPolynomial (Fin m) k)

/-- `t_N`, viewed on `N` as an `(R^s, R)`-bimodule. -/
noncomputable def tailLin : tailBimod s N →ₗ[k] MvPolynomial (Fin m) k := tN

/-- The trace `a ⊗ z ↦ a ∂_s(t_N(z))` on `R ⊗_{R^s} N` (well defined when `t_N` is left
`R`-linear). -/
noncomputable def consTrace
    (htN : ∀ (a : RR k m) (z : N), tN (N.lact a z) = (a : MvPolynomial (Fin m) k) * tN z) :
    GrBimod.tensor (headBimod k m s) (tailBimod s N) →ₗ[k] MvPolynomial (Fin m) k :=
  GrBimod.lift
    ((LinearMap.mul k (MvPolynomial (Fin m) k)).compl₁₂ (headVal s) (dem s ∘ₗ tailLin s N tN))
    (fun b x (z : N) => by
      change headVal s ((headBimod k m s).ract b x) * dem s (tN z) =
        headVal s x * dem s (tN (N.lact (Rinv.incl (Set.empty_subset {s}) b) z))
      rw [headVal_ract, htN, Rinv.coe_incl,
        dem_mul_left s ((Rinv.coe_mem b) s (Set.mem_singleton s))]
      ring)

variable (htN : ∀ (a : RR k m) (z : N), tN (N.lact a z) = (a : MvPolynomial (Fin m) k) * tN z)

lemma consTrace_tmul (x : headBimod k m s) (z : tailBimod s N) :
    consTrace s N tN htN (GrBimod.tmul x z) =
      headVal s x * dem s (tN z) := rfl

lemma consTrace_tmul_tailOf (x : headBimod k m s) (z : N) :
    consTrace s N tN htN (GrBimod.tmul x (tailOf s z)) = headVal s x * dem s (tN z) := rfl

lemma consTrace_lact (a : RR k m) (z : GrBimod.tensor (headBimod k m s) (tailBimod s N)) :
    consTrace s N tN htN ((GrBimod.tensor (headBimod k m s) (tailBimod s N)).lact a z) =
      (a : MvPolynomial (Fin m) k) * consTrace s N tN htN z := by
  induction z using GrBimod.tensor_induction with
  | tmul x z =>
    rw [GrBimod.tensor_lact_tmul, consTrace_tmul, consTrace_tmul, headVal_lact, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | zero => simp only [map_zero, mul_zero]

/-- The trace `t_w : BS(w) → R`,
`t(a_0 ⊗ a_1 ⊗ ⋯ ⊗ a_d) = a_0 ∂_{s_1}(a_1 ∂_{s_2}(⋯ ∂_{s_d}(a_d)⋯))`, together with its left
`R`-linearity (needed to see that it is well defined). -/
noncomputable def bsTrace : (w : List (Fin (m - 1))) →
    {t : classicalBSList k m w →ₗ[k] MvPolynomial (Fin m) k //
      ∀ (a : RR k m) (z : classicalBSList k m w),
        t ((classicalBSList k m w).lact a z) = (a : MvPolynomial (Fin m) k) * t z}
  | [] => ⟨(Rinv.val k m ∅).toLinearMap, fun a z => map_mul (Rinv.val k m ∅) a z⟩
  | s :: l => ⟨consTrace s (classicalBSList k m l) (bsTrace l).1 (bsTrace l).2,
      consTrace_lact s (classicalBSList k m l) (bsTrace l).1 (bsTrace l).2⟩

variable (k m) in
/-- The element `d_0 = 1 ⊗ 1 ⊗ ⋯ ⊗ 1` of `BS(w)`. -/
noncomputable def bsUnit : (w : List (Fin (m - 1))) → classicalBSList k m w
  | [] => (1 : RR k m)
  | s :: l => GrBimod.tmul (M := headBimod k m s) (N := tailBimod s (classicalBSList k m l))
      (headOne s) (tailOf s (bsUnit l))

omit [IsDomain k] in
/-- `d_0 = 1 ⊗ ⋯ ⊗ 1` has degree `0`. -/
lemma bsUnit_mem : (w : List (Fin (m - 1))) → bsUnit k m w ∈ (classicalBSList k m w).deg 0
  | [] => Rinv.one_mem_deg_zero
  | s :: l => GrBimod.tmul_mem_deg' (i := 0) (j := 0) (headOne_mem s) (tailOf_mem s (bsUnit_mem l))
      rfl

/-- `t_w(d_0 · g) = ∂_w(g)`. -/
lemma bsTrace_ract_bsUnit : (w : List (Fin (m - 1))) → (g : RR k m) →
    (bsTrace w).1 ((classicalBSList k m w).ract g (bsUnit k m w)) =
      demWord w (g : MvPolynomial (Fin m) k)
  | [], g => by
    change ((g * 1 : RR k m) : MvPolynomial (Fin m) k) = _
    simp
  | s :: l, g => by
    change consTrace s (classicalBSList k m l) (bsTrace l).1 (bsTrace l).2
      ((GrBimod.tensor (headBimod k m s) (tailBimod s (classicalBSList k m l))).ract g
        (GrBimod.tmul (headOne s) (tailOf s (bsUnit k m l)))) = _
    rw [GrBimod.tensor_ract_tmul, tailBimod_ract_tailOf, consTrace_tmul_tailOf,
      bsTrace_ract_bsUnit l g, headVal_headOne, one_mul]
    rfl

/-- `t_w` is homogeneous of degree `-2 ℓ(w)`. -/
lemma bsTrace_mem_polyDeg : (w : List (Fin (m - 1))) → {n : ℤ} → {z : classicalBSList k m w} →
    z ∈ (classicalBSList k m w).deg n →
      (bsTrace w).1 z ∈ polyDeg k m (n - 2 * (w.length : ℤ))
  | [], n, z, hz => by
    change Rinv.val k m ∅ z ∈ polyDeg k m (n - 2 * ((0 : ℕ) : ℤ))
    rw [Nat.cast_zero, mul_zero, sub_zero]
    exact hz
  | s :: l, n, z, hz => by
    change z ∈ (GrBimod.tensor (headBimod k m s) (tailBimod s (classicalBSList k m l))).deg n
      at hz
    change consTrace s (classicalBSList k m l) (bsTrace l).1 (bsTrace l).2 z ∈ _
    refine GrBimod.tensor_deg_induction (motive := fun z =>
      consTrace s (classicalBSList k m l) (bsTrace l).1 (bsTrace l).2 z ∈
        polyDeg k m (n - 2 * ((s :: l).length : ℤ))) ?_ ?_ ?_ ?_ hz
    · intro i j x z hx hz hij
      rw [consTrace_tmul]
      have h1 := dem_mem_polyDeg s (bsTrace_mem_polyDeg l (n := j) (z := z) hz)
      have h2 := mul_mem_polyDeg (show headVal s x ∈ polyDeg k m i from hx) h1
      convert h2 using 2
      simp only [List.length_cons]; push_cast; omega
    · rw [map_zero]; exact zero_mem _
    · intro x y hx hy; rw [map_add]; exact add_mem hx hy
    · intro c x hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

omit [IsDomain k] in
/-- Polynomials invariant under all the letters of `w` act in the same way on both sides of
`BS(w)`. -/
lemma classicalBSList_lactEqRact (J : Set (Fin (m - 1))) {h : MvPolynomial (Fin m) k}
    (hh : h ∈ invariants k m J) : (w : List (Fin (m - 1))) → (∀ l ∈ w, l ∈ J) →
    GrBimod.LactEqRact (classicalBSList k m w) (RR.equiv.symm h) (RR.equiv.symm h)
  | [], _ => GrBimod.LactEqRact.regular' _
  | s :: l, hw => by
    have hs : h ∈ invariants k m {s} :=
      invariants_antitone (Set.singleton_subset_iff.2 (hw s List.mem_cons_self)) hh
    have e : (Rinv.incl (Set.empty_subset {s}) (Rinv.mk h hs) : RR k m) = RR.equiv.symm h :=
      Rinv.ext (by simp)
    refine GrBimod.LactEqRact.tensor (b := Rinv.mk h hs) (fun x => ?_) (fun z => ?_)
    · change (GrAlg.Hom.id (RR k m) (RR.equiv.symm h)) * (show RR k m from x) =
        Rinv.incl (Set.empty_subset {s}) (Rinv.mk h hs) * (show RR k m from x)
      rw [e]; rfl
    · change (classicalBSList k m l).lact (Rinv.incl (Set.empty_subset {s}) (Rinv.mk h hs)) z =
        (classicalBSList k m l).ract (GrAlg.Hom.id (RR k m) (RR.equiv.symm h)) z
      rw [e]
      exact classicalBSList_lactEqRact J hh l (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')) z

end Trace

/-! ### The Frobenius retraction `R ⊗_{R^J} R ⇄ D` -/

section Retraction

lemma rr_mul (f g : MvPolynomial (Fin m) k) :
    (RR.equiv.symm (f * g) : RR k m) = RR.equiv.symm f * RR.equiv.symm g := map_mul _ f g


variable (J : Set (Fin (m - 1)))

lemma notMem_empty_inter (j : Fin (m - 1)) : j ∉ (∅ ∩ J : Set (Fin (m - 1))) := fun h => h.1

lemma notMem_inter_empty (j : Fin (m - 1)) : j ∉ (J ∩ ∅ : Set (Fin (m - 1))) := fun h => h.2

/-- A polynomial as an element of the left factor `R^{∅ ∩ J} = R` of `R ⊗_{R^J} R`. -/
noncomputable def mkL : MvPolynomial (Fin m) k →ₗ[k] stepBimod k m ∅ J :=
  (Rinv.equivOfEmpty (∅ ∩ J) (notMem_empty_inter J)).symm.toLinearMap

/-- A polynomial as an element of the right factor `R^{J ∩ ∅} = R` of `R ⊗_{R^J} R`. -/
noncomputable def mkR : MvPolynomial (Fin m) k →ₗ[k] stepBimod k m J ∅ :=
  (Rinv.equivOfEmpty (J ∩ ∅) (notMem_inter_empty J)).symm.toLinearMap

/-- The underlying polynomial of an element of the left factor. -/
noncomputable def valL : stepBimod k m ∅ J →ₗ[k] MvPolynomial (Fin m) k :=
  (Rinv.equivOfEmpty (∅ ∩ J) (notMem_empty_inter J)).toLinearMap

/-- The underlying polynomial of an element of the right factor. -/
noncomputable def valR : stepBimod k m J ∅ →ₗ[k] MvPolynomial (Fin m) k :=
  (Rinv.equivOfEmpty (J ∩ ∅) (notMem_inter_empty J)).toLinearMap

variable {J}

lemma mkL_valL (x : stepBimod k m ∅ J) : mkL J (valL J x) = x :=
  (Rinv.equivOfEmpty (∅ ∩ J) (notMem_empty_inter J)).symm_apply_apply x

lemma mkR_valR (y : stepBimod k m J ∅) : mkR J (valR J y) = y :=
  (Rinv.equivOfEmpty (J ∩ ∅) (notMem_inter_empty J)).symm_apply_apply y

lemma valL_mkL (f : MvPolynomial (Fin m) k) : valL J (mkL (k := k) J f) = f :=
  (Rinv.equivOfEmpty (∅ ∩ J) (notMem_empty_inter J)).apply_symm_apply f

lemma valR_mkR (f : MvPolynomial (Fin m) k) : valR J (mkR (k := k) J f) = f :=
  (Rinv.equivOfEmpty (J ∩ ∅) (notMem_inter_empty J)).apply_symm_apply f

lemma valL_lact (c : RR k m) (x : stepBimod k m ∅ J) :
    valL J ((stepBimod k m ∅ J).lact c x) = (c : MvPolynomial (Fin m) k) * valL J x := rfl

lemma valL_ract (h : Rinv k m J) (x : stepBimod k m ∅ J) :
    valL J ((stepBimod k m ∅ J).ract h x) = (h : MvPolynomial (Fin m) k) * valL J x := rfl

lemma valR_lact (h : Rinv k m J) (y : stepBimod k m J ∅) :
    valR J ((stepBimod k m J ∅).lact h y) = (h : MvPolynomial (Fin m) k) * valR J y := rfl

lemma valR_ract (c : RR k m) (y : stepBimod k m J ∅) :
    valR J ((stepBimod k m J ∅).ract c y) = (c : MvPolynomial (Fin m) k) * valR J y := rfl

lemma lact_mkL (c : RR k m) (f : MvPolynomial (Fin m) k) :
    (stepBimod k m ∅ J).lact c (mkL J f) = mkL J ((c : MvPolynomial (Fin m) k) * f) := by
  rw [← mkL_valL ((stepBimod k m ∅ J).lact c (mkL J f)), valL_lact, valL_mkL]

lemma ract_mkR (c : RR k m) (f : MvPolynomial (Fin m) k) :
    (stepBimod k m J ∅).ract c (mkR J f) = mkR J (f * (c : MvPolynomial (Fin m) k)) := by
  rw [← mkR_valR ((stepBimod k m J ∅).ract c (mkR J f)), valR_ract, valR_mkR, mul_comm]

/-- The balancing relation of `R ⊗_{R^J} R` for an `R^J`-invariant polynomial `u`. -/
lemma tmul_mkL_mkR_mul {u : MvPolynomial (Fin m) k} (hu : u ∈ invariants k m J)
    (f g : MvPolynomial (Fin m) k) :
    GrBimod.tmul (mkL J f) (mkR J (u * g)) = GrBimod.tmul (mkL J (f * u)) (mkR J g) := by
  have h := GrBimod.tmul_ract (Rinv.mk u hu) (mkL (k := k) J f) (mkR J g)
  rw [← mkL_valL ((stepBimod k m ∅ J).ract _ _), ← mkR_valR ((stepBimod k m J ∅).lact _ _),
    valL_ract, valR_lact, valL_mkL, valR_mkR, Rinv.coe_mk, mul_comm u f] at h
  exact h.symm

lemma mkL_mem_deg {f : MvPolynomial (Fin m) k} {d : ℤ} (hf : f ∈ polyDeg k m d) :
    mkL J f ∈ (stepBimod k m ∅ J).deg d := by
  change valL J (mkL (k := k) J f) ∈ polyDeg k m d
  rwa [valL_mkL]

lemma mkR_mem_deg {f : MvPolynomial (Fin m) k} {d : ℤ} (hf : f ∈ polyDeg k m d) :
    mkR J f ∈ (stepBimod k m J ∅).deg d := by
  change valR J (mkR (k := k) J f) ∈ polyDeg k m d
  rwa [valR_mkR]

variable {T : MvPolynomial (Fin m) k →ₗ[k] MvPolynomial (Fin m) k} {τ : ℤ}

/-- `∑_j T(y b'_j) ⊗ b_j = 1 ⊗ y` in `R ⊗_{R^J} R`. -/
lemma frob_sum_T (hT : IsFrobTrace (invariants k m J) ⊤ T τ) (B : FrobBasis ⊤ T τ)
    (y : MvPolynomial (Fin m) k) :
    ∑ j, GrBimod.tmul (mkL J (T (y * B.b' j))) (mkR J (B.b j)) =
      GrBimod.tmul (mkL J 1) (mkR J y) := by
  have e : ∀ j, GrBimod.tmul (mkL J (T (y * B.b' j))) (mkR J (B.b j)) =
      GrBimod.tmul (M := stepBimod k m ∅ J) (N := stepBimod k m J ∅) (mkL J 1)
        (mkR J (T (y * B.b' j) * B.b j)) := fun j => by
    rw [tmul_mkL_mkR_mul (hT.map_mem _ trivial), one_mul]
  simp_rw [e]
  rw [← GrBimod.tmul_sum_right, ← map_sum, B.expand₁ y trivial]

/-- The key identity for the right linearity of the retraction: for an `R^J`-linear `F`,
`∑_j F(b'_j) ⊗ b_j g = ∑_j F(g b'_j) ⊗ b_j`. -/
lemma frob_sum_right (hT : IsFrobTrace (invariants k m J) ⊤ T τ) (B : FrobBasis ⊤ T τ)
    (F : MvPolynomial (Fin m) k →ₗ[k] MvPolynomial (Fin m) k)
    (hF : ∀ u ∈ invariants k m J, ∀ f, F (u * f) = u * F f) (g : MvPolynomial (Fin m) k) :
    ∑ j, GrBimod.tmul (mkL J (F (B.b' j))) (mkR J (B.b j * g)) =
      ∑ j, GrBimod.tmul (mkL J (F (g * B.b' j))) (mkR J (B.b j)) := by
  have e1 : ∀ j, GrBimod.tmul (mkL J (F (B.b' j))) (mkR J (B.b j * g)) =
      ∑ l, GrBimod.tmul (M := stepBimod k m ∅ J) (N := stepBimod k m J ∅)
        (mkL J (F (B.b' j) * T (B.b j * g * B.b' l))) (mkR J (B.b l)) := fun j => by
    conv_lhs => rw [← B.expand₁ (B.b j * g) trivial]
    rw [map_sum, GrBimod.tmul_sum_right]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact tmul_mkL_mkR_mul (hT.map_mem _ trivial) _ _
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← GrBimod.tmul_sum_left, ← map_sum]
  congr 2
  have e2 : ∀ j, F (B.b' j) * T (B.b j * g * B.b' l) = F (T ((g * B.b' l) * B.b j) * B.b' j) :=
    fun j => by rw [hF _ (hT.map_mem _ trivial), mul_comm, show B.b j * g * B.b' l =
      g * B.b' l * B.b j by ring]
  simp_rw [e2]
  rw [← map_sum, B.expand₂ _ trivial]

/-- **The Frobenius retraction.**  Let `D` be a graded `(R, R)`-bimodule on which
the `R^J`-invariant polynomials act in the same way on both sides, `d_0 ∈ D` of degree `0`, and
`t : D → R` a left `R`-linear map, homogeneous of degree `τ`, such that `t(d_0 · g) = T(g)` for a
Frobenius trace `T : R → R^J` (of degree `τ`).  Then `R ⊗_{R^J} R` is a graded direct summand of
`D`: the maps `i(a ⊗ b) = a · d_0 · b` and `p(z) = ∑_j t(z · b'_j) ⊗ b_j` are bimodule maps of
degree `0` with `p ∘ i = id`. -/
theorem isGradedSummand_of_trace (D : GrBimod (RR k m) (RR k m)) (d0 : D) (hd0 : d0 ∈ D.deg 0)
    (t : D →ₗ[k] MvPolynomial (Fin m) k)
    (ht : ∀ (a : RR k m) (z : D), t (D.lact a z) = (a : MvPolynomial (Fin m) k) * t z)
    (htdeg : ∀ (n : ℤ) (z : D), z ∈ D.deg n → t z ∈ polyDeg k m (n + τ))
    (hcomm : ∀ h ∈ invariants k m J, ∀ z : D,
      D.lact (RR.equiv.symm h) z = D.ract (RR.equiv.symm h) z)
    (hT : IsFrobTrace (invariants k m J) ⊤ T τ)
    (htT : ∀ g : RR k m, t (D.ract g d0) = T (g : MvPolynomial (Fin m) k)) :
    GrBimod.IsGradedSummand (stepBimod k m ∅ J ≫ stepBimod k m J ∅) D := by
  obtain ⟨B⟩ := hT.basis
  -- the inclusion `i(a ⊗ b) = a d_0 b`
  let f : stepBimod k m ∅ J →ₗ[k] stepBimod k m J ∅ →ₗ[k] D :=
    LinearMap.mk₂ k (fun x y => D.lact (RR.equiv.symm (valL J x))
        (D.ract (RR.equiv.symm (valR J y)) d0))
      (fun x x' y => by simp only [map_add, LinearMap.add_apply])
      (fun c x y => by simp only [map_smul, LinearMap.smul_apply])
      (fun x y y' => by simp only [map_add, LinearMap.add_apply])
      (fun c x y => by simp only [map_smul, LinearMap.smul_apply])
  have hf : ∀ (h : Rinv k m J) (x : stepBimod k m ∅ J) (y : stepBimod k m J ∅),
      f ((stepBimod k m ∅ J).ract h x) y = f x ((stepBimod k m J ∅).lact h y) := by
    intro h x y
    simp only [f, LinearMap.mk₂_apply, valL_ract, valR_lact]
    rw [rr_mul, rr_mul, mul_comm (RR.equiv.symm (h : MvPolynomial (Fin m) k)), GrBimod.lact_mul_apply,
      D.lact_ract, hcomm _ (Rinv.coe_mem h), ← GrBimod.ract_mul_apply, mul_comm]
  let iLin : GrBimod.tensor (stepBimod k m ∅ J) (stepBimod k m J ∅) →ₗ[k] D := GrBimod.lift f hf
  have hi : ∀ x y, iLin (GrBimod.tmul x y) =
      D.lact (RR.equiv.symm (valL J x)) (D.ract (RR.equiv.symm (valR J y)) d0) := fun _ _ => rfl
  have hi_bimod : GrBimod.IsBimodMap _ D iLin := by
    refine GrBimod.isBimodMap_of_tmul iLin (fun a x y => ?_) (fun c x y => ?_)
    · rw [hi, hi, valL_lact, rr_mul, RR.equiv_symm_coe, GrBimod.lact_mul_apply]
    · rw [hi, hi, valR_ract, rr_mul, RR.equiv_symm_coe, GrBimod.ract_mul_apply, D.lact_ract]
  have hi_deg : GrBimod.IsHomogeneousOfDegree _ D iLin 0 := by
    refine GrBimod.isHomogeneousOfDegree_of_tmul iLin 0 fun i j x y hx hy => ?_
    rw [hi]
    have := D.lact_mem (RR.equiv_symm_mem_deg (show valL J x ∈ polyDeg k m i from hx))
      (D.ract_mem (RR.equiv_symm_mem_deg (show valR J y ∈ polyDeg k m j from hy)) hd0)
    convert this using 2; ring
  -- the projection `p(z) = ∑_j t(z b'_j) ⊗ b_j`
  let pLin : D →ₗ[k] GrBimod.tensor (stepBimod k m ∅ J) (stepBimod k m J ∅) :=
    ∑ j, ((GrBimod.tmulₗ (stepBimod k m ∅ J) (stepBimod k m J ∅)).flip (mkR J (B.b j))) ∘ₗ
      mkL J ∘ₗ t ∘ₗ D.ract (RR.equiv.symm (B.b' j))
  have hp : ∀ z, pLin z =
      ∑ j, GrBimod.tmul (mkL J (t (D.ract (RR.equiv.symm (B.b' j)) z))) (mkR J (B.b j)) := by
    intro z
    simp only [pLin, LinearMap.sum_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.flip_apply, GrBimod.tmulₗ_apply]
  have hp_left : ∀ (a : RR k m) (z : D),
      pLin (D.lact a z) = (GrBimod.tensor (stepBimod k m ∅ J) (stepBimod k m J ∅)).lact a
        (pLin z) := by
    intro a z
    rw [hp, hp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [GrBimod.tensor_lact_tmul, lact_mkL, ← D.lact_ract, ht]
  have hp_right : ∀ (g : RR k m) (z : D),
      pLin (D.ract g z) = (GrBimod.tensor (stepBimod k m ∅ J) (stepBimod k m J ∅)).ract g
        (pLin z) := by
    intro g z
    let F : MvPolynomial (Fin m) k →ₗ[k] MvPolynomial (Fin m) k :=
      { toFun := fun f => t (D.ract (RR.equiv.symm f) z)
        map_add' := fun f f' => by simp only [map_add, LinearMap.add_apply]
        map_smul' := fun c f => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    have hF : ∀ u ∈ invariants k m J, ∀ f, F (u * f) = u * F f := by
      intro u hu f
      change t (D.ract (RR.equiv.symm (u * f)) z) = u * t (D.ract (RR.equiv.symm f) z)
      rw [rr_mul, GrBimod.ract_mul_apply, ← hcomm u hu, ht, RR.coe_equiv_symm]
    rw [hp, hp, map_sum]
    have e1 : ∀ j, (GrBimod.tensor (stepBimod k m ∅ J) (stepBimod k m J ∅)).ract g
        (GrBimod.tmul (mkL J (t (D.ract (RR.equiv.symm (B.b' j)) z))) (mkR J (B.b j))) =
        GrBimod.tmul (mkL J (F (B.b' j))) (mkR J (B.b j * (g : MvPolynomial (Fin m) k))) :=
      fun j => by rw [GrBimod.tensor_ract_tmul, ract_mkR]; rfl
    have e2 : ∀ j, GrBimod.tmul (M := stepBimod k m ∅ J) (N := stepBimod k m J ∅)
        (mkL J (t (D.ract (RR.equiv.symm (B.b' j)) (D.ract g z)))) (mkR J (B.b j)) =
        GrBimod.tmul (mkL J (F ((g : MvPolynomial (Fin m) k) * B.b' j))) (mkR J (B.b j)) :=
      fun j => by
        change _ = GrBimod.tmul (mkL J (t (D.ract (RR.equiv.symm (_ * B.b' j)) z))) _
        rw [rr_mul, RR.equiv_symm_coe, mul_comm, GrBimod.ract_mul_apply]
    simp_rw [e1, e2]
    exact (frob_sum_right hT B F hF _).symm
  have hp_deg : GrBimod.IsHomogeneousOfDegree D _ pLin 0 := by
    intro n z hz
    rw [hp]
    refine Submodule.sum_mem _ fun j _ => GrBimod.tmul_mem_deg'
      (mkL_mem_deg (htdeg _ _ (D.ract_mem (RR.equiv_symm_mem_deg (B.b'_deg j)) hz)))
      (mkR_mem_deg (B.b_deg j)) ?_
    have := B.deg_add j
    omega
  refine ⟨GrBimod.Hom.ofHomogeneous iLin 0 hi_bimod hi_deg,
    GrBimod.Hom.ofHomogeneous pLin 0 ⟨hp_left, hp_right⟩ hp_deg,
    GrBimod.Hom.ofHomogeneous_isHomogeneous _ _ _ _,
    GrBimod.Hom.ofHomogeneous_isHomogeneous _ _ _ _, ?_⟩
  apply GrBimod.hom_ext
  refine GrBimod.tensor_ext fun x y => ?_
  change pLin (iLin (GrBimod.tmul x y)) = GrBimod.tmul x y
  rw [hi, hp_left, hp]
  have e : ∀ j, GrBimod.tmul (M := stepBimod k m ∅ J) (N := stepBimod k m J ∅)
      (mkL J (t (D.ract (RR.equiv.symm (B.b' j)) (D.ract (RR.equiv.symm (valR J y)) d0))))
        (mkR J (B.b j)) =
      GrBimod.tmul (mkL J (T (valR J y * B.b' j))) (mkR J (B.b j)) := fun j => by
    rw [← GrBimod.ract_mul_apply, ← rr_mul, htT, RR.coe_equiv_symm, mul_comm]
  simp_rw [e]
  rw [frob_sum_T hT B, GrBimod.tensor_lact_tmul, lact_mkL, RR.coe_equiv_symm, mul_one,
    mkL_valL, mkR_valR]

end Retraction

/-! ### The main result -/

/-- **`R ⊗_{R^J} R` is a graded direct summand of a classical Bott–Samelson bimodule** (the core
of the identification of `^∅𝓑^∅` with the usual category of Soergel bimodules, paper §3.2,
main.tex l. 749, and of the proof of Lemma 7.4 `thm:Abe`).  For `k` a commutative domain (e.g.
a field) and every set `J` of simple reflections there is a word `w = s_1 ⋯ s_d` (in the letters
of `J`) and a shift `t` (in fact `t = 0`) such that `R ⊗_{R^J} R = R^{∅∩J} ⊗_{R^J} R^{J∩∅}` is a
graded direct summand (degree-`0` inclusion and projection) of
`(R ⊗_{R^{s_1}} R ⊗ ⋯ ⊗_{R^{s_d}} R){t}`. -/
theorem RJR_isGradedSummand_classical [IsDomain k] (J : Set (Fin (m - 1))) :
    ∃ (w : List (Fin (m - 1))) (t : ℤ),
      GrBimod.IsGradedSummand (stepBimod k m ∅ J ≫ stepBimod k m J ∅)
        ((classicalBSList k m w).shift t) := by
  obtain ⟨w, hw, hT⟩ := exists_demWord_isFrobTrace (k := k) J
  refine ⟨w, 0, ?_⟩
  have h := isGradedSummand_of_trace (classicalBSList k m w) (bsUnit k m w) (bsUnit_mem w)
    (bsTrace w).1 (bsTrace w).2
    (fun n z hz => by
      have := bsTrace_mem_polyDeg w hz
      convert this using 2; ring)
    (fun h hh z => classicalBSList_lactEqRact J hh w hw z) hT (bsTrace_ract_bsUnit w)
  exact h.iso_right (GrBimod.shiftZeroIso _).symm
    (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.shiftZeroIso_hom_isHomogeneous _))

end CatSW

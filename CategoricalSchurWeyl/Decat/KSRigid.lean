/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.BottSamelson
public import Mathlib.Order.Int.LeastGreatest

/-!
# Gradings bounded below; no object is isomorphic to a nontrivial shift of itself

* `GrBimod.DegBddBelow M`: the homogeneous components `M_d` vanish for `d ≪ 0`; closure under
  degree-`0` isomorphisms, graded summands, shifts, finite direct sums, tensor products, and the
  bimodules `ofAlgHoms` / `regular'` over nonnegatively graded algebras (`GrAlg.DegNonneg`);
* `Rinv.degNonneg`: `R^J` is nonnegatively graded;
* `IsSingSoergel.degBddBelow`: singular Soergel bimodules have gradings bounded below;
* **`GrBimod.eq_zero_of_shift_iso`**: a nonzero graded bimodule whose grading is bounded below is
  not isomorphic in degree `0` to a nontrivial shift of itself (compare lowest degrees).
-/

@[expose] public section

namespace CatSW

open CategoryTheory MvPolynomial

universe u

variable {k : Type u} [CommRing k]

/-- A graded algebra concentrated in nonnegative degrees. -/
def GrAlg.DegNonneg (A : GrAlg k) : Prop := ∀ d < 0, A.deg d = ⊥

namespace GrBimod

variable {A B C : GrAlg k}

/-- The grading of `M` is bounded below: `M_d = 0` for `d ≪ 0`. -/
def DegBddBelow (M : GrBimod A B) : Prop := ∃ a : ℤ, ∀ d < a, M.deg d = ⊥

namespace DegBddBelow

lemma of_isGradedSummand {N M : GrBimod A B} (hM : DegBddBelow M) (h : IsGradedSummand N M) :
    DegBddBelow N := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨i, p, hi, -, hip⟩ := h
  refine ⟨a, fun d hd => (Submodule.eq_bot_iff _).2 fun x hx => ?_⟩
  have h1 : i.toLin x ∈ M.deg (d + 0) := hi d x hx
  rw [add_zero, ha d hd, Submodule.mem_bot] at h1
  have := congrArg (fun f => f.toLin x) hip
  simp only [comp_toLin, LinearMap.comp_apply, h1, map_zero, id_toLin, LinearMap.id_apply] at this
  exact this.symm

lemma of_iso {N M : GrBimod A B} (hM : DegBddBelow M) (e : N ≅ M) (he : e.hom.IsHomogeneous 0) :
    DegBddBelow N :=
  hM.of_isGradedSummand (IsGradedSummand.of_iso e he)

lemma shift {M : GrBimod A B} (hM : DegBddBelow M) (t : ℤ) : DegBddBelow (M.shift t) := by
  obtain ⟨a, ha⟩ := hM
  exact ⟨a - t, fun d hd => by rw [shift_deg]; exact ha _ (by omega)⟩

lemma directSum {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → GrBimod A B}
    (hM : ∀ i, DegBddBelow (M i)) : DegBddBelow (GrBimod.directSum M) := by
  choose a ha using hM
  refine ⟨-∑ i, |a i|, fun d hd => (Submodule.eq_bot_iff _).2 fun x hx => ?_⟩
  funext i
  have hi : d < a i := by
    have h1 : |a i| ≤ ∑ j, |a j| :=
      Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (a i)
    omega
  have := (mem_directSum_deg M).1 hx i
  rw [ha i d hi, Submodule.mem_bot] at this
  exact this

lemma tensor {M : GrBimod A B} {N : GrBimod B C} (hM : DegBddBelow M) (hN : DegBddBelow N) :
    DegBddBelow (GrBimod.tensor M N) := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨b, hb⟩ := hN
  refine ⟨a + b, fun d hd => ?_⟩
  rw [tensor_deg, Submodule.span_eq_bot]
  rintro _ ⟨i, j, x, y, hx, hy, hij, rfl⟩
  by_cases hi : i < a
  · rw [ha i hi, Submodule.mem_bot] at hx
    rw [hx, tmul_zero_left]
  · rw [hb j (by omega), Submodule.mem_bot] at hy
    rw [hy, tmul_zero_right]

lemma ofAlgHoms {φ : GrAlg.Hom A C} {ψ : GrAlg.Hom B C} (hC : C.DegNonneg) :
    DegBddBelow (GrBimod.ofAlgHoms φ ψ) :=
  ⟨0, fun d hd => hC d hd⟩

lemma regular' (hA : A.DegNonneg) : DegBddBelow (GrBimod.regular' A) :=
  ⟨0, fun d hd => hA d hd⟩

end DegBddBelow

/-- A nonzero element has a nonzero homogeneous component. -/
lemma exists_deg_ne_bot {M : GrBimod A B} {x : M} (hx : x ≠ 0) : ∃ d, M.deg d ≠ ⊥ := by
  classical
  by_contra h
  push Not at h
  apply hx
  rw [← DirectSum.sum_support_decompose M.deg x]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := (DirectSum.decompose M.deg x i).2
  have h' : ∀ y ∈ M.deg i, y = 0 := fun y hy => by rw [h i, Submodule.mem_bot] at hy; exact hy
  exact h' _ this

/-- **No nonzero graded bimodule with grading bounded below is isomorphic (in degree `0`) to a
nontrivial shift of itself.** -/
theorem eq_zero_of_shift_iso {M : GrBimod A B} (hM : DegBddBelow M) (hne : ∃ x : M, x ≠ 0)
    {t : ℤ} (e : M.shift t ≅ M) (he : e.hom.IsHomogeneous 0) : t = 0 := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨x, hx⟩ := hne
  obtain ⟨d₁, hd₁⟩ := exists_deg_ne_bot hx
  classical
  obtain ⟨d₀, hd₀, hmin⟩ := Int.exists_least_of_bdd (P := fun d => M.deg d ≠ ⊥)
    ⟨a, fun d hd => by by_contra h; exact hd (ha d (by omega))⟩ ⟨d₁, hd₁⟩
  have hbot : ∀ d < d₀, M.deg d = ⊥ := fun d hd => by
    by_contra h; exact absurd (hmin d h) (by omega)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd₀
  have hinv := Iso.inv_isHomogeneous₀ e he
  rcases lt_trichotomy t 0 with ht | ht | ht
  · -- `e.inv` maps `M_{d₀}` into `(M{t})_{d₀} = M_{d₀ + t} = 0`
    exfalso
    have h1 : (e.inv.toLin y : M.carrier) ∈ M.deg (d₀ + t) := by
      have := hinv d₀ y hy
      rwa [add_zero] at this
    rw [hbot _ (by omega)] at h1
    have h1' : (e.inv.toLin y : M.carrier) = 0 := (Submodule.mem_bot k).1 h1
    have h2 : e.hom.toLin (e.inv.toLin y) = y := congrArg (fun f => f.toLin y) e.inv_hom_id
    rw [h1', map_zero] at h2
    exact hy0 h2.symm
  · exact ht
  · -- `e.hom` maps `(M{t})_{d₀ - t} = M_{d₀}` into `M_{d₀ - t} = 0`
    exfalso
    have hy' : y ∈ (M.shift t).deg (d₀ - t) := by rw [shift_deg, sub_add_cancel]; exact hy
    have h1 : e.hom.toLin y ∈ M.deg (d₀ - t) := by
      have := he _ y hy'
      rwa [add_zero] at this
    rw [hbot _ (by omega)] at h1
    have h1' : e.hom.toLin y = 0 := (Submodule.mem_bot k).1 h1
    have h2 : e.inv.toLin (e.hom.toLin y) = y := congrArg (fun f => f.toLin y) e.hom_inv_id
    rw [h1', map_zero] at h2
    exact hy0 h2.symm

end GrBimod

/-! ### Singular Soergel bimodules -/

variable (k) (m : ℕ)

/-- `R^J` is concentrated in nonnegative degrees. -/
lemma Rinv.degNonneg (J : Set (Fin (m - 1))) : (Rinv k m J).DegNonneg := by
  intro d hd
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hx' : IsWeightedHomogeneous (twoWeight m) (x : MvPolynomial (Fin m) k) d := hx
  have : (x : MvPolynomial (Fin m) k) = 0 := by
    ext s
    by_contra hs
    have := hx' hs
    rw [weight_twoWeight] at this
    omega
  exact Subtype.ext this

variable {k m}

lemma BS_degBddBelow {J K : Set (Fin (m - 1))} (e : SingExpr m J K) :
    GrBimod.DegBddBelow (BS k e) := by
  induction e with
  | nil J => exact GrBimod.DegBddBelow.regular' (Rinv.degNonneg k m J)
  | cons h e ih =>
    exact GrBimod.DegBddBelow.tensor (GrBimod.DegBddBelow.ofAlgHoms (Rinv.degNonneg k m _)) ih

/-- Singular Soergel bimodules have gradings bounded below. -/
lemma IsSingSoergel.degBddBelow {J K : Set (Fin (m - 1))} {M : Rinv k m J ⟶ Rinv k m K}
    (hM : IsSingSoergel k m J K M) : GrBimod.DegBddBelow M := by
  obtain ⟨ι, _, _, X, N, t, e, hX, hN, he⟩ := hM
  refine GrBimod.DegBddBelow.of_iso (GrBimod.DegBddBelow.directSum fun j => ?_) e he
  obtain ⟨ej, hej⟩ := hX j
  refine GrBimod.DegBddBelow.shift (GrBimod.DegBddBelow.of_isGradedSummand ?_ (hN j)) _
  rw [← hej]
  exact BS_degBddBelow ej

end CatSW

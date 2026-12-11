/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.InversionWrap

/-!
# Coordinates for the diagonal inversion relation

Right bases of `E_i F_i 1_μ` and `F_i E_i 1_μ` (in range form), degrees of the local maps, and
the reindexing lemma used to rewrite double sums of cups.
-/

@[expose] public section

open CategoryTheory Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp KLLocal GrBimod

section Basics

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n} {μ ν : WeakComp n m}
  (hs : CatSW.StepRel i μ ν)

theorem E_exists' {B : GrAlg k} (N : Rinv k m (L μ) ⟶ B) (t : (Ep k i μ ν ≫ N).carrier) :
    ∃ y : ℕ → N.carrier, t = ∑ p ∈ Finset.range (μ.1 i.succ),
      tmul (M := Ep k i μ ν) (N := N) (zEs hs p) (y p) := by
  obtain ⟨y1, h1⟩ := E_tensor_exists hs N t
  replace h1 : t = ∑ r : Fin (μ.1 i.succ), tmul (M := Ep k i μ ν) (N := N) (zEs hs r) (y1 r) := h1
  refine ⟨extN y1, h1.trans ?_⟩
  exact sum_fin_extN y1 (fun p z => tmul (M := Ep k i μ ν) (N := N) (zEs hs p) z)

theorem E_unique' {B : GrAlg k} (N : Rinv k m (L μ) ⟶ B) (y : ℕ → N.carrier)
    (h : ∑ p ∈ Finset.range (μ.1 i.succ), tmul (M := Ep k i μ ν) (N := N) (zEs hs p) (y p) = 0) :
    ∀ p < μ.1 i.succ, y p = 0 := by
  intro p hp
  have e := E_tensor_unique hs N (fun r => y r) (fun _ => 0) (by
    change ∑ r : Fin (μ.1 i.succ), tmul (M := Ep k i μ ν) (N := N) (zEs hs r) (y r) =
      ∑ r : Fin (μ.1 i.succ), tmul (M := Ep k i μ ν) (N := N) (zEs hs r) 0
    rw [Fin.sum_univ_eq_sum_range (fun r => tmul (M := Ep k i μ ν) (N := N) (zEs hs r) (y r)), h]
    simp)
  exact congrFun e ⟨p, hp⟩

theorem F_exists' {B : GrAlg k} (N : Rinv k m (L ν) ⟶ B) (t : (Fp k i μ ν ≫ N).carrier) :
    ∃ y : ℕ → N.carrier, t = ∑ q ∈ Finset.range (μ.1 i.castSucc + 1),
      tmul (M := Fp k i μ ν) (N := N) (zFs hs q) (y q) := by
  obtain ⟨y1, h1⟩ := F_tensor_exists hs N t
  replace h1 : t = ∑ r : Fin (μ.1 i.castSucc + 1),
      tmul (M := Fp k i μ ν) (N := N) (zFs hs r) (y1 r) := h1
  refine ⟨extN y1, h1.trans ?_⟩
  exact sum_fin_extN y1 (fun p z => tmul (M := Fp k i μ ν) (N := N) (zFs hs p) z)

theorem F_unique' {B : GrAlg k} (N : Rinv k m (L ν) ⟶ B) (y : ℕ → N.carrier)
    (h : ∑ q ∈ Finset.range (μ.1 i.castSucc + 1),
      tmul (M := Fp k i μ ν) (N := N) (zFs hs q) (y q) = 0) :
    ∀ q < μ.1 i.castSucc + 1, y q = 0 := by
  intro q hq
  have e := F_tensor_unique hs N (fun r => y r) (fun _ => 0) (by
    change ∑ r : Fin (μ.1 i.castSucc + 1), tmul (M := Fp k i μ ν) (N := N) (zFs hs r) (y r) =
      ∑ r : Fin (μ.1 i.castSucc + 1), tmul (M := Fp k i μ ν) (N := N) (zFs hs r) 0
    rw [Fin.sum_univ_eq_sum_range (fun r => tmul (M := Fp k i μ ν) (N := N) (zFs hs r) (y r)), h]
    simp)
  exact congrFun e ⟨q, hq⟩

/-- Relation (6.1) in range form: `∑_{g ≤ b} (-1)^{b-g} ξ^g ⊗ e_{b-g}(Y) y = 0`. -/
theorem E_relation' {B : GrAlg k} (N : Rinv k m (L μ) ⟶ B) (y : N.carrier) :
    ∑ g ∈ Finset.range (μ.1 i.succ + 1), ((-1 : k) ^ (μ.1 i.succ - g)) •
      tmul (M := Ep k i μ ν) (N := N) (zEs hs g)
        (N.lact (Rinv.esymm (L μ) hs.q (μ.1 i.succ - g)) y) = 0 := by
  have h := E_tmul_pow_card hs N y
  replace h : tmul (M := Ep k i μ ν) (N := N) (zEs hs (μ.1 i.succ)) y =
      ∑ r : Fin (μ.1 i.succ), ((-1 : k) ^ (μ.1 i.succ - r + 1)) •
        tmul (M := Ep k i μ ν) (N := N) (zEs hs r)
          (N.lact (Rinv.esymm (L μ) hs.q (μ.1 i.succ - r)) y) := h
  rw [Fin.sum_univ_eq_sum_range (fun r => ((-1 : k) ^ (μ.1 i.succ - r + 1)) •
        tmul (M := Ep k i μ ν) (N := N) (zEs hs r)
          (N.lact (Rinv.esymm (L μ) hs.q (μ.1 i.succ - r)) y))] at h
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul]
  have h0 : Rinv.esymm (L μ) hs.q 0 = (1 : Rinv k m (L μ)) := Rinv.ext (by simp)
  rw [h0, map_one, one_apply_eq_self, h, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

lemma eXEs_zero : eXEs (k := k) hs 0 = zEs hs 0 := by
  rw [eXEs_eq, Finset.sum_range_one, pow_zero, one_smul, Nat.sub_zero]
  have h1 : Rinv.mk (esymmOn hs.Zb 0) (hs.esymmOn_Zb_mem 0) = (1 : Rinv k m (L ν)) :=
    Rinv.ext (by simp)
  rw [h1, map_one]; rfl

end Basics

/-- Reindexing `∑_{s<g} F(g-1-s)` as a sum over `d < b` (for `g ≤ b`). -/
lemma sum_reflect_extend {X : Type*} [AddCommMonoid X] (F : ℕ → X) {g b : ℕ} (hgb : g ≤ b) :
    ∑ s ∈ Finset.range g, F (g - 1 - s) =
      ∑ d ∈ Finset.range b, if d < g then F d else 0 := by
  rw [Finset.sum_range_reflect F g, ← Finset.sum_filter]
  congr 1
  ext d; simp only [Finset.mem_range, Finset.mem_filter]; omega

/-! ### The `E_i F_i 1_μ` side -/

section SSide

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n} {ν μ : WeakComp n m}
  {C : GrAlg k} (t1 : CatSW.StepRel i ν μ) (P : Rinv k m (L μ) ⟶ C)

/-- The element `ξ^p ⊗ ξ^q ⊗ y` of `E_i F_i 1_μ`. -/
noncomputable abbrev eS (p q : ℕ) (y : P.carrier) : (Ep k i ν μ ≫ (Fp k i ν μ ≫ P)).carrier :=
  tmul (M := Ep k i ν μ) (N := Fp k i ν μ ≫ P) (zEs t1 p) (tmul (M := Fp k i ν μ) (N := P) (zFs t1 q) y)

lemma eS_add (p q : ℕ) (y y' : P.carrier) : eS t1 P p q (y + y') = eS t1 P p q y + eS t1 P p q y' := by
  simp only [eS, tmul_add_right]

lemma eS_zero (p q : ℕ) : eS t1 P p q 0 = 0 := by
  simp only [eS, tmul_zero_right]

lemma eS_smul (p q : ℕ) (c : k) (y : P.carrier) : eS t1 P p q (c • y) = c • eS t1 P p q y := by
  simp only [eS, tmul_smul_right]

lemma eS_sum (p q : ℕ) {ι : Type*} (s : Finset ι) (f : ι → P.carrier) :
    eS t1 P p q (∑ x ∈ s, f x) = ∑ x ∈ s, eS t1 P p q (f x) := by
  simp only [eS, GrBimod.tmul_sum_right]

theorem EF_unique (y : ℕ → ℕ → P.carrier)
    (h : ∑ p ∈ Finset.range (ν.1 i.succ), ∑ q ∈ Finset.range (ν.1 i.castSucc + 1),
      eS t1 P p q (y p q) = 0) :
    ∀ p < ν.1 i.succ, ∀ q < ν.1 i.castSucc + 1, y p q = 0 := by
  have h' : ∑ p ∈ Finset.range (ν.1 i.succ), tmul (M := Ep k i ν μ) (N := Fp k i ν μ ≫ P)
      (zEs t1 p) (∑ q ∈ Finset.range (ν.1 i.castSucc + 1),
        tmul (M := Fp k i ν μ) (N := P) (zFs t1 q) (y p q)) = 0 := by
    rw [← h]; exact Finset.sum_congr rfl fun p _ => GrBimod.tmul_sum_right _ _ _
  intro p hp q hq
  exact F_unique' t1 P (y p) (E_unique' t1 (Fp k i ν μ ≫ P) _ h' p hp) q hq

/-- The modified basis element `∑_{g ≤ b} (-1)^{b-g} ξ^g ⊗ ξ^q ⊗ e_{b-g} y`. -/
noncomputable def sB (coef : ℕ → Rinv k m (L μ)) (q : ℕ) (y : P.carrier) :
    (Ep k i ν μ ≫ (Fp k i ν μ ≫ P)).carrier :=
  ∑ g ∈ Finset.range (μ.1 i.succ + 1), ((-1 : k) ^ (μ.1 i.succ - g)) •
    eS t1 P g q (P.lact (coef (μ.1 i.succ - g)) y)

/-- The parametrisation of `E_i F_i 1_μ` by the modified basis. -/
noncomputable def PsiS (coef : ℕ → Rinv k m (L μ)) (Y : ℕ → ℕ → P.carrier) (Z : ℕ → P.carrier) :
    (Ep k i ν μ ≫ (Fp k i ν μ ≫ P)).carrier :=
  ∑ p ∈ Finset.range (μ.1 i.succ), ∑ q ∈ Finset.range (μ.1 i.castSucc), eS t1 P p q (Y p q) +
    ∑ q ∈ Finset.range (μ.1 i.castSucc), sB t1 P coef q (Z q)

lemma PsiS_eq (coef : ℕ → Rinv k m (L μ)) (Y : ℕ → ℕ → P.carrier) (Z : ℕ → P.carrier) :
    PsiS t1 P coef Y Z = ∑ p ∈ Finset.range (μ.1 i.succ + 1), ∑ q ∈ Finset.range (μ.1 i.castSucc),
      eS t1 P p q ((if p < μ.1 i.succ then Y p q else 0) +
        ((-1 : k) ^ (μ.1 i.succ - p)) • P.lact (coef (μ.1 i.succ - p)) (Z q)) := by
  have e1 : ∀ p q, eS t1 P p q ((if p < μ.1 i.succ then Y p q else 0) +
      ((-1 : k) ^ (μ.1 i.succ - p)) • P.lact (coef (μ.1 i.succ - p)) (Z q)) =
      (if p < μ.1 i.succ then eS t1 P p q (Y p q) else 0) +
      ((-1 : k) ^ (μ.1 i.succ - p)) • eS t1 P p q (P.lact (coef (μ.1 i.succ - p)) (Z q)) := by
    intro p q
    rw [eS_add, eS_smul]
    split_ifs
    · rfl
    · rw [eS_zero]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => e1 p q]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold PsiS
  congr 1
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (fun q _ => if_neg (lt_irrefl _)),
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q _ => ?_
    rw [if_pos (Finset.mem_range.1 hp)]
  · rw [Finset.sum_comm (s := Finset.range (μ.1 i.succ + 1))]
    rfl

theorem S_span (coef : ℕ → Rinv k m (L μ)) (hcoef : coef 0 = 1)
    (s : (Ep k i ν μ ≫ (Fp k i ν μ ≫ P)).carrier) :
    ∃ Y Z, s = PsiS t1 P coef Y Z := by
  obtain ⟨y, hy⟩ := EF_coords t1 t1 P s
  have h1 : ν.1 i.succ = μ.1 i.succ + 1 := t1.2.1
  have h2 : ν.1 i.castSucc + 1 = μ.1 i.castSucc := t1.1.symm
  rw [h1, h2] at hy
  refine ⟨fun p q => y p q - ((-1 : k) ^ (μ.1 i.succ - p)) •
    P.lact (coef (μ.1 i.succ - p)) (y (μ.1 i.succ) q), fun q => y (μ.1 i.succ) q, ?_⟩
  rw [hy, PsiS_eq]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mem_range] at hp
  congr 1
  by_cases hpb : p < μ.1 i.succ
  · rw [if_pos hpb, sub_add_cancel]
  · have : p = μ.1 i.succ := by omega
    subst this
    rw [if_neg hpb, zero_add, Nat.sub_self, pow_zero, one_smul, hcoef, map_one,
      Module.End.one_apply]

theorem S_indep (coef : ℕ → Rinv k m (L μ)) (hcoef : coef 0 = 1)
    (Y : ℕ → ℕ → P.carrier) (Z : ℕ → P.carrier) (h : PsiS t1 P coef Y Z = 0) :
    (∀ p < μ.1 i.succ, ∀ q < μ.1 i.castSucc, Y p q = 0) ∧ ∀ q < μ.1 i.castSucc, Z q = 0 := by
  rw [PsiS_eq] at h
  have h1 : ν.1 i.succ = μ.1 i.succ + 1 := t1.2.1
  have h2 : ν.1 i.castSucc + 1 = μ.1 i.castSucc := t1.1.symm
  have hu := EF_unique t1 P _ (by rw [h1, h2]; exact h)
  rw [h1, h2] at hu
  have hZ : ∀ q < μ.1 i.castSucc, Z q = 0 := by
    intro q hq
    have := hu (μ.1 i.succ) (Nat.lt_succ_self _) q hq
    rwa [if_neg (lt_irrefl _), zero_add, Nat.sub_self, pow_zero, one_smul, hcoef, map_one,
      Module.End.one_apply] at this
  refine ⟨fun p hp q hq => ?_, hZ⟩
  have := hu p (Nat.lt_succ_of_lt hp) q hq
  rwa [if_pos hp, hZ q hq, map_zero, smul_zero, add_zero] at this

lemma capLoc_eS (mm p q : ℕ) (y : P.carrier) :
    (capLoc t1 P mm).toLin (eS t1 P p q y) = (capP t1 P).toLin (eS t1 P (p + mm) q y) := by
  induction mm generalizing p with
  | zero => rfl
  | succ mm ih =>
    change (capLoc t1 P mm).toLin ((dotShift t1 ▷ (Fp k i ν μ ≫ P)).toLin (eS t1 P p q y)) = _
    rw [dotShift_whiskerRight_tmul, ih, show p + 1 + mm = p + (mm + 1) by omega]

/-- The caps with dots on the modified basis. -/
noncomputable def Cf (coef : ℕ → Rinv k m (L μ)) (q mm : ℕ) (y : P.carrier) : P.carrier :=
  ∑ g ∈ Finset.range (μ.1 i.succ + 1), ((-1 : k) ^ (μ.1 i.succ - g)) •
    (capP t1 P).toLin (eS t1 P (g + mm) q (P.lact (coef (μ.1 i.succ - g)) y))

lemma capLoc_sB (coef : ℕ → Rinv k m (L μ)) (q mm : ℕ) (y : P.carrier) :
    (capLoc t1 P mm).toLin (sB t1 P coef q y) = Cf t1 P coef q mm y := by
  rw [sB, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, capLoc_eS]

lemma Cf_zero (coef : ℕ → Rinv k m (L μ)) (q mm : ℕ) : Cf t1 P coef q mm 0 = 0 := by
  simp only [Cf, map_zero, eS_zero, smul_zero, Finset.sum_const_zero]

lemma Cf_low (coef : ℕ → Rinv k m (L μ)) (q mm : ℕ) (y : P.carrier)
    (h : mm + q + μ.1 i.succ + 1 < μ.1 i.castSucc) : Cf t1 P coef q mm y = 0 := by
  have ha : μ.1 i.castSucc = ν.1 i.castSucc + 1 := t1.1
  refine Finset.sum_eq_zero fun g hg => ?_
  rw [Finset.mem_range] at hg
  rw [capP_of_lt t1 P (by omega), smul_zero]

lemma Cf_diag (coef : ℕ → Rinv k m (L μ)) (hcoef : coef 0 = 1) (q mm : ℕ) (y : P.carrier)
    (h : mm + q + μ.1 i.succ + 1 = μ.1 i.castSucc) : Cf t1 P coef q mm y = y := by
  have ha : μ.1 i.castSucc = ν.1 i.castSucc + 1 := t1.1
  rw [Cf, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [capP_of_eq t1 P (by omega), Nat.sub_self, pow_zero, one_smul, hcoef, map_one,
      Module.End.one_apply]
  · intro g hg
    rw [Finset.mem_range] at hg
    rw [capP_of_lt t1 P (by omega), smul_zero]

end SSide

/-! ### The `F_i E_i 1_μ` side -/

section TSide

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n} {μ π : WeakComp n m}
  {C : GrAlg k} (t2 : CatSW.StepRel i μ π) (P : Rinv k m (L μ) ⟶ C)

/-- The element `ξ^q ⊗ ξ^p ⊗ y` of `F_i E_i 1_μ`. -/
noncomputable abbrev eT (q p : ℕ) (y : P.carrier) : (Fp k i μ π ≫ (Ep k i μ π ≫ P)).carrier :=
  tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P) (zFs t2 q) (tmul (M := Ep k i μ π) (N := P) (zEs t2 p) y)

theorem FE_coords (t : (Fp k i μ π ≫ (Ep k i μ π ≫ P)).carrier) :
    ∃ u : ℕ → ℕ → P.carrier, t = ∑ q ∈ Finset.range (μ.1 i.castSucc + 1),
      ∑ p ∈ Finset.range (μ.1 i.succ), eT t2 P q p (u q p) := by
  obtain ⟨y1, h1⟩ := F_exists' t2 (Ep k i μ π ≫ P) t
  choose u hu using fun q => E_exists' t2 P (y1 q)
  refine ⟨u, h1.trans (Finset.sum_congr rfl fun q _ => ?_)⟩
  rw [hu q, GrBimod.tmul_sum_right]

theorem F_unique_le {B : GrAlg k} (N : Rinv k m (L π) ⟶ B) (a' : ℕ)
    (ha' : a' ≤ μ.1 i.castSucc + 1) (y : ℕ → N.carrier)
    (h : ∑ q ∈ Finset.range a', tmul (M := Fp k i μ π) (N := N) (zFs t2 q) (y q) = 0) :
    ∀ q < a', y q = 0 := by
  have := F_unique' t2 N (fun q => if q < a' then y q else 0) (by
    rw [← Finset.sum_range_add_sum_Ico _ ha']
    rw [Finset.sum_eq_zero (s := Finset.Ico a' _) (fun q hq => by
      rw [Finset.mem_Ico] at hq; simp [show ¬ q < a' by omega]), add_zero]
    rw [← h]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_range] at hq; simp [hq])
  intro q hq
  have := this q (by omega)
  simpa [hq] using this

theorem FE_unique (a' : ℕ) (ha' : a' ≤ μ.1 i.castSucc + 1) (u : ℕ → ℕ → P.carrier)
    (h : ∑ q ∈ Finset.range a', ∑ p ∈ Finset.range (μ.1 i.succ), eT t2 P q p (u q p) = 0) :
    ∀ q < a', ∀ p < μ.1 i.succ, u q p = 0 := by
  have h' : ∑ q ∈ Finset.range a', tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P)
      (zFs t2 q) (∑ p ∈ Finset.range (μ.1 i.succ),
        tmul (M := Ep k i μ π) (N := P) (zEs t2 p) (u q p)) = 0 := by
    rw [← h]; exact Finset.sum_congr rfl fun q _ => GrBimod.tmul_sum_right _ _ _
  intro q hq p hp
  exact E_unique' t2 P (u q) (F_unique_le t2 (Ep k i μ π ≫ P) a' ha' _ h' q hq) p hp

/-- The local cup on elements. -/
lemma cupP_apply (y : P.carrier) :
    (cupP t2 P).toLin y = ∑ f ∈ Finset.range (μ.1 i.castSucc + 1),
      ((-1 : k) ^ (μ.1 i.castSucc - f)) • tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P) (zFs t2 f)
        (tmul (M := Ep k i μ π) (N := P) (eXEs t2 (μ.1 i.castSucc - f)) y) := by
  change ((α_ (Fp k i μ π) (Ep k i μ π) P).hom).toLin ((cupShift t2 ▷ P).toLin
    (tmul (1 : Rinv k m (L μ)) y)) = _
  rw [GrAlg.whiskerRight_toLin_tmul, cupShift_one, GrBimod.tmul_sum_left, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [tmul_smul_left, map_smul]
  rfl

theorem cupLoc_form (d : ℕ) (y : P.carrier) :
    ∃ w : ℕ → (Ep k i μ π ≫ P).carrier, (cupLoc t2 P d).toLin y =
      ∑ f ∈ Finset.range (μ.1 i.castSucc), tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P)
        (zFs t2 f) (w f) + eT t2 P (μ.1 i.castSucc) d y := by
  induction d with
  | zero =>
    refine ⟨fun f => ((-1 : k) ^ (μ.1 i.castSucc - f)) •
      tmul (M := Ep k i μ π) (N := P) (eXEs t2 (μ.1 i.castSucc - f)) y, ?_⟩
    change (cupP t2 P).toLin y = _
    rw [cupP_apply, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, eXEs_zero]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [tmul_smul_right]
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨fun f => (dotShift t2 ▷ P).toLin (w f), ?_⟩
    change (Fp k i μ π ◁ (dotShift t2 ▷ P)).toLin ((cupLoc t2 P d).toLin y) = _
    rw [hw, map_add, map_sum]
    congr 1
    rw [GrAlg.whiskerLeft_toLin_tmul, dotShift_whiskerRight_tmul]

theorem T_span (t : (Fp k i μ π ≫ (Ep k i μ π ≫ P)).carrier) :
    ∃ (U : ℕ → ℕ → P.carrier) (V : ℕ → P.carrier),
      t = ∑ q ∈ Finset.range (μ.1 i.castSucc), ∑ p ∈ Finset.range (μ.1 i.succ),
        eT t2 P q p (U q p) + ∑ d ∈ Finset.range (μ.1 i.succ), (cupLoc t2 P d).toLin (V d) := by
  obtain ⟨u, hu⟩ := FE_coords t2 P t
  choose w hw using fun d => cupLoc_form t2 P d (u (μ.1 i.castSucc) d)
  let x : ℕ → (Ep k i μ π ≫ P).carrier := fun q =>
    ∑ p ∈ Finset.range (μ.1 i.succ), tmul (M := Ep k i μ π) (N := P) (zEs t2 p) (u q p) -
      ∑ d ∈ Finset.range (μ.1 i.succ), w d q
  choose U hU using fun q => E_exists' t2 P (x q)
  refine ⟨U, fun d => u (μ.1 i.castSucc) d, ?_⟩
  rw [hu, Finset.sum_range_succ]
  simp only [hw, Finset.sum_add_distrib]
  rw [← add_assoc]
  congr 1
  rw [Finset.sum_comm (s := Finset.range (μ.1 i.succ)) (t := Finset.range (μ.1 i.castSucc)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : ∀ v : ℕ → P.carrier, ∑ p ∈ Finset.range (μ.1 i.succ), eT t2 P q p (v p) =
      tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P) (zFs t2 q)
        (∑ p ∈ Finset.range (μ.1 i.succ), tmul (M := Ep k i μ π) (N := P) (zEs t2 p) (v p)) :=
    fun v => (GrBimod.tmul_sum_right _ _ _).symm
  rw [e1, e1, ← hU q, ← GrBimod.tmul_sum_right, ← tmul_add_right, sub_add_cancel]

theorem T_indep (U : ℕ → ℕ → P.carrier) (V : ℕ → P.carrier)
    (h : ∑ q ∈ Finset.range (μ.1 i.castSucc), ∑ p ∈ Finset.range (μ.1 i.succ),
        eT t2 P q p (U q p) + ∑ d ∈ Finset.range (μ.1 i.succ), (cupLoc t2 P d).toLin (V d) = 0) :
    (∀ q < μ.1 i.castSucc, ∀ p < μ.1 i.succ, U q p = 0) ∧ ∀ d < μ.1 i.succ, V d = 0 := by
  choose w hw using fun d => cupLoc_form t2 P d (V d)
  have hV : ∀ d < μ.1 i.succ, V d = 0 := by
    let z : ℕ → (Ep k i μ π ≫ P).carrier := fun q => if q < μ.1 i.castSucc then
      ∑ p ∈ Finset.range (μ.1 i.succ), tmul (M := Ep k i μ π) (N := P) (zEs t2 p) (U q p) +
        ∑ d ∈ Finset.range (μ.1 i.succ), w d q
      else ∑ d ∈ Finset.range (μ.1 i.succ), tmul (M := Ep k i μ π) (N := P) (zEs t2 d) (V d)
    have r1 : ∑ q ∈ Finset.range (μ.1 i.castSucc), ∑ p ∈ Finset.range (μ.1 i.succ),
        eT t2 P q p (U q p) = ∑ q ∈ Finset.range (μ.1 i.castSucc),
          tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P) (zFs t2 q)
            (∑ p ∈ Finset.range (μ.1 i.succ), tmul (M := Ep k i μ π) (N := P) (zEs t2 p) (U q p)) :=
      Finset.sum_congr rfl fun q _ => (GrBimod.tmul_sum_right _ _ _).symm
    have r2 : ∑ d ∈ Finset.range (μ.1 i.succ), (cupLoc t2 P d).toLin (V d) =
        ∑ q ∈ Finset.range (μ.1 i.castSucc),
          tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P) (zFs t2 q)
            (∑ d ∈ Finset.range (μ.1 i.succ), w d q) +
        tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P) (zFs t2 (μ.1 i.castSucc))
          (∑ d ∈ Finset.range (μ.1 i.succ), tmul (M := Ep k i μ π) (N := P) (zEs t2 d) (V d)) := by
      rw [Finset.sum_congr rfl (fun d _ => hw d), Finset.sum_add_distrib,
        Finset.sum_comm (s := Finset.range (μ.1 i.succ)), GrBimod.tmul_sum_right]
      congr 1
      exact Finset.sum_congr rfl fun q _ => (GrBimod.tmul_sum_right _ _ _).symm
    have hsplit : ∑ q ∈ Finset.range (μ.1 i.castSucc + 1),
        tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P) (zFs t2 q) (z q) = 0 := by
      rw [← h, r1, r2, ← add_assoc, ← Finset.sum_add_distrib, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mem_range] at hq
        rw [← tmul_add_right]
        exact congrArg _ (if_pos hq)
      · exact congrArg _ (if_neg (lt_irrefl _))
    have hz := F_unique' t2 (Ep k i μ π ≫ P) z hsplit (μ.1 i.castSucc) (Nat.lt_succ_self _)
    have hz' : ∑ d ∈ Finset.range (μ.1 i.succ),
        tmul (M := Ep k i μ π) (N := P) (zEs t2 d) (V d) = 0 := (if_neg (lt_irrefl _)).symm.trans hz
    exact E_unique' t2 P V hz'
  refine ⟨?_, hV⟩
  have h0 : ∑ d ∈ Finset.range (μ.1 i.succ), (cupLoc t2 P d).toLin (V d) = 0 :=
    Finset.sum_eq_zero fun d hd => by rw [hV d (Finset.mem_range.1 hd), map_zero]
  rw [h0, add_zero] at h
  exact FE_unique t2 P _ (Nat.le_succ _) U h

end TSide

end Vmn

end CatSW

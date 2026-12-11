/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.InversionSigmaD

/-!
# The local inversion relation for `ρ_{i,λ}` (paper, Definition 4.2 (R4), §5.2)
-/

@[expose] public section

open CategoryTheory Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp KLLocal


/-! ### Degrees -/

section Degrees

variable {k : Type u} [CommRing k] {Aρ Aν Aμ Aμ' C : GrAlg k}
  {F' : Aρ ⟶ Aμ'} {Eiρ : Aμ' ⟶ Aρ} {Ejν : Aρ ⟶ Aν} {Fiμ : Aν ⟶ Aμ} {Ejμ : Aμ' ⟶ Aμ}
  {Eiν : Aμ ⟶ Aν}

lemma genSigma_isHomogeneous (cup : 𝟙 Aρ ⟶ F' ≫ Eiρ) (cross : Eiρ ≫ Ejν ⟶ Ejμ ≫ Eiν)
    (cap : Eiν ≫ Fiμ ⟶ 𝟙 Aμ) (P : Aμ ⟶ C) {d1 d2 d3 : ℤ}
    (h1 : GrBimod.Hom.IsHomogeneous cup d1) (h2 : GrBimod.Hom.IsHomogeneous cross d2)
    (h3 : GrBimod.Hom.IsHomogeneous cap d3) :
    ∃ d, GrBimod.Hom.IsHomogeneous (genSigma cup cross cap P) d :=
  ⟨_, (GrAlg.leftUnitor_inv_isHomogeneous _).comp ((GrAlg.whiskerRight_isHomogeneous h1 _).comp
    ((GrAlg.associator_hom_isHomogeneous _ _ _).comp ((GrAlg.whiskerLeft_isHomogeneous _
      ((GrAlg.associator_inv_isHomogeneous _ _ _).comp ((GrAlg.whiskerRight_isHomogeneous h2 _).comp
        (GrAlg.associator_hom_isHomogeneous _ _ _)))).comp
      (GrAlg.whiskerLeft_isHomogeneous _ (GrAlg.whiskerLeft_isHomogeneous _
        ((GrAlg.associator_inv_isHomogeneous _ _ _).comp ((GrAlg.whiskerRight_isHomogeneous h3 _).comp
          (GrAlg.leftUnitor_hom_isHomogeneous _))))))))⟩

end Degrees

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n}
  {ν μ π : WeakComp n m} {C : GrAlg k}

section Homog

variable (t1 : CatSW.StepRel i ν μ) (t2 : CatSW.StepRel i μ π) (P : Rinv k m (L μ) ⟶ C)

lemma sigmaD_hom : ∃ d, GrBimod.Hom.IsHomogeneous (sigmaD t1 t2 P) d :=
  genSigma_isHomogeneous _ _ _ P (cupShift_isHomogeneous t2) (crossShift_isHomogeneous t1 t2 t1 t2)
    (capShift_isHomogeneous t1)

lemma capLoc_hom (mm : ℕ) : ∃ d, GrBimod.Hom.IsHomogeneous (capLoc t1 P mm) d := by
  induction mm with
  | zero => exact ⟨_, (GrAlg.associator_inv_isHomogeneous _ _ _).comp
      ((GrAlg.whiskerRight_isHomogeneous (capShift_isHomogeneous t1) P).comp
        (GrAlg.leftUnitor_hom_isHomogeneous P))⟩
  | succ mm ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨_, (GrAlg.whiskerRight_isHomogeneous (dotShift_isHomogeneous t1) _).comp hd⟩

lemma cupLoc_hom (mm : ℕ) : ∃ d, GrBimod.Hom.IsHomogeneous (cupLoc t2 P mm) d := by
  induction mm with
  | zero => exact ⟨_, (GrAlg.leftUnitor_inv_isHomogeneous P).comp
      ((GrAlg.whiskerRight_isHomogeneous (cupShift_isHomogeneous t2) P).comp
        (GrAlg.associator_hom_isHomogeneous _ _ _))⟩
  | succ mm ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨_, hd.comp (GrAlg.whiskerLeft_isHomogeneous _
      (GrAlg.whiskerRight_isHomogeneous (dotShift_isHomogeneous t2) P))⟩

end Homog

section Helpers

variable (t1 : CatSW.StepRel i ν μ) (P : Rinv k m (L μ) ⟶ C)

lemma sB_zero (coef : ℕ → Rinv k m (L μ)) (q : ℕ) : sB t1 P coef q 0 = 0 := by
  unfold sB
  exact Finset.sum_eq_zero fun g _ => by rw [map_zero, eS_zero, smul_zero]

lemma PsiS_zero_of (coef : ℕ → Rinv k m (L μ)) (Y : ℕ → ℕ → P.carrier) (Z : ℕ → P.carrier)
    (hY : ∀ p < μ.1 i.succ, ∀ q < μ.1 i.castSucc, Y p q = 0)
    (hZ : ∀ q < μ.1 i.castSucc, Z q = 0) : PsiS t1 P coef Y Z = 0 := by
  unfold PsiS
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro q hq; rw [hZ q (Finset.mem_range.1 hq), sB_zero]
  · intro p hp
    exact Finset.sum_eq_zero fun q hq => by
      rw [hY p (Finset.mem_range.1 hp) q (Finset.mem_range.1 hq), eS_zero]

lemma capLoc_PsiS (coef : ℕ → Rinv k m (L μ)) (Y : ℕ → ℕ → P.carrier) (Z : ℕ → P.carrier)
    (mm : ℕ) : (capLoc t1 P mm).toLin (PsiS t1 P coef Y Z) =
      ∑ p ∈ Finset.range (μ.1 i.succ), ∑ q ∈ Finset.range (μ.1 i.castSucc),
        (capLoc t1 P mm).toLin (eS t1 P p q (Y p q)) +
      ∑ q ∈ Finset.range (μ.1 i.castSucc), Cf t1 P coef q mm (Z q) := by
  unfold PsiS
  rw [map_add, map_sum, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun p _ => map_sum _ _ _
  · exact Finset.sum_congr rfl fun q _ => capLoc_sB t1 P coef q mm (Z q)

end Helpers

omit [IsDomain k] in
lemma sum_range_ite_lt {X : Type*} [AddCommMonoid X] (F : ℕ → X) {c b : ℕ} (hcb : c ≤ b) :
    ∑ d ∈ Finset.range b, (if d < c then F d else 0) = ∑ d ∈ Finset.range c, F d := by
  rw [← Finset.sum_filter]
  congr 1
  ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega

omit [CommRing k] [IsDomain k] in
lemma extN_val {X : Type*} [Zero X] {N : ℕ} (y : Fin N → X) (j : Fin N) : extN y j = y j := by
  simp [extN, j.isLt]

lemma neg_fun_bijective {V : Type*} [AddCommGroup V] (f : V → V) (hf : ∀ z, f z = -z) :
    Function.Bijective f := by
  have : f = fun z => -z := funext hf
  subst this
  exact ⟨fun x y h => neg_injective h, fun x => ⟨-x, neg_neg x⟩⟩

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ} {i : Fin n}
  {ν μ π : WeakComp n m} {C : GrAlg k}

theorem locRhoNegZero (t2 : CatSW.StepRel i μ π) (P : Rinv k m (L μ) ⟶ C) (c : ℕ)
    (ha : μ.1 i.castSucc = 0) (hc : μ.1 i.succ = c) :
    LocRhoNegZero t2 P c := by
  classical
  obtain ⟨δ, h1, h2⟩ := exists_inv_cupOnly (fun mm : Fin c => cupLoc t2 P mm)
    (fun mm => Classical.choose (cupLoc_hom t2 P mm))
    (fun mm => Classical.choose_spec (cupLoc_hom t2 P mm))
    (fun y hy mm => by
      have h := (T_indep t2 P (fun _ _ => 0) (extN y) (by
        rw [ha, Finset.range_zero, Finset.sum_empty, zero_add, hc]
        rw [← sum_fin_extN y (fun d z => (cupLoc t2 P d).toLin z)]
        exact hy)).2 mm (by rw [hc]; exact mm.isLt)
      rwa [extN_val] at h)
    (fun t => by
      obtain ⟨U, V, ht⟩ := T_span t2 P t
      refine ⟨fun mm => V mm, ?_⟩
      rw [ht, ha, Finset.range_zero, Finset.sum_empty, zero_add, hc]
      exact Fin.sum_univ_eq_sum_range (fun d => (cupLoc t2 P d).toLin (V d)) c)
  exact ⟨δ, h1, h2⟩

theorem locRhoPosZero (t1 : CatSW.StepRel i ν μ) (P : Rinv k m (L μ) ⟶ C) (c : ℕ)
    (hb : μ.1 i.succ = 0) (hc : μ.1 i.castSucc = c) :
    LocRhoPosZero t1 P c := by
  classical
  let coef : ℕ → Rinv k m (L μ) := fun _ => 1
  have hcoef : coef 0 = 1 := rfl
  let κ : ℕ → ℕ → P.carrier → P.carrier := fun q j z =>
    if j < c then Cf t1 P coef q (c - 1 - j) z else 0
  have hz : ∀ q j, κ q j 0 = 0 := fun q j => by
    simp only [κ]; split_ifs <;> simp only [Cf_zero]
  have hlow : ∀ q j y, q < j → κ q j y = 0 := fun q j y hqj => by
    simp only [κ]; split_ifs with hj
    · exact Cf_low t1 P coef q _ y (by omega)
    · rfl
  have hdiag : ∀ j < c, Function.Bijective (κ j j) := fun j hj => by
    have : κ j j = id := funext fun z => by
      simp only [κ, if_pos hj]; exact Cf_diag t1 P coef hcoef j _ z (by omega)
    rw [this]; exact Function.bijective_id
  obtain ⟨tinj, tsurj⟩ := tri_solve κ c hz hlow hdiag
  have hcap : ∀ Y Z mm, (capLoc t1 P mm).toLin (PsiS t1 P coef Y Z) =
      ∑ q ∈ Finset.range c, Cf t1 P coef q mm (Z q) := fun Y Z mm => by
    rw [capLoc_PsiS, hb, Finset.range_zero, Finset.sum_empty, zero_add, hc]
  obtain ⟨γ, h1, h2⟩ := exists_inv_capOnly (fun mm : Fin c => capLoc t1 P mm)
    (fun mm => Classical.choose (capLoc_hom t1 P mm))
    (fun mm => Classical.choose_spec (capLoc_hom t1 P mm))
    (fun s hs => by
      obtain ⟨Y, Z, rfl⟩ := S_span t1 P coef hcoef s
      have hZ := tinj Z (fun j hj => by
        have := hs ⟨c - 1 - j, by omega⟩
        simp only at this
        rw [hcap] at this
        rw [← this]
        exact Finset.sum_congr rfl fun q _ => by simp only [κ, if_pos hj])
      exact PsiS_zero_of t1 P coef Y Z (fun p hp => by omega) (fun q hq => hZ q (by omega)))
    (fun y => by
      obtain ⟨Z, hZ⟩ := tsurj (fun j => if j < c then extN y (c - 1 - j) else 0)
      refine ⟨PsiS t1 P coef (fun _ _ => 0) Z, fun mm => ?_⟩
      rw [hcap]
      have := hZ (c - 1 - mm) (by omega)
      rw [if_pos (by omega), show c - 1 - (c - 1 - (mm : ℕ)) = mm by omega, extN_val] at this
      rw [← this]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [κ, if_pos (show c - 1 - (mm : ℕ) < c by omega),
        show c - 1 - (c - 1 - (mm : ℕ)) = mm by omega])
  exact ⟨γ, h1, h2⟩

theorem locRhoPos (t1 : CatSW.StepRel i ν μ) (t2 : CatSW.StepRel i μ π)
    (P : Rinv k m (L μ) ⟶ C) (c : ℕ) (hc : μ.1 i.castSucc = μ.1 i.succ + c) :
    LocRhoPos t1 t2 P c := by
  classical
  set a := μ.1 i.castSucc with ha_def
  set b := μ.1 i.succ with hb_def
  let coef : ℕ → Rinv k m (L μ) := Rinv.esymm (L μ) t2.q
  have hcoef : coef 0 = 1 := esymm_zero_eq_one t2
  let κ : ℕ → ℕ → P.carrier → P.carrier := fun q j z =>
    if j < c then Cf t1 P coef q (c - 1 - j) z
    else if j < a then Vf t1 P coef q (j - c) z else 0
  have hz : ∀ q j, κ q j 0 = 0 := fun q j => by
    simp only [κ]; split_ifs <;> simp only [Cf_zero, Vf_zero]
  have hlow : ∀ q j y, q < j → κ q j y = 0 := fun q j y hqj => by
    simp only [κ]; split_ifs with hj hj'
    · exact Cf_low t1 P coef q _ y (by omega)
    · exact Vf_low t1 P coef q _ y (by omega)
    · rfl
  have hdiag : ∀ j < a, Function.Bijective (κ j j) := fun j hj => by
    by_cases hjc : j < c
    · have : κ j j = id := funext fun z => by
        simp only [κ, if_pos hjc]; exact Cf_diag t1 P coef hcoef j _ z (by omega)
      rw [this]; exact Function.bijective_id
    · exact neg_fun_bijective _ fun z => by
        simp only [κ, if_neg hjc, if_pos hj]
        exact Vf_diag t1 P coef hcoef j _ z (by omega) (by omega)
  obtain ⟨tinj, tsurj⟩ := tri_solve κ a hz hlow hdiag
  obtain ⟨σ', γ, h1, h2, h3, h4, h5⟩ := exists_inv_column (sigmaD t1 t2 P)
    (fun mm : Fin c => capLoc t1 P mm)
    (fun mm => Classical.choose (capLoc_hom t1 P mm))
    (Classical.choose_spec (sigmaD_hom t1 t2 P))
    (fun mm => Classical.choose_spec (capLoc_hom t1 P mm))
    (fun s hσ hs => by
      obtain ⟨Y, Z, rfl⟩ := S_span t1 P coef hcoef s
      rw [sigmaD_PsiS] at hσ
      obtain ⟨hY, hV⟩ := T_indep t2 P (fun q p => Y p q) _ hσ
      have hW : ∀ d, ∑ p ∈ Finset.range b, ∑ q ∈ Finset.range a, Wf t1 P p q d (Y p q) = 0 :=
        fun d => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => by
          rw [hY q (Finset.mem_range.1 hq) p (Finset.mem_range.1 hp), Wf_zero]
      have hC : ∀ mm, ∑ p ∈ Finset.range b, ∑ q ∈ Finset.range a,
          (capLoc t1 P mm).toLin (eS t1 P p q (Y p q)) = 0 :=
        fun mm => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => by
          rw [hY q (Finset.mem_range.1 hq) p (Finset.mem_range.1 hp), eS_zero, map_zero]
      have hZ := tinj Z (fun j hj => by
        by_cases hjc : j < c
        · have := hs ⟨c - 1 - j, by omega⟩
          simp only at this
          rw [capLoc_PsiS, hC, zero_add] at this
          rw [← this]
          exact Finset.sum_congr rfl fun q _ => by simp only [κ, if_pos hjc]
        · have := hV (j - c) (by omega)
          rw [hW, zero_add] at this
          rw [← this]
          exact Finset.sum_congr rfl fun q _ => by simp only [κ, if_neg hjc, if_pos hj]; rfl)
      exact PsiS_zero_of t1 P coef Y Z (fun p hp q hq => hY q hq p hp) hZ)
    (fun t y => by
      obtain ⟨U, V, rfl⟩ := T_span t2 P t
      let Y : ℕ → ℕ → P.carrier := fun p q => U q p
      obtain ⟨Z, hZ⟩ := tsurj (fun j => if j < c then
        extN y (c - 1 - j) - ∑ p ∈ Finset.range b, ∑ q ∈ Finset.range a,
          (capLoc t1 P (c - 1 - j)).toLin (eS t1 P p q (Y p q))
        else V (j - c) - ∑ p ∈ Finset.range b, ∑ q ∈ Finset.range a, Wf t1 P p q (j - c) (Y p q))
      refine ⟨PsiS t1 P coef Y Z, ?_, fun mm => ?_⟩
      · rw [sigmaD_PsiS]
        congr 1
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_range] at hd
        have := hZ (d + c) (by omega)
        rw [if_neg (by omega), show d + c - c = d by omega] at this
        congr 1
        rw [← eq_sub_iff_add_eq', ← this]
        exact Finset.sum_congr rfl fun q _ => by
          simp only [κ, if_neg (show ¬ d + c < c by omega), if_pos (show d + c < a by omega),
            show d + c - c = d by omega]
          rfl
      · rw [capLoc_PsiS]
        have := hZ (c - 1 - mm) (by omega)
        rw [if_pos (by omega), show c - 1 - (c - 1 - (mm : ℕ)) = mm by omega, extN_val] at this
        rw [← eq_sub_iff_add_eq', ← this]
        exact Finset.sum_congr rfl fun q _ => by
          simp only [κ, if_pos (show c - 1 - (mm : ℕ) < c by omega),
            show c - 1 - (c - 1 - (mm : ℕ)) = mm by omega])
  exact ⟨σ', γ, h1, h2, h3, h4, h5⟩

theorem locRhoNeg (t1 : CatSW.StepRel i ν μ) (t2 : CatSW.StepRel i μ π)
    (P : Rinv k m (L μ) ⟶ C) (c : ℕ) (hc : μ.1 i.succ = μ.1 i.castSucc + c) :
    LocRhoNeg t1 t2 P c := by
  classical
  set a := μ.1 i.castSucc with ha_def
  set b := μ.1 i.succ with hb_def
  let coef : ℕ → Rinv k m (L μ) := Rinv.esymm (L μ) t2.q
  have hcoef : coef 0 = 1 := esymm_zero_eq_one t2
  let κ : ℕ → ℕ → P.carrier → P.carrier := fun j d z =>
    if j < c then (if j = d then z else 0)
    else if j < b then Vf t1 P coef (j - c) d z else 0
  have hz : ∀ q j, κ q j 0 = 0 := fun q j => by
    simp only [κ]; split_ifs <;> simp only [Vf_zero]
  have hlow : ∀ q j y, q < j → κ q j y = 0 := fun q j y hqj => by
    simp only [κ]; split_ifs with h1 h2 h3
    · omega
    · rfl
    · exact Vf_low t1 P coef _ _ y (by omega)
    · rfl
  have hdiag : ∀ j < b, Function.Bijective (κ j j) := fun j hj => by
    by_cases hjc : j < c
    · have : κ j j = id := funext fun z => by simp only [κ, if_pos hjc, if_true]; rfl
      rw [this]; exact Function.bijective_id
    · exact neg_fun_bijective _ fun z => by
        simp only [κ, if_neg hjc, if_pos hj]
        exact Vf_diag t1 P coef hcoef _ j z hj (by omega)
  obtain ⟨tinj, tsurj⟩ := tri_solve κ b hz hlow hdiag
  -- the equation `d` of the system, unknowns `X j = y_j` (`j < c`), `X (c + q) = Z q`
  have heq : ∀ (X : ℕ → P.carrier) d, ∑ j ∈ Finset.range b, κ j d (X j) =
      (if d < c then X d else 0) + ∑ q ∈ Finset.range a, Vf t1 P coef q d (X (c + q)) := by
    intro X d
    rw [hc, add_comm a c, Finset.sum_range_add]
    congr 1
    · rw [Finset.sum_congr rfl fun j hj => (by
          simp only [κ, if_pos (Finset.mem_range.1 hj)] : κ j d (X j) = if j = d then X j else 0),
        Finset.sum_ite_eq']
      simp only [Finset.mem_range]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_range] at hq
      simp only [κ, if_neg (show ¬ c + q < c by omega), if_pos (show c + q < b by omega),
        show c + q - c = q by omega]
  have hcups : ∀ y : Fin c → P.carrier, ∑ mm : Fin c, (cupLoc t2 P mm).toLin (y mm) =
      ∑ d ∈ Finset.range b, (cupLoc t2 P d).toLin (if d < c then extN y d else 0) := by
    intro y
    rw [sum_fin_extN y (fun d z => (cupLoc t2 P d).toLin z), ← sum_range_ite_lt _ (by omega : c ≤ b)]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · rfl
    · rw [map_zero]
  obtain ⟨σ', δ, h1, h2, h3, h4, h5⟩ := exists_inv_row (sigmaD t1 t2 P)
    (fun mm : Fin c => cupLoc t2 P mm)
    (fun mm => Classical.choose (cupLoc_hom t2 P mm))
    (Classical.choose_spec (sigmaD_hom t1 t2 P))
    (fun mm => Classical.choose_spec (cupLoc_hom t2 P mm))
    (fun s y hsy => by
      obtain ⟨Y, Z, rfl⟩ := S_span t1 P coef hcoef s
      rw [sigmaD_PsiS, hcups, add_assoc, ← Finset.sum_add_distrib] at hsy
      simp only [← map_add] at hsy
      obtain ⟨hY, hV⟩ := T_indep t2 P (fun q p => Y p q) _ hsy
      have hW : ∀ d, ∑ p ∈ Finset.range b, ∑ q ∈ Finset.range a, Wf t1 P p q d (Y p q) = 0 :=
        fun d => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => by
          rw [hY q (Finset.mem_range.1 hq) p (Finset.mem_range.1 hp), Wf_zero]
      let X : ℕ → P.carrier := fun j => if j < c then extN y j else Z (j - c)
      have hX := tinj X (fun d hd => by
        have := hV d hd
        rw [hW, zero_add] at this
        rw [heq]
        refine Eq.trans ?_ this
        rw [add_comm]
        congr 1
        · exact Finset.sum_congr rfl fun q _ => by
            simp only [X, if_neg (show ¬ c + q < c by omega), show c + q - c = q by omega]; rfl
        · split_ifs with hdc
          · simp only [X, if_pos hdc]
          · rfl)
      refine ⟨PsiS_zero_of t1 P coef Y Z (fun p hp q hq => hY q hq p hp) (fun q hq => ?_),
        fun mm => ?_⟩
      · have := hX (c + q) (by omega)
        simpa only [X, if_neg (show ¬ c + q < c by omega), show c + q - c = q by omega] using this
      · have := hX mm (by omega)
        simpa only [X, if_pos mm.isLt, extN_val] using this)
    (fun t => by
      obtain ⟨U, V, rfl⟩ := T_span t2 P t
      let Y : ℕ → ℕ → P.carrier := fun p q => U q p
      obtain ⟨X, hX⟩ := tsurj (fun d =>
        V d - ∑ p ∈ Finset.range b, ∑ q ∈ Finset.range a, Wf t1 P p q d (Y p q))
      refine ⟨PsiS t1 P coef Y (fun q => X (c + q)), fun mm => X mm, ?_⟩
      rw [sigmaD_PsiS, hcups, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [← map_add]
      congr 1
      have := hX d hd
      rw [heq] at this
      rw [add_assoc, ← eq_sub_iff_add_eq', ← this, add_comm]
      congr 1
      split_ifs with hdc
      · exact extN_val (fun mm : Fin c => X mm) ⟨d, hdc⟩
      · rfl)
  exact ⟨σ', δ, h1, h2, h3, h4, h5⟩

end Vmn

end CatSW

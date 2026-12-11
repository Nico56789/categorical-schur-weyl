/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm52Sound

/-!
# Theorem 5.2 (`thm:KL-2rep`), first sentence, part 6: the relations of Definition 4.1

`G_isKL : (G k n m).IsKL`: the bimodule maps of §5.2 satisfy all the relations of
Definition 4.1 (`2KM-alg`): the quiver Hecke relations, the adjunction relations and the inversion
relations (one field of `TwoKM.KLData.IsKL` per defining relation).

Each field is obtained from `interp_eq_of_rel` (soundness + the relations of Definition 4.2 for
the 2-representation `DKL` on `𝒱_{m,n}`, `theorem_5_2`, + faithfulness) applied to the
corresponding constructor of `TwoKM.Rel`, after unfolding `TwoKM.KLData.interp` at the canonical
intermediate weights (the same unfolding steps as in `TwoKM/LiftBicat4.lean`, where the converse
implication is proved).  Nothing is recomputed on bimodules.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open CategoryTheory Limits Bicategory Opposite

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp LiftBicatSimp TwoKM TwoKM.KLData

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

local notation "GG" => G k n m

/-! ### Quiver Hecke relations -/

lemma G_dot_cross_left (i j : Fin n) (hij : i ≠ j) {a b b' c : Wt n} (h₁ : a + Vmn.α j = b)
    (h₂ : b + Vmn.α i = c) (h₃ : a + Vmn.α i = b') (h₄ : b' + Vmn.α j = c) :
    ((GG).E j a b h₁ ◁ (GG).x i h₂) ≫ (GG).τ i j h₁ h₂ h₃ h₄ -
      (GG).τ i j h₁ h₂ h₃ h₄ ≫ ((GG).x i h₃ ▷ (GG).E j b' c h₄) = 0 := by
  subst h₁ h₃
  have key := interp_eq_of_rel (m := m) (Rel.dot_cross_left (k := k) i j hij a) a c rfl h₂ h₄
  erw [KLData.interp_sub, KLData.interp_vcomp_of (Pre.xL i j a) (Pre.cross i j a) a c rfl h₂ h₂ h₄,
    KLData.interp_vcomp_of (Pre.cross i j a) (Pre.xR j i a) a c rfl h₂ h₄ h₄, KLData.interp_zero] at key
  simp only [Pre.xL, Pre.xR, KLData.interp, idCompDefeq] at key
  exact key

lemma G_dot_cross_left_self (i : Fin n) {a b c : Wt n} (h₁ : a + Vmn.α i = b)
    (h₂ : b + Vmn.α i = c) :
    ((GG).E i a b h₁ ◁ (GG).x i h₂) ≫ (GG).τ i i h₁ h₂ h₁ h₂ -
      (GG).τ i i h₁ h₂ h₁ h₂ ≫ ((GG).x i h₁ ▷ (GG).E i b c h₂) = 𝟙 _ := by
  subst h₁
  have key := interp_eq_of_rel (m := m) (Rel.dot_cross_left_self (k := k) i a) a c rfl h₂ h₂
  erw [KLData.interp_sub, KLData.interp_vcomp_of (Pre.xL i i a) (Pre.cross i i a) a c rfl h₂ h₂ h₂,
    KLData.interp_vcomp_of (Pre.cross i i a) (Pre.xR i i a) a c rfl h₂ h₂ h₂, KLData.interp_id] at key
  simp only [Pre.xL, Pre.xR, KLData.interp, idCompDefeq] at key
  exact key

lemma G_dot_cross_right (i j : Fin n) (hij : i ≠ j) {a b b' c : Wt n} (h₁ : a + Vmn.α j = b)
    (h₂ : b + Vmn.α i = c) (h₃ : a + Vmn.α i = b') (h₄ : b' + Vmn.α j = c) :
    (GG).τ i j h₁ h₂ h₃ h₄ ≫ ((GG).E i a b' h₃ ◁ (GG).x j h₄) -
      ((GG).x j h₁ ▷ (GG).E i b c h₂) ≫ (GG).τ i j h₁ h₂ h₃ h₄ = 0 := by
  subst h₁ h₃
  have key := interp_eq_of_rel (m := m) (Rel.dot_cross_right (k := k) i j hij a) a c rfl h₂ h₄
  erw [KLData.interp_sub, KLData.interp_vcomp_of (Pre.cross i j a) (Pre.xL j i a) a c rfl h₂ h₄ h₄,
    KLData.interp_vcomp_of (Pre.xR i j a) (Pre.cross i j a) a c rfl h₂ h₂ h₄, KLData.interp_zero] at key
  simp only [Pre.xL, Pre.xR, KLData.interp, idCompDefeq] at key
  exact key

lemma G_dot_cross_right_self (i : Fin n) {a b c : Wt n} (h₁ : a + Vmn.α i = b)
    (h₂ : b + Vmn.α i = c) :
    (GG).τ i i h₁ h₂ h₁ h₂ ≫ ((GG).E i a b h₁ ◁ (GG).x i h₂) -
      ((GG).x i h₁ ▷ (GG).E i b c h₂) ≫ (GG).τ i i h₁ h₂ h₁ h₂ = 𝟙 _ := by
  subst h₁
  have key := interp_eq_of_rel (m := m) (Rel.dot_cross_right_self (k := k) i a) a c rfl h₂ h₂
  erw [KLData.interp_sub, KLData.interp_vcomp_of (Pre.cross i i a) (Pre.xL i i a) a c rfl h₂ h₂ h₂,
    KLData.interp_vcomp_of (Pre.xR i i a) (Pre.cross i i a) a c rfl h₂ h₂ h₂, KLData.interp_id] at key
  simp only [Pre.xL, Pre.xR, KLData.interp, idCompDefeq] at key
  exact key

lemma G_cross_sq_self (i : Fin n) {a b c : Wt n} (h₁ : a + Vmn.α i = b) (h₂ : b + Vmn.α i = c) :
    (GG).τ i i h₁ h₂ h₁ h₂ ≫ (GG).τ i i h₁ h₂ h₁ h₂ = 0 := by
  subst h₁
  have key := interp_eq_of_rel (m := m) (Rel.cross_sq_self (k := k) i a) a c rfl h₂ h₂
  erw [KLData.interp_vcomp_of (Pre.cross i i a) (Pre.cross i i a) a c rfl h₂ h₂ h₂, KLData.interp_zero] at key
  simp only [KLData.interp] at key
  exact key

lemma G_cross_sq_succ (i j : Fin n) (hh : j.val = i.val + 1) {a b b' c : Wt n}
    (h₁ : a + Vmn.α j = b) (h₂ : b + Vmn.α i = c) (h₃ : a + Vmn.α i = b') (h₄ : b' + Vmn.α j = c) :
    (GG).τ i j h₁ h₂ h₃ h₄ ≫ (GG).τ j i h₃ h₄ h₁ h₂ =
      (GG).E j a b h₁ ◁ (GG).x i h₂ - (GG).x j h₁ ▷ (GG).E i b c h₂ := by
  subst h₁ h₃
  have key := interp_eq_of_rel (m := m) (Rel.cross_sq_succ (k := k) i j hh a) a c rfl h₂ h₂
  erw [KLData.interp_sub, KLData.interp_vcomp_of (Pre.cross i j a) (Pre.cross j i a) a c rfl h₂ h₄ h₂] at key
  simp only [Pre.xL, Pre.xR, KLData.interp, idCompDefeq] at key
  exact key

lemma G_cross_sq_pred (i j : Fin n) (hh : i.val = j.val + 1) {a b b' c : Wt n}
    (h₁ : a + Vmn.α j = b) (h₂ : b + Vmn.α i = c) (h₃ : a + Vmn.α i = b') (h₄ : b' + Vmn.α j = c) :
    (GG).τ i j h₁ h₂ h₃ h₄ ≫ (GG).τ j i h₃ h₄ h₁ h₂ =
      (GG).x j h₁ ▷ (GG).E i b c h₂ - (GG).E j a b h₁ ◁ (GG).x i h₂ := by
  subst h₁ h₃
  have key := interp_eq_of_rel (m := m) (Rel.cross_sq_pred (k := k) i j hh a) a c rfl h₂ h₂
  erw [KLData.interp_sub, KLData.interp_vcomp_of (Pre.cross i j a) (Pre.cross j i a) a c rfl h₂ h₄ h₂] at key
  simp only [Pre.xL, Pre.xR, KLData.interp, idCompDefeq] at key
  exact key

lemma G_cross_sq_far (i j : Fin n) (hh : i.val + 1 < j.val ∨ j.val + 1 < i.val) {a b b' c : Wt n}
    (h₁ : a + Vmn.α j = b) (h₂ : b + Vmn.α i = c) (h₃ : a + Vmn.α i = b') (h₄ : b' + Vmn.α j = c) :
    (GG).τ i j h₁ h₂ h₃ h₄ ≫ (GG).τ j i h₃ h₄ h₁ h₂ = 𝟙 _ := by
  subst h₁ h₃
  have key := interp_eq_of_rel (m := m) (Rel.cross_sq_far (k := k) i j hh a) a c rfl h₂ h₂
  erw [KLData.interp_vcomp_of (Pre.cross i j a) (Pre.cross j i a) a c rfl h₂ h₄ h₂, KLData.interp_id] at key
  simp only [KLData.interp] at key
  exact key

/-! ### Braid relations -/

lemma G_braid_succ (i j : Fin n) (hh : j.val = i.val + 1) {a p q d t u : Wt n}
    (hl₁ : a + Vmn.α i = p) (hj₁ : p + Vmn.α j = q) (hi₁ : q + Vmn.α i = d)
    (hi₂ : p + Vmn.α i = t) (hj₂ : t + Vmn.α j = d) (hj₄ : a + Vmn.α j = u)
    (hl₄ : u + Vmn.α i = q) :
    (GG).braidL i j i hl₁ hj₁ hi₁ hi₂ hj₂ hl₁ hi₂ hj₁ hi₁ -
      (GG).braidR i j i hl₁ hj₁ hi₁ hj₄ hl₄ hl₄ hl₁ hj₁ hi₁ = 𝟙 _ := by
  subst hl₁ hj₁ hi₂ hj₄
  have key := interp_eq_of_rel (m := m) (Rel.braid_succ (k := k) i j hh a) a d rfl hi₁ hi₁
  erw [KLData.interp_sub (G := GG) (k := k)] at key
  erw [KLData.interp_braidL (G := GG) (k := k) i j i a d hi₁ hi₁] at key
  erw [KLData.interp_braidR (G := GG) (k := k) i j i a d hi₁ hi₁] at key
  erw [KLData.interp_id (G := GG) (k := k)] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
  · rfl

lemma G_braid_pred (i j : Fin n) (hh : i.val = j.val + 1) {a p q d t u : Wt n}
    (hl₁ : a + Vmn.α i = p) (hj₁ : p + Vmn.α j = q) (hi₁ : q + Vmn.α i = d)
    (hi₂ : p + Vmn.α i = t) (hj₂ : t + Vmn.α j = d) (hj₄ : a + Vmn.α j = u)
    (hl₄ : u + Vmn.α i = q) :
    (GG).braidL i j i hl₁ hj₁ hi₁ hi₂ hj₂ hl₁ hi₂ hj₁ hi₁ -
      (GG).braidR i j i hl₁ hj₁ hi₁ hj₄ hl₄ hl₄ hl₁ hj₁ hi₁ = -𝟙 _ := by
  subst hl₁ hj₁ hi₂ hj₄
  have key := interp_eq_of_rel (m := m) (Rel.braid_pred (k := k) i j hh a) a d rfl hi₁ hi₁
  erw [KLData.interp_sub (G := GG) (k := k)] at key
  erw [KLData.interp_braidL (G := GG) (k := k) i j i a d hi₁ hi₁] at key
  erw [KLData.interp_braidR (G := GG) (k := k) i j i a d hi₁ hi₁] at key
  erw [KLData.interp_smul (G := GG) (k := k), KLData.interp_id (G := GG) (k := k),
    neg_one_smul] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
  · rfl

lemma G_braid_zero (i j l : Fin n) (hh : ¬ (i = l ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1)))
    {a p q d t r s u : Wt n} (hl₁ : a + Vmn.α l = p) (hj₁ : p + Vmn.α j = q)
    (hi₁ : q + Vmn.α i = d) (hi₂ : p + Vmn.α i = t) (hj₂ : t + Vmn.α j = d)
    (hi₃ : a + Vmn.α i = r) (hl₂ : r + Vmn.α l = t) (hj₃ : r + Vmn.α j = s)
    (hl₃ : s + Vmn.α l = d) (hj₄ : a + Vmn.α j = u) (hl₄ : u + Vmn.α l = q)
    (hi₄ : u + Vmn.α i = s) :
    (GG).braidL i j l hl₁ hj₁ hi₁ hi₂ hj₂ hi₃ hl₂ hj₃ hl₃ -
      (GG).braidR i j l hl₁ hj₁ hi₁ hj₄ hl₄ hi₄ hi₃ hj₃ hl₃ = 0 := by
  subst hl₁ hj₁ hi₂ hi₃ hj₃ hj₄
  have key := interp_eq_of_rel (m := m) (Rel.braid_zero (k := k) i j l hh a) a d rfl hi₁ hl₃
  erw [KLData.interp_sub (G := GG) (k := k)] at key
  erw [KLData.interp_braidL (G := GG) (k := k) i j l a d hi₁ hl₃] at key
  erw [KLData.interp_braidR (G := GG) (k := k) i j l a d hi₁ hl₃] at key
  erw [KLData.interp_zero (G := GG) (k := k)] at key
  refine Eq.trans ?_ key
  congr 1

/-! ### Adjunction relations -/

lemma G_zigzagE (i : Fin n) {a b : Wt n} (h₁ : a + Vmn.α i = b) (h₂ : b + -Vmn.α i = a) :
    (λ_ ((GG).E i a b h₁)).inv ≫ (GG).η i h₁ h₂ ▷ (GG).E i a b h₁ ≫ (α_ _ _ _).hom ≫
      (GG).E i a b h₁ ◁ (GG).ε i h₂ h₁ ≫ (ρ_ _).hom = 𝟙 _ := by
  have key := interp_eq_of_rel (m := m) (Rel.zigzagE (k := k) i a b h₁) a b rfl h₁ h₁
  refine Eq.trans ?_ key
  symm
  unfold Pre.zigzagE
  have hb : TwoKM.act Vmn.α (.E i) a = b := h₁
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a b rfl hb (by wt_with [h₁.symm]) hb]
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a b rfl (by wt_with [h₁.symm])
    (by wt_with [h₁.symm]) hb]
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a b rfl (by wt_with [h₁.symm])
    (by wt_with [h₁.symm]) hb]
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a b rfl (by wt_with [h₁.symm])
    (by wt_with [h₁.symm]) hb]
  erw [interp_leftUnitorInv (G := GG) (k := k),
    interp_whiskerRight_of (G := GG) (k := k) (.E i) (.cup i a) a b rfl _ _ a rfl
      (by wt_with [h₁.symm]) h₁]
  erw [interp_cup_of (G := GG) (k := k) i a a rfl _ _ h₁ h₂]
  erw [interp_assoc_of (G := GG) (k := k) a (.E i) (.F i) (.E i) a b rfl _ _ b a h₁ h₂ h₁]
  erw [interp_whiskerLeft_of (G := GG) (k := k) (.E i) h₁ (.cap i b) a b rfl _ _ b h₁ rfl
    (by wt_with [h₁.symm]) rfl]
  erw [interp_cap_of (G := GG) (k := k) i b b rfl _ _ h₂ h₁]
  erw [interp_rightUnitor_of (G := GG) (k := k) a (.E i) a b rfl _ _ rfl]
  norm_eq

lemma G_zigzagF (i : Fin n) {a b : Wt n} (h₁ : a + -Vmn.α i = b) (h₂ : b + Vmn.α i = a) :
    (ρ_ ((GG).F i a b h₁)).inv ≫ (GG).F i a b h₁ ◁ (GG).η i h₂ h₁ ≫ (α_ _ _ _).inv ≫
      (GG).ε i h₁ h₂ ▷ (GG).F i a b h₁ ≫ (λ_ _).hom = 𝟙 _ := by
  have key := interp_eq_of_rel (m := m) (Rel.zigzagF (k := k) i a b h₁) a b rfl h₁ h₁
  refine Eq.trans ?_ key
  symm
  unfold Pre.zigzagF
  have hb : TwoKM.act Vmn.α (.F i) a = b := h₁
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a b rfl hb (by wt_with [h₁.symm]) hb]
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a b rfl (by wt_with [h₁.symm])
    (by wt_with [h₁.symm]) hb]
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a b rfl (by wt_with [h₁.symm])
    (by wt_with [h₁.symm]) hb]
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a b rfl (by wt_with [h₁.symm])
    (by wt_with [h₁.symm]) hb]
  erw [interp_rightUnitorInv_of (G := GG) (k := k) a (.F i) a b rfl _ _]
  erw [interp_whiskerLeft_of (G := GG) (k := k) (.F i) h₁ (.cup i b) a b rfl _ _ b h₁ rfl rfl
    (by wt_with [h₁.symm])]
  erw [interp_cup_of (G := GG) (k := k) i b b rfl _ _ h₂ h₁]
  erw [interp_assocInv_of (G := GG) (k := k) a (.F i) (.E i) (.F i) a b rfl _ _ b a h₁ h₂ h₁]
  erw [interp_whiskerRight_of (G := GG) (k := k) (.F i) (.cap i a) a b rfl _ _ a
    (by wt_with [h₁.symm]) rfl h₁]
  erw [interp_cap_of (G := GG) (k := k) i a a rfl _ _ h₁ h₂]
  erw [interp_leftUnitor (G := GG) (k := k)]
  norm_eq

/-! ### Inversion relations -/

lemma G_sigma_hom_inv (i j : Fin n) (hij : i ≠ j) {a p c q : Wt n} (h₁ : a + -Vmn.α i = p)
    (h₂ : p + Vmn.α j = c) (h₃ : c + Vmn.α i = q) (h₄ : q + -Vmn.α i = c) (h₅ : p + Vmn.α i = a)
    (h₆ : a + Vmn.α j = q) :
    (GG).sigma i j h₁ h₂ h₃ h₄ h₅ h₆ ≫ (GG).σInv i j hij h₆ h₄ h₁ h₂ = 𝟙 _ := by
  subst h₁ h₆
  have h : TwoKM.act Vmn.α (.comp (.E j) (.F i)) a = c := h₂
  have h' : TwoKM.act Vmn.α (.comp (.F i) (.E j)) a = c := h₄
  have key := interp_eq_of_rel (m := m) (Rel.sigma_hom_inv (k := k) i j hij a) a c rfl h h
  erw [KLData.interp_vcomp_of _ _ a c rfl h h' h, KLData.interp_sigma, KLData.interp_id] at key
  erw [interp_sigmaInv_of i j hij a a c rfl h' h (b := a + Vmn.α j) (b' := a + -Vmn.α i) rfl h'
    rfl h] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  exact key

lemma G_sigma_inv_hom (i j : Fin n) (hij : i ≠ j) {a p c q : Wt n} (h₁ : a + -Vmn.α i = p)
    (h₂ : p + Vmn.α j = c) (h₃ : c + Vmn.α i = q) (h₄ : q + -Vmn.α i = c) (h₅ : p + Vmn.α i = a)
    (h₆ : a + Vmn.α j = q) :
    (GG).σInv i j hij h₆ h₄ h₁ h₂ ≫ (GG).sigma i j h₁ h₂ h₃ h₄ h₅ h₆ = 𝟙 _ := by
  subst h₁ h₆
  have h : TwoKM.act Vmn.α (.comp (.E j) (.F i)) a = c := h₂
  have h' : TwoKM.act Vmn.α (.comp (.F i) (.E j)) a = c := h₄
  have key := interp_eq_of_rel (m := m) (Rel.sigma_inv_hom (k := k) i j hij a) a c rfl h' h'
  erw [KLData.interp_vcomp_of _ _ a c rfl h' h h', KLData.interp_sigma, KLData.interp_id] at key
  erw [interp_sigmaInv_of i j hij a a c rfl h' h (b := a + Vmn.α j) (b' := a + -Vmn.α i) rfl h'
    rfl h] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  exact key

lemma G_rhoPos_1 (i : Fin n) {a p q : Wt n} (h₁ : a + -Vmn.α i = p) (h₂ : p + Vmn.α i = a)
    (h₃ : a + Vmn.α i = q) (h₄ : q + -Vmn.α i = a) (h0 : 0 ≤ Vmn.pairing a i) :
    (GG).sigma i i h₁ h₂ h₃ h₄ h₂ h₃ ≫ (GG).ρInv i h₃ h₄ h₁ h₂ +
      ∑ mm : Fin (Vmn.pairing a i).toNat, (GG).capDots i h₁ h₂ mm ≫ (GG).ρInvPos i mm mm.2 h₁ h₂ =
        𝟙 _ := by
  subst h₁ h₃
  have h : TwoKM.act Vmn.α (.comp (.E i) (.F i)) a = a := h₂
  have hm : TwoKM.act Vmn.α (.comp (.F i) (.E i)) a = a := h₄
  have key := interp_eq_of_rel (m := m) (Rel.rhoPos_1 (k := k) i a h0) a a rfl h h
  erw [interp_add (G := GG) (k := k), interp_vcomp_of (G := GG) (k := k) _ _ a a rfl h hm h, interp_sigma (G := GG) (k := k) i i a a h hm,
    interp_finSum (G := GG) (k := k), interp_id (G := GG) (k := k)] at key
  erw [interp_rhoInv_of (G := GG) (k := k) i a a a rfl hm h (b := a + Vmn.α i) (b' := a + -Vmn.α i) rfl hm
    rfl h] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  have hs : ∀ m' : Fin (Vmn.pairing a i).toNat,
      (GG).interp k ((Pre.capDots i a m').vcomp (.rhoInvPos i a m' m'.2)) a a rfl h h =
        (GG).capDots i rfl h m' ≫ (GG).ρInvPos i m' m'.2 rfl h := by
    intro m'
    erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl h rfl h]
    erw [interp_capDots (G := GG) (k := k) i a m' h rfl]
    erw [interp_rhoInvPos_of (G := GG) (k := k) i a m' m'.2 a rfl rfl h (b := a + -Vmn.α i) rfl h]
    simp only [idCompDefeq, eqToHomDefeq]
    rfl
  erw [Finset.sum_congr rfl (fun m' _ => hs m')] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
  · rfl

lemma G_rhoPos_2 (i : Fin n) {a p q : Wt n} (h₁ : a + -Vmn.α i = p) (h₂ : p + Vmn.α i = a)
    (h₃ : a + Vmn.α i = q) (h₄ : q + -Vmn.α i = a) (h0 : 0 ≤ Vmn.pairing a i) :
    (GG).ρInv i h₃ h₄ h₁ h₂ ≫ (GG).sigma i i h₁ h₂ h₃ h₄ h₂ h₃ = 𝟙 _ := by
  subst h₁ h₃
  have h : TwoKM.act Vmn.α (.comp (.F i) (.E i)) a = a := h₄
  have hm : TwoKM.act Vmn.α (.comp (.E i) (.F i)) a = a := h₂
  have key := interp_eq_of_rel (m := m) (Rel.rhoPos_2 (k := k) i a h0) a a rfl h h
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl h hm h, interp_sigma (G := GG) (k := k) i i a a hm h, interp_id (G := GG) (k := k)] at key
  erw [interp_rhoInv_of (G := GG) (k := k) i a a a rfl h hm (b := a + Vmn.α i) (b' := a + -Vmn.α i) rfl h
    rfl hm] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
  · rfl

lemma G_rhoPos_3 (i : Fin n) {a p q : Wt n} (h₁ : a + -Vmn.α i = p) (h₂ : p + Vmn.α i = a)
    (h₃ : a + Vmn.α i = q) (h₄ : q + -Vmn.α i = a) (mm : ℕ) (hm : mm < (Vmn.pairing a i).toNat) :
    (GG).ρInv i h₃ h₄ h₁ h₂ ≫ (GG).capDots i h₁ h₂ mm = 0 := by
  subst h₁ h₃
  have h : TwoKM.act Vmn.α (.comp (.F i) (.E i)) a = a := h₄
  have hc : TwoKM.act Vmn.α (.comp (.E i) (.F i)) a = a := h₂
  have key := interp_eq_of_rel (m := m) (Rel.rhoPos_3 (k := k) i a mm hm) a a rfl h rfl
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl h hc rfl, interp_zero (G := GG) (k := k)] at key
  erw [interp_capDots (G := GG) (k := k) i a mm hc rfl, interp_rhoInv_of (G := GG) (k := k) i a a a rfl h hc (b := a + Vmn.α i)
    (b' := a + -Vmn.α i) rfl h rfl hc] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  refine Eq.trans ?_ key
  congr 1

lemma G_rhoPos_4 (i : Fin n) {a p q : Wt n} (h₁ : a + -Vmn.α i = p) (h₂ : p + Vmn.α i = a)
    (h₃ : a + Vmn.α i = q) (h₄ : q + -Vmn.α i = a) (mm : ℕ) (hm : mm < (Vmn.pairing a i).toNat) :
    (GG).ρInvPos i mm hm h₁ h₂ ≫ (GG).sigma i i h₁ h₂ h₃ h₄ h₂ h₃ = 0 := by
  subst h₁ h₃
  have hc : TwoKM.act Vmn.α (.comp (.E i) (.F i)) a = a := h₂
  have h' : TwoKM.act Vmn.α (.comp (.F i) (.E i)) a = a := h₄
  have key := interp_eq_of_rel (m := m) (Rel.rhoPos_4 (k := k) i a mm hm) a a rfl rfl h'
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl rfl hc h', interp_sigma (G := GG) (k := k) i i a a hc h', interp_zero (G := GG) (k := k)] at key
  erw [interp_rhoInvPos_of (G := GG) (k := k) i a mm hm a rfl rfl hc (b := a + -Vmn.α i) rfl hc] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  refine Eq.trans ?_ key
  congr 1

lemma G_rhoPos_5 (i : Fin n) {a p : Wt n} (h₁ : a + -Vmn.α i = p) (h₂ : p + Vmn.α i = a)
    (mm : ℕ) (hm : mm < (Vmn.pairing a i).toNat) (mm' : ℕ) (hm' : mm' < (Vmn.pairing a i).toNat) :
    (GG).ρInvPos i mm hm h₁ h₂ ≫ (GG).capDots i h₁ h₂ mm' = if mm = mm' then 𝟙 _ else 0 := by
  subst h₁
  have hc : TwoKM.act Vmn.α (.comp (.E i) (.F i)) a = a := h₂
  have key := interp_eq_of_rel (m := m) (Rel.rhoPos_5 (k := k) i a mm hm mm' hm') a a rfl rfl rfl
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl rfl hc rfl] at key
  erw [interp_capDots (G := GG) (k := k) i a mm' hc rfl, interp_rhoInvPos_of (G := GG) (k := k) i a mm hm a rfl rfl hc (b := a + -Vmn.α i)
    rfl hc, interp_delta (G := GG) (k := k)] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
  · rfl

lemma G_rhoNeg_1 (i : Fin n) {a p q : Wt n} (h₁ : a + -Vmn.α i = p) (h₂ : p + Vmn.α i = a)
    (h₃ : a + Vmn.α i = q) (h₄ : q + -Vmn.α i = a) (h0 : Vmn.pairing a i ≤ 0) :
    (GG).ρInv i h₃ h₄ h₁ h₂ ≫ (GG).sigma i i h₁ h₂ h₃ h₄ h₂ h₃ +
      ∑ mm : Fin (-Vmn.pairing a i).toNat, (GG).ρInvNeg i mm mm.2 h₃ h₄ ≫ (GG).cupDots i h₃ h₄ mm =
        𝟙 _ := by
  subst h₁ h₃
  have h : TwoKM.act Vmn.α (.comp (.F i) (.E i)) a = a := h₄
  have hm : TwoKM.act Vmn.α (.comp (.E i) (.F i)) a = a := h₂
  have key := interp_eq_of_rel (m := m) (Rel.rhoNeg_1 (k := k) i a h0) a a rfl h h
  erw [interp_add (G := GG) (k := k), interp_vcomp_of (G := GG) (k := k) _ _ a a rfl h hm h, interp_sigma (G := GG) (k := k) i i a a hm h,
    interp_finSum (G := GG) (k := k), interp_id (G := GG) (k := k)] at key
  erw [interp_rhoInv_of (G := GG) (k := k) i a a a rfl h hm (b := a + Vmn.α i) (b' := a + -Vmn.α i) rfl h
    rfl hm] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  have hs : ∀ m' : Fin (-Vmn.pairing a i).toNat,
      (GG).interp k ((Pre.rhoInvNeg i a m' m'.2).vcomp (.cupDots i a m')) a a rfl h h =
        (GG).ρInvNeg i m' m'.2 rfl h ≫ (GG).cupDots i rfl h m' := by
    intro m'
    erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl h rfl h]
    erw [interp_cupDots (G := GG) (k := k) i a m' rfl h]
    erw [interp_rhoInvNeg_of (G := GG) (k := k) i a m' m'.2 a rfl h rfl (b := a + Vmn.α i) rfl h]
    simp only [idCompDefeq, eqToHomDefeq]
    rfl
  erw [Finset.sum_congr rfl (fun m' _ => hs m')] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
  · rfl

lemma G_rhoNeg_2 (i : Fin n) {a p q : Wt n} (h₁ : a + -Vmn.α i = p) (h₂ : p + Vmn.α i = a)
    (h₃ : a + Vmn.α i = q) (h₄ : q + -Vmn.α i = a) (h0 : Vmn.pairing a i ≤ 0) :
    (GG).sigma i i h₁ h₂ h₃ h₄ h₂ h₃ ≫ (GG).ρInv i h₃ h₄ h₁ h₂ = 𝟙 _ := by
  subst h₁ h₃
  have h : TwoKM.act Vmn.α (.comp (.E i) (.F i)) a = a := h₂
  have hm : TwoKM.act Vmn.α (.comp (.F i) (.E i)) a = a := h₄
  have key := interp_eq_of_rel (m := m) (Rel.rhoNeg_2 (k := k) i a h0) a a rfl h h
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl h hm h, interp_sigma (G := GG) (k := k) i i a a h hm, interp_id (G := GG) (k := k)] at key
  erw [interp_rhoInv_of (G := GG) (k := k) i a a a rfl hm h (b := a + Vmn.α i) (b' := a + -Vmn.α i) rfl hm
    rfl h] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
  · rfl

lemma G_rhoNeg_3 (i : Fin n) {a p q : Wt n} (h₁ : a + -Vmn.α i = p) (h₂ : p + Vmn.α i = a)
    (h₃ : a + Vmn.α i = q) (h₄ : q + -Vmn.α i = a) (mm : ℕ) (hm : mm < (-Vmn.pairing a i).toNat) :
    (GG).sigma i i h₁ h₂ h₃ h₄ h₂ h₃ ≫ (GG).ρInvNeg i mm hm h₃ h₄ = 0 := by
  subst h₁ h₃
  have h : TwoKM.act Vmn.α (.comp (.E i) (.F i)) a = a := h₂
  have hc : TwoKM.act Vmn.α (.comp (.F i) (.E i)) a = a := h₄
  have key := interp_eq_of_rel (m := m) (Rel.rhoNeg_3 (k := k) i a mm hm) a a rfl h rfl
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl h hc rfl, interp_sigma (G := GG) (k := k) i i a a h hc, interp_zero (G := GG) (k := k)] at key
  erw [interp_rhoInvNeg_of (G := GG) (k := k) i a mm hm a rfl hc rfl (b := a + Vmn.α i) rfl hc] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  refine Eq.trans ?_ key
  congr 1

lemma G_rhoNeg_4 (i : Fin n) {a p q : Wt n} (h₁ : a + -Vmn.α i = p) (h₂ : p + Vmn.α i = a)
    (h₃ : a + Vmn.α i = q) (h₄ : q + -Vmn.α i = a) (mm : ℕ) (hm : mm < (-Vmn.pairing a i).toNat) :
    (GG).cupDots i h₃ h₄ mm ≫ (GG).ρInv i h₃ h₄ h₁ h₂ = 0 := by
  subst h₁ h₃
  have hc : TwoKM.act Vmn.α (.comp (.F i) (.E i)) a = a := h₄
  have h' : TwoKM.act Vmn.α (.comp (.E i) (.F i)) a = a := h₂
  have key := interp_eq_of_rel (m := m) (Rel.rhoNeg_4 (k := k) i a mm hm) a a rfl rfl h'
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl rfl hc h', interp_zero (G := GG) (k := k)] at key
  erw [interp_cupDots (G := GG) (k := k) i a mm rfl hc, interp_rhoInv_of (G := GG) (k := k) i a a a rfl hc h' (b := a + Vmn.α i)
    (b' := a + -Vmn.α i) rfl hc rfl h'] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  refine Eq.trans ?_ key
  congr 1

lemma G_rhoNeg_5 (i : Fin n) {a q : Wt n} (h₃ : a + Vmn.α i = q) (h₄ : q + -Vmn.α i = a)
    (mm : ℕ) (hm : mm < (-Vmn.pairing a i).toNat) (mm' : ℕ) (hm' : mm' < (-Vmn.pairing a i).toNat) :
    (GG).cupDots i h₃ h₄ mm ≫ (GG).ρInvNeg i mm' hm' h₃ h₄ = if mm = mm' then 𝟙 _ else 0 := by
  subst h₃
  have hc : TwoKM.act Vmn.α (.comp (.F i) (.E i)) a = a := h₄
  have key := interp_eq_of_rel (m := m) (Rel.rhoNeg_5 (k := k) i a mm hm mm' hm') a a rfl rfl rfl
  erw [interp_vcomp_of (G := GG) (k := k) _ _ a a rfl rfl hc rfl] at key
  erw [interp_cupDots (G := GG) (k := k) i a mm rfl hc, interp_rhoInvNeg_of (G := GG) (k := k) i a mm' hm' a rfl hc rfl (b := a + Vmn.α i)
    rfl hc, interp_delta (G := GG) (k := k)] at key
  simp only [idCompDefeq, eqToHomDefeq] at key
  refine Eq.trans ?_ (key.trans ?_)
  · congr 1
  · rfl

/-! ### All relations -/

/-- **The bimodule maps of §5.2 satisfy all the relations of Definition 4.1.** -/
theorem G_isKL : (G k n m).IsKL where
  dot_cross_left := G_dot_cross_left
  dot_cross_left_self := G_dot_cross_left_self
  dot_cross_right := G_dot_cross_right
  dot_cross_right_self := G_dot_cross_right_self
  cross_sq_self := G_cross_sq_self
  cross_sq_succ := G_cross_sq_succ
  cross_sq_pred := G_cross_sq_pred
  cross_sq_far := G_cross_sq_far
  braid_succ := G_braid_succ
  braid_pred := G_braid_pred
  braid_zero := G_braid_zero
  zigzagE := G_zigzagE
  zigzagF := G_zigzagF
  sigma_hom_inv := G_sigma_hom_inv
  sigma_inv_hom := G_sigma_inv_hom
  rhoPos_1 := G_rhoPos_1
  rhoPos_2 := G_rhoPos_2
  rhoPos_3 := G_rhoPos_3
  rhoPos_4 := G_rhoPos_4
  rhoPos_5 := G_rhoPos_5
  rhoNeg_1 := G_rhoNeg_1
  rhoNeg_2 := G_rhoNeg_2
  rhoNeg_3 := G_rhoNeg_3
  rhoNeg_4 := G_rhoNeg_4
  rhoNeg_5 := G_rhoNeg_5

end Thm52

end CatSW

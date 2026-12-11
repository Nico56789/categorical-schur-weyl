/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.LiftBicat3

/-!
# The universal property of `𝒜_{n+1}`, part 4: the relations of Definition 4.1

For Khovanov–Lauda data `G` satisfying `G.IsKL` (the relations of Definition 4.1 written in `𝔅`),
the interpretation `KLData.interp` respects the non-structural relations of `TwoKM.Rel`: one lemma
per constructor.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CatSW

open CategoryTheory Bicategory

universe w u w₁ v₁ u₁

namespace TwoKM

namespace KLData

open LiftBicatSimp

variable {n : ℕ} {Λ : Type u} [AddCommGroup Λ] {α : Fin n → Λ} {pairing : Λ → Fin n → ℤ}
  {B : Type u₁} [Bicategory.{w₁, v₁} B] {G : KLData α pairing B}
  {k : Type w} [CommRing k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [LinearBicategory k B]

@[simp] lemma interp_sub {a : Λ} {W W' : Word (Fin n)} (p q : Pre k α pairing a W W') (a' b : Λ)
    (ha : a = a') (h : act α W a' = b) (h' : act α W' a' = b) :
    G.interp k (p.sub q) a' b ha h h' = G.interp k p a' b ha h h' - G.interp k q a' b ha h h' := by
  simp [Pre.sub, interp, sub_eq_add_neg]

/-! ### Adjunction relations -/

lemma h_zigzagE (hG : G.IsKL) (i : Fin n) (a b : Λ) (hb : a + α i = b) :
    Holds G k (Pre.zigzagE i a b hb) (.id a (.E i)) := by
  intro a' c ha h h'
  subst ha
  have e : b = c := hb.symm.trans h
  subst e
  have e1 : b + -α i = a := by rw [← hb]; abel
  unfold Pre.zigzagE
  simp (disch := wt_with [hb.symm]) only [interp_vcomp_of]
  erw [interp_leftUnitorInv,
    interp_whiskerRight_of (.E i) (.cup i a) a b rfl _ _ a rfl (by wt_with [hb.symm]) hb]
  erw [interp_cup_of i a a rfl _ _ hb e1]
  erw [interp_assoc_of a (.E i) (.F i) (.E i) a b rfl _ _ b a hb e1 hb]
  erw [interp_whiskerLeft_of (.E i) hb (.cap i b) a b rfl _ _ b hb rfl (by wt_with [hb.symm]) rfl]
  erw [interp_cap_of i b b rfl _ _ e1 hb]
  erw [interp_rightUnitor_of a (.E i) a b rfl _ _ rfl]
  norm_eq
  exact hG.zigzagE i hb e1

lemma h_zigzagF (hG : G.IsKL) (i : Fin n) (a b : Λ) (hb : a + -α i = b) :
    Holds G k (Pre.zigzagF i a b hb) (.id a (.F i)) := by
  intro a' c ha h h'
  subst ha
  have e : b = c := hb.symm.trans h
  subst e
  have e2 : b + α i = a := by rw [← hb]; abel
  unfold Pre.zigzagF
  simp (disch := wt_with [hb.symm]) only [interp_vcomp_of]
  erw [interp_rightUnitorInv_of a (.F i) a b rfl _ _]
  erw [interp_whiskerLeft_of (.F i) hb (.cup i b) a b rfl _ _ b hb rfl rfl (by wt_with [hb.symm])]
  erw [interp_cup_of i b b rfl _ _ e2 hb]
  erw [interp_assocInv_of a (.F i) (.E i) (.F i) a b rfl _ _ b a hb e2 hb]
  erw [interp_whiskerRight_of (.F i) (.cap i a) a b rfl _ _ a (by wt_with [hb.symm]) rfl hb]
  erw [interp_cap_of i a a rfl _ _ hb e2]
  erw [interp_leftUnitor]
  norm_eq
  exact hG.zigzagF i hb e2

/-! ### Quiver Hecke relations -/

section QH

variable (hG : G.IsKL)
include hG

lemma h_dot_cross_left (i j : Fin n) (hij : i ≠ j) (a : Λ) :
    Holds G k (.sub ((Pre.xL i j a).vcomp (.cross i j a)) ((Pre.cross i j a).vcomp (.xR j i a)))
      (.zero a _ _) := by
  intro a' c ha h h'
  subst ha
  rw [interp_sub, interp_vcomp_of (Pre.xL i j a) (Pre.cross i j a) a c rfl h h h',
    interp_vcomp_of (Pre.cross i j a) (Pre.xR j i a) a c rfl h h' h']
  simp only [Pre.xL, Pre.xR, interp, idCompDefeq]
  exact hG.dot_cross_left i j hij rfl h rfl h'

lemma h_dot_cross_left_self (i : Fin n) (a : Λ) :
    Holds G k (.sub ((Pre.xL i i a).vcomp (.cross i i a)) ((Pre.cross i i a).vcomp (.xR i i a)))
      (.id a _) := by
  intro a' c ha h h'
  subst ha
  rw [interp_sub, interp_vcomp_of (Pre.xL i i a) (Pre.cross i i a) a c rfl h h h',
    interp_vcomp_of (Pre.cross i i a) (Pre.xR i i a) a c rfl h h' h']
  simp only [Pre.xL, Pre.xR, interp, idCompDefeq]
  exact hG.dot_cross_left_self i rfl h

lemma h_dot_cross_right (i j : Fin n) (hij : i ≠ j) (a : Λ) :
    Holds G k (.sub ((Pre.cross i j a).vcomp (.xL j i a)) ((Pre.xR i j a).vcomp (.cross i j a)))
      (.zero a _ _) := by
  intro a' c ha h h'
  subst ha
  rw [interp_sub, interp_vcomp_of (Pre.cross i j a) (Pre.xL j i a) a c rfl h h' h',
    interp_vcomp_of (Pre.xR i j a) (Pre.cross i j a) a c rfl h h h']
  simp only [Pre.xL, Pre.xR, interp, idCompDefeq]
  exact hG.dot_cross_right i j hij rfl h rfl h'

lemma h_dot_cross_right_self (i : Fin n) (a : Λ) :
    Holds G k (.sub ((Pre.cross i i a).vcomp (.xL i i a)) ((Pre.xR i i a).vcomp (.cross i i a)))
      (.id a _) := by
  intro a' c ha h h'
  subst ha
  rw [interp_sub, interp_vcomp_of (Pre.cross i i a) (Pre.xL i i a) a c rfl h h' h',
    interp_vcomp_of (Pre.xR i i a) (Pre.cross i i a) a c rfl h h h']
  simp only [Pre.xL, Pre.xR, interp, idCompDefeq]
  exact hG.dot_cross_right_self i rfl h

lemma h_cross_sq_self (i : Fin n) (a : Λ) :
    Holds G k ((Pre.cross i i a).vcomp (.cross i i a)) (.zero a _ _) := by
  intro a' c ha h h'
  subst ha
  rw [interp_vcomp_of (Pre.cross i i a) (Pre.cross i i a) a c rfl h h h']
  simp only [interp]
  exact hG.cross_sq_self i rfl h

lemma h_cross_sq_succ (i j : Fin n) (hh : j.val = i.val + 1) (a : Λ) :
    Holds G k ((Pre.cross i j a).vcomp (.cross j i a)) (.sub (.xL i j a) (.xR i j a)) := by
  intro a' c ha h h'
  subst ha
  have m : act α (.comp (.E j) (.E i)) a = c := by
    rw [← h]; exact add_right_comm _ _ _
  rw [interp_sub, interp_vcomp_of (Pre.cross i j a) (Pre.cross j i a) a c rfl h m h']
  simp only [Pre.xL, Pre.xR, interp, idCompDefeq]
  exact hG.cross_sq_succ i j hh rfl h rfl m

lemma h_cross_sq_pred (i j : Fin n) (hh : i.val = j.val + 1) (a : Λ) :
    Holds G k ((Pre.cross i j a).vcomp (.cross j i a)) (.sub (.xR i j a) (.xL i j a)) := by
  intro a' c ha h h'
  subst ha
  have m : act α (.comp (.E j) (.E i)) a = c := by
    rw [← h]; exact add_right_comm _ _ _
  rw [interp_sub, interp_vcomp_of (Pre.cross i j a) (Pre.cross j i a) a c rfl h m h']
  simp only [Pre.xL, Pre.xR, interp, idCompDefeq]
  exact hG.cross_sq_pred i j hh rfl h rfl m

lemma h_cross_sq_far (i j : Fin n) (hh : i.val + 1 < j.val ∨ j.val + 1 < i.val) (a : Λ) :
    Holds G k ((Pre.cross i j a).vcomp (.cross j i a)) (.id a _) := by
  intro a' c ha h h'
  subst ha
  have m : act α (.comp (.E j) (.E i)) a = c := by
    rw [← h]; exact add_right_comm _ _ _
  rw [interp_vcomp_of (Pre.cross i j a) (Pre.cross j i a) a c rfl h m h']
  simp only [interp]
  exact hG.cross_sq_far i j hh rfl h rfl m

end QH

/-! ### The braid relation -/

/-- Discharge an equation of weights using the hypotheses `ts` (oriented `var = expr`, used to
rewrite the goal from right to left). -/
syntax "wt" "[" Lean.Parser.Tactic.rwRule,* "]" : tactic

macro_rules
  | `(tactic| wt [$ts,*]) => `(tactic| first
    | rfl
    | (simp only [act_comp, act_E, act_F, act_one]; abel1)
    | (simp only [act_comp, act_E, act_F, act_one] at *; rw [$ts,*] <;> abel1))

section Braid

lemma interp_braidL (i j l : Fin n) (a d : Λ)
    (h : act α (.comp (.comp (.E i) (.E j)) (.E l)) a = d)
    (h' : act α (.comp (.comp (.E l) (.E j)) (.E i)) a = d) :
    G.interp k (Pre.braidL i j l a) a d rfl h h' =
      G.braidL i j l (a := a) (p := a + α l) (q := a + α l + α j) (d := d) (t := a + α l + α i)
        (r := a + α i) (s := a + α i + α j) rfl rfl h rfl (by wt [← h]) rfl (by wt []) rfl
        (by wt [← h']) := by
  have m₁ : act α (.comp (.comp (.E j) (.E i)) (.E l)) a = d := by wt [← h]
  unfold Pre.braidL
  simp (disch := wt [← h]) only [interp_vcomp_of]
  erw [interp_whiskerLeft_of (.E l) rfl (.cross i j (a + α l)) a d rfl h m₁ (a + α l) rfl rfl h m₁]
  erw [interp_cross_of i j (a + α l) (a + α l) d rfl h m₁ (b := a + α l + α j)
      (b' := a + α l + α i) rfl h rfl (by wt [← h])]
  erw [interp_assocInv_of a (.E l) (.E i) (.E j) a d rfl m₁ m₁ (a + α l) (a + α l + α i) rfl rfl
      (by wt [← h])]
  erw [interp_whiskerRight_of (.E j) (.cross i l a) a d rfl m₁ (by wt [← h]) (a + α l + α i) rfl
      (by wt []) (by wt [← h])]
  erw [interp_cross_of i l a a (a + α l + α i) rfl rfl (by wt []) (b := a + α l) (b' := a + α i)
      rfl rfl rfl (by wt [])]
  erw [interp_assoc_of a (.E i) (.E l) (.E j) a d rfl (by wt [← h]) (by wt [← h]) (a + α i)
      (a + α l + α i) rfl (by wt []) (by wt [← h])]
  erw [interp_whiskerLeft_of (.E i) rfl (.cross j l (a + α i)) a d rfl (by wt [← h]) h' (a + α i)
      rfl rfl (by wt [← h]) h']
  erw [interp_cross_of j l (a + α i) (a + α i) d rfl (by wt [← h]) h' (b := a + α l + α i)
      (b' := a + α i + α j) (by wt []) (by wt [← h]) rfl (by wt [← h'])]
  unfold KLData.braidL
  norm_eq

lemma interp_braidR (i j l : Fin n) (a d : Λ)
    (h : act α (.comp (.comp (.E i) (.E j)) (.E l)) a = d)
    (h' : act α (.comp (.comp (.E l) (.E j)) (.E i)) a = d) :
    G.interp k (Pre.braidR i j l a) a d rfl h h' =
      G.braidR i j l (a := a) (p := a + α l) (q := a + α l + α j) (d := d) (r := a + α i)
        (s := a + α i + α j) (u := a + α j) rfl rfl h rfl (by wt []) (by wt []) rfl rfl
        h' := by
  unfold Pre.braidR
  simp (disch := wt [← h]) only [interp_vcomp_of]
  erw [interp_assocInv_of a (.E l) (.E j) (.E i) a d rfl h h (a + α l) (a + α l + α j) rfl rfl h]
  erw [interp_whiskerRight_of (.E i) (.cross j l a) a d rfl h (by wt [← h]) (a + α l + α j)
      rfl (by wt []) h]
  erw [interp_cross_of j l a a (a + α l + α j) rfl rfl (by wt []) (b := a + α l)
      (b' := a + α j) rfl rfl rfl (by wt [])]
  erw [interp_assoc_of a (.E j) (.E l) (.E i) a d rfl (by wt [← h]) (by wt [← h]) (a + α j)
      (a + α l + α j) rfl (by wt []) h]
  erw [interp_whiskerLeft_of (.E j) rfl (.cross i l (a + α j)) a d rfl (by wt [← h])
      (by wt [← h]) (a + α j) rfl rfl (by wt [← h]) (by wt [← h])]
  erw [interp_cross_of i l (a + α j) (a + α j) d rfl (by wt [← h]) (by wt [← h])
      (b := a + α l + α j) (b' := a + α i + α j) (by wt []) h (by wt []) h']
  erw [interp_assocInv_of a (.E j) (.E i) (.E l) a d rfl (by wt [← h]) (by wt [← h]) (a + α j)
      (a + α i + α j) rfl (by wt []) h']
  erw [interp_whiskerRight_of (.E l) (.cross i j a) a d rfl (by wt [← h]) (by wt [← h])
      (a + α i + α j) (by wt []) rfl h']
  erw [interp_cross_of i j a a (a + α i + α j) rfl (by wt []) rfl (b := a + α j)
      (b' := a + α i) rfl (by wt []) rfl rfl]
  erw [interp_assoc_of a (.E i) (.E j) (.E l) a d rfl (by wt [← h]) h' (a + α i)
      (a + α i + α j) rfl rfl h']
  unfold KLData.braidR
  norm_eq

lemma h_braid_succ (hG : G.IsKL) (i j : Fin n) (hh : j.val = i.val + 1) (a : Λ) :
    Holds G k (.sub (.braidL i j i a) (.braidR i j i a)) (.id a _) := by
  intro a' d ha h h'
  subst ha
  rw [interp_sub, interp_braidL, interp_braidR]
  exact hG.braid_succ i j hh rfl rfl h rfl (by wt [← h]) rfl (by wt [])

lemma h_braid_pred (hG : G.IsKL) (i j : Fin n) (hh : i.val = j.val + 1) (a : Λ) :
    Holds G k (.sub (.braidL i j i a) (.braidR i j i a)) (.smul (-1) (.id a _)) := by
  intro a' d ha h h'
  subst ha
  rw [interp_sub, interp_braidL, interp_braidR, interp_smul, interp_id, neg_one_smul]
  exact hG.braid_pred i j hh rfl rfl h rfl (by wt [← h]) rfl (by wt [])

lemma h_braid_zero (hG : G.IsKL) (i j l : Fin n)
    (hh : ¬ (i = l ∧ (j.val = i.val + 1 ∨ i.val = j.val + 1))) (a : Λ) :
    Holds G k (.sub (.braidL i j l a) (.braidR i j l a)) (.zero a _ _) := by
  intro a' d ha h h'
  subst ha
  rw [interp_sub, interp_braidL, interp_braidR]
  exact hG.braid_zero i j l hh rfl rfl h rfl (by wt [← h]) rfl (by wt []) rfl (by wt [← h']) rfl
    (by wt []) (by wt [])

end Braid

/-! ### The inversion relations -/

section Inversion

lemma interp_sigma (i j : Fin n) (a c : Λ) (h : act α (.comp (.E j) (.F i)) a = c)
    (h' : act α (.comp (.F i) (.E j)) a = c) :
    G.interp k (Pre.sigma i j a) a c rfl h h' =
      G.sigma i j (a := a) (p := a + -α i) (c := c) (q := a + α j) rfl h (by wt [← h])
        h' (by wt []) rfl := by
  have hq : c + α i = a + α j := by wt [← h]
  have hq' : a + α j + -α i = c := h'
  have hb₀ : a + (α j + -α i) = c := by rw [← h]; simp only [act_comp, act_E, act_F]; abel
  have hc : c + α i + -α i = c := by abel
  unfold Pre.sigma
  simp (disch := wt [← h]) only [interp_vcomp_of]
  erw [interp_rightUnitorInv_of a (.comp (.E j) (.F i)) a c rfl h _]
  erw [interp_whiskerLeft_of (.comp (.E j) (.F i)) rfl (.cup i (a + (α j + -α i))) a c rfl _ _ c h
    hb₀ rfl hc]
  erw [interp_cup_of i _ c hb₀ _ _ (b := a + α j) hq hq']
  erw [interp_assocInv_of a (.comp (.E j) (.F i)) (.E i) (.F i) a c rfl _ _ c (a + α j) h hq hq']
  erw [interp_whiskerRight_of (.F i) (.assoc a (.F i) (.E j) (.E i)) a c rfl _ _ (a + α j)
    (by wt [← h]) (by wt [← h]) hq']
  erw [interp_assoc_of a (.F i) (.E j) (.E i) a (a + α j) rfl _ _ (a + -α i) c rfl h hq]
  erw [interp_whiskerRight_of (.F i) (.whiskerLeft (.F i) rfl (.cross i j (a + -α i))) a c rfl _ _
    (a + α j) (by wt [← h]) (by wt [← h]) hq']
  erw [interp_whiskerLeft_of (.F i) rfl (.cross i j (a + -α i)) a (a + α j) rfl _ _ (a + -α i) rfl
    rfl (by wt [← h]) (by wt [])]
  erw [interp_cross_of i j (a + -α i) (a + -α i) (a + α j) rfl _ _ (b := c) (b' := a) h hq
    (by wt []) rfl]
  erw [interp_whiskerRight_of (.F i) (.assocInv a (.F i) (.E i) (.E j)) a c rfl _ _
    (a + α j) (by wt []) (by wt []) hq']
  erw [interp_assocInv_of a (.F i) (.E i) (.E j) a (a + α j) rfl _ _ (a + -α i) a rfl
    (by wt []) rfl]
  erw [interp_whiskerRight_of (.F i) (.whiskerRight (.E j) (.cap i a)) a c rfl _ _
    (a + α j) (by wt []) (by wt []) hq']
  erw [interp_whiskerRight_of (.E j) (.cap i a) a (a + α j) rfl _ _ a (by wt []) rfl rfl]
  erw [interp_cap_of i a a rfl _ _ (b := a + -α i) rfl (by wt [])]
  erw [interp_whiskerRight_of (.F i) (.leftUnitor a (.E j)) a c rfl _ _
    (a + α j) (by wt []) (by wt []) hq']
  erw [interp_leftUnitor]
  unfold KLData.sigma
  norm_eq

lemma interp_capDots (i : Fin n) (a : Λ) (m : ℕ) (h : act α (.comp (.E i) (.F i)) a = a)
    (h' : act α .one a = a) :
    G.interp k (Pre.capDots i a m : Pre k α pairing a _ _) a a rfl h h' = G.capDots i rfl h m := by
  induction m with
  | zero =>
      erw [interp_cap_of i a a rfl h h' (b := a + -α i) rfl h]
      simp only [idCompDefeq, eqToHomDefeq]
      rfl
  | succ m ih =>
      simp only [Pre.capDots]
      rw [interp_vcomp_of _ _ a a rfl h h h', ih]
      rfl

lemma interp_cupDots (i : Fin n) (a : Λ) (m : ℕ) (h : act α .one a = a)
    (h' : act α (.comp (.F i) (.E i)) a = a) :
    G.interp k (Pre.cupDots i a m : Pre k α pairing a _ _) a a rfl h h' = G.cupDots i rfl h' m := by
  induction m with
  | zero =>
      erw [interp_cup_of i a a rfl h h' (b := a + α i) rfl h']
      simp only [idCompDefeq, eqToHomDefeq]
      rfl
  | succ m ih =>
      simp only [Pre.cupDots]
      rw [interp_vcomp_of _ _ a a rfl h h' h', ih]
      simp only [interp, idCompDefeq]
      rfl

lemma interp_finSum {a : Λ} {W W' : Word (Fin n)} (c : ℕ) (f : Fin c → Pre k α pairing a W W')
    (a' b : Λ) (ha : a = a') (h : act α W a' = b) (h' : act α W' a' = b) :
    G.interp k (Pre.finSum c f) a' b ha h h' = ∑ m : Fin c, G.interp k (f m) a' b ha h h' := by
  induction c with
  | zero => simp [Pre.finSum]
  | succ c ih => simp [Pre.finSum, ih, Fin.sum_univ_castSucc]

lemma interp_delta (a : Λ) (m m' : ℕ) (h h' : act α .one a = a) :
    G.interp k (Pre.delta a m m' : Pre k α pairing a _ _) a a rfl h h' =
      if m = m' then 𝟙 _ else 0 := by
  unfold Pre.delta; split_ifs <;> rfl

variable (hG : G.IsKL)
include hG

lemma h_sigma_hom_inv (i j : Fin n) (hij : i ≠ j) (a : Λ) :
    Holds G k ((Pre.sigma i j a).vcomp (.sigmaInv i j hij a)) (.id a _) := by
  intro a' c ha h h'
  subst ha
  have m : act α (.comp (.F i) (.E j)) a = c := by wt [← h]
  rw [interp_vcomp_of _ _ a c rfl h m h', interp_sigma]
  erw [interp_sigmaInv_of i j hij a a c rfl m h' (b := a + α j) (b' := a + -α i) rfl m rfl h]
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.sigma_hom_inv i j hij rfl h _ m _ rfl

lemma h_sigma_inv_hom (i j : Fin n) (hij : i ≠ j) (a : Λ) :
    Holds G k ((Pre.sigmaInv i j hij a).vcomp (.sigma i j a)) (.id a _) := by
  intro a' c ha h h'
  subst ha
  have m : act α (.comp (.E j) (.F i)) a = c := by wt [← h]
  rw [interp_vcomp_of _ _ a c rfl h m h', interp_sigma]
  erw [interp_sigmaInv_of i j hij a a c rfl h m (b := a + α j) (b' := a + -α i) rfl h rfl m]
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.sigma_inv_hom i j hij rfl m _ h _ rfl

lemma h_rhoPos_1 (i : Fin n) (a : Λ) (h0 : 0 ≤ pairing a i) :
    Holds G k (.add ((Pre.sigma i i a).vcomp (.rhoInv i a))
      (.finSum _ fun m => (Pre.capDots i a m).vcomp (.rhoInvPos i a m m.2))) (.id a _) := by
  intro a' c ha h h'
  subst ha
  have e : a = c := by rw [← h]; simp only [act_comp, act_E, act_F]; abel
  subst e
  have m : act α (.comp (.F i) (.E i)) a = a := by wt []
  rw [interp_add, interp_vcomp_of _ _ a a rfl h m h', interp_sigma, interp_finSum]
  erw [interp_rhoInv_of i a a a rfl m h' (b := a + α i) (b' := a + -α i) rfl m rfl h]
  simp only [idCompDefeq, eqToHomDefeq]
  have hs : ∀ m' : Fin (pairing a i).toNat,
      G.interp k ((Pre.capDots i a m').vcomp (.rhoInvPos i a m' m'.2)) a a rfl h h' =
        G.capDots i rfl h m' ≫ G.ρInvPos i m' m'.2 rfl h := by
    intro m'
    rw [interp_vcomp_of _ _ a a rfl h rfl h']
    erw [interp_capDots]
    erw [interp_rhoInvPos_of i a m' m'.2 a rfl rfl h' (b := a + -α i) rfl h]
    simp only [idCompDefeq, eqToHomDefeq]
    rfl
  rw [Finset.sum_congr rfl (fun m' _ => hs m')]
  exact hG.rhoPos_1 i rfl h rfl m h0

lemma h_rhoPos_2 (i : Fin n) (a : Λ) (h0 : 0 ≤ pairing a i) :
    Holds G k ((Pre.rhoInv i a).vcomp (.sigma i i a)) (.id a _) := by
  intro a' c ha h h'
  subst ha
  have e : a = c := by rw [← h]; simp only [act_comp, act_E, act_F]; abel
  subst e
  have m : act α (.comp (.E i) (.F i)) a = a := by wt []
  rw [interp_vcomp_of _ _ a a rfl h m h', interp_sigma]
  erw [interp_rhoInv_of i a a a rfl h m (b := a + α i) (b' := a + -α i) rfl h rfl m]
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.rhoPos_2 i rfl m rfl h h0

lemma h_rhoPos_3 (i : Fin n) (a : Λ) (mm : ℕ) (hm : mm < (pairing a i).toNat) :
    Holds G k ((Pre.rhoInv i a).vcomp (.capDots i a mm)) (.zero a _ _) := by
  intro a' c ha h h'
  subst ha
  have e : a = c := h'
  subst e
  have m : act α (.comp (.E i) (.F i)) a = a := by wt []
  rw [interp_vcomp_of _ _ a a rfl h m h']
  erw [interp_capDots, interp_rhoInv_of i a a a rfl h m (b := a + α i) (b' := a + -α i) rfl h rfl m]
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.rhoPos_3 i rfl m rfl h mm hm

lemma h_rhoPos_4 (i : Fin n) (a : Λ) (mm : ℕ) (hm : mm < (pairing a i).toNat) :
    Holds G k ((Pre.rhoInvPos i a mm hm).vcomp (.sigma i i a)) (.zero a _ _) := by
  intro a' c ha h h'
  subst ha
  have e : a = c := h
  subst e
  have m : act α (.comp (.E i) (.F i)) a = a := by wt []
  rw [interp_vcomp_of _ _ a a rfl h m h', interp_sigma]
  erw [interp_rhoInvPos_of i a mm hm a rfl h m (b := a + -α i) rfl m]
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.rhoPos_4 i rfl m rfl h' mm hm

lemma h_rhoPos_5 (i : Fin n) (a : Λ) (mm : ℕ) (hm : mm < (pairing a i).toNat) (mm' : ℕ)
    (hm' : mm' < (pairing a i).toNat) :
    Holds G k ((Pre.rhoInvPos i a mm hm).vcomp (.capDots i a mm')) (.delta a mm mm') := by
  intro a' c ha h h'
  subst ha
  have e : a = c := h
  subst e
  have m : act α (.comp (.E i) (.F i)) a = a := by wt []
  rw [interp_vcomp_of _ _ a a rfl h m h']
  erw [interp_capDots, interp_rhoInvPos_of i a mm hm a rfl h m (b := a + -α i) rfl m,
    interp_delta]
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.rhoPos_5 i rfl m mm hm mm' hm'

lemma h_rhoNeg_1 (i : Fin n) (a : Λ) (h0 : pairing a i ≤ 0) :
    Holds G k (.add ((Pre.rhoInv i a).vcomp (.sigma i i a))
      (.finSum _ fun m => (Pre.rhoInvNeg i a m m.2).vcomp (.cupDots i a m))) (.id a _) := by
  intro a' c ha h h'
  subst ha
  have e : a = c := by rw [← h]; simp only [act_comp, act_E, act_F]; abel
  subst e
  have m : act α (.comp (.E i) (.F i)) a = a := by wt []
  rw [interp_add, interp_vcomp_of _ _ a a rfl h m h', interp_sigma, interp_finSum]
  erw [interp_rhoInv_of i a a a rfl h m (b := a + α i) (b' := a + -α i) rfl h rfl m]
  simp only [idCompDefeq, eqToHomDefeq]
  have hs : ∀ m' : Fin (-pairing a i).toNat,
      G.interp k ((Pre.rhoInvNeg i a m' m'.2).vcomp (.cupDots i a m')) a a rfl h h' =
        G.ρInvNeg i m' m'.2 rfl h ≫ G.cupDots i rfl h m' := by
    intro m'
    rw [interp_vcomp_of _ _ a a rfl h rfl h']
    erw [interp_cupDots]
    erw [interp_rhoInvNeg_of i a m' m'.2 a rfl h rfl (b := a + α i) rfl h]
    simp only [idCompDefeq, eqToHomDefeq]
    rfl
  rw [Finset.sum_congr rfl (fun m' _ => hs m')]
  exact hG.rhoNeg_1 i rfl m rfl h h0

lemma h_rhoNeg_2 (i : Fin n) (a : Λ) (h0 : pairing a i ≤ 0) :
    Holds G k ((Pre.sigma i i a).vcomp (.rhoInv i a)) (.id a _) := by
  intro a' c ha h h'
  subst ha
  have e : a = c := by rw [← h]; simp only [act_comp, act_E, act_F]; abel
  subst e
  have m : act α (.comp (.F i) (.E i)) a = a := by wt []
  rw [interp_vcomp_of _ _ a a rfl h m h', interp_sigma]
  erw [interp_rhoInv_of i a a a rfl m h' (b := a + α i) (b' := a + -α i) rfl m rfl h]
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.rhoNeg_2 i rfl h rfl m h0

lemma h_rhoNeg_3 (i : Fin n) (a : Λ) (mm : ℕ) (hm : mm < (-pairing a i).toNat) :
    Holds G k ((Pre.sigma i i a).vcomp (.rhoInvNeg i a mm hm)) (.zero a _ _) := by
  intro a' c ha h h'
  subst ha
  have e : a = c := h'
  subst e
  have m : act α (.comp (.F i) (.E i)) a = a := by wt []
  rw [interp_vcomp_of _ _ a a rfl h m h', interp_sigma]
  erw [interp_rhoInvNeg_of i a mm hm a rfl m h' (b := a + α i) rfl m]
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.rhoNeg_3 i rfl h rfl m mm hm

lemma h_rhoNeg_4 (i : Fin n) (a : Λ) (mm : ℕ) (hm : mm < (-pairing a i).toNat) :
    Holds G k ((Pre.cupDots i a mm).vcomp (.rhoInv i a)) (.zero a _ _) := by
  intro a' c ha h h'
  subst ha
  have e : a = c := h
  subst e
  have m : act α (.comp (.F i) (.E i)) a = a := by wt []
  rw [interp_vcomp_of _ _ a a rfl h m h']
  erw [interp_cupDots, interp_rhoInv_of i a a a rfl m h' (b := a + α i) (b' := a + -α i) rfl m
    rfl h']
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.rhoNeg_4 i rfl h' rfl m mm hm

lemma h_rhoNeg_5 (i : Fin n) (a : Λ) (mm : ℕ) (hm : mm < (-pairing a i).toNat) (mm' : ℕ)
    (hm' : mm' < (-pairing a i).toNat) :
    Holds G k ((Pre.cupDots i a mm).vcomp (.rhoInvNeg i a mm' hm')) (.delta a mm mm') := by
  intro a' c ha h h'
  subst ha
  have e : a = c := h
  subst e
  have m : act α (.comp (.F i) (.E i)) a = a := by wt []
  rw [interp_vcomp_of _ _ a a rfl h m h']
  erw [interp_cupDots, interp_rhoInvNeg_of i a mm' hm' a rfl m h' (b := a + α i) rfl m,
    interp_delta]
  simp only [idCompDefeq, eqToHomDefeq]
  exact hG.rhoNeg_5 i rfl m mm hm mm' hm'

end Inversion





end KLData

end TwoKM

end CatSW

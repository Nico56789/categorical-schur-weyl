/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.LiftBicat2

/-!
# The universal property of `𝒜_{n+1}`, part 3: the structural relations

For Khovanov–Lauda data `G` in a `k`-linear bicategory `𝔅` (`[LinearBicategory k 𝔅]`), the
interpretation `KLData.interp` respects the structural relations of `TwoKM.Rel` (congruence, the
axioms of a bicategory, `k`-linearity): one lemma `h_<constructor>` per constructor, stating
`Holds G k lhs rhs` (equality of the interpretations at all weights).  Also: the tactics used in
these computations (`wt_with`, `norm_eq`, `cancel_ends`).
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

variable [LinearBicategory k B]

omit [∀ a b : B, Linear k (a ⟶ b)] [LinearBicategory k B] in
lemma whiskerLeft_zero' {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} [PreadditiveBicategory B] :
    f ◁ (0 : g ⟶ h) = 0 := by
  have := PreadditiveBicategory.whiskerLeft_add f (0 : g ⟶ h) 0
  simpa using this

omit [∀ a b : B, Linear k (a ⟶ b)] [LinearBicategory k B] in
lemma zero_whiskerRight' {a b c : B} {f g : a ⟶ b} (h : b ⟶ c) [PreadditiveBicategory B] :
    (0 : f ⟶ g) ▷ h = 0 := by
  have := PreadditiveBicategory.add_whiskerRight (0 : f ⟶ g) 0 h
  simpa using this

omit [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LinearBicategory k B] in
lemma dif_pos' {c : Prop} {_ : Decidable c} (hc : c) {β : Sort*} {t : c → β} {e : ¬c → β} :
    dite c t e = t hc := by simp [hc]

omit [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LinearBicategory k B] in
lemma dif_neg' {c : Prop} {_ : Decidable c} (hc : ¬c) {β : Sort*} {t : c → β} {e : ¬c → β} :
    dite c t e = e hc := by simp [hc]

/-- Discharge equalities of weights, rewriting with the given equations `var = expr`. -/
syntax "wt_with" "[" Lean.Parser.Tactic.rwRule,* "]" : tactic

macro_rules
  | `(tactic| wt_with [$ts,*]) => `(tactic| first
    | rfl
    | abel1
    | (simp only [act_comp, act_E, act_F, act_one]; abel1)
    | (simp only [act_comp, act_E, act_F, act_one]; rw [$ts,*]; abel1)
    | (simp only [act_comp, act_E, act_F, act_one]; rw [$ts,*]))

/-- Normalize: unfold the images of words, distribute whiskerings, collect `eqToHom`s. -/
macro "norm_eq" : tactic => `(tactic| (
  (try dsimp only [KLData.wordHom, act_comp, act_E, act_F, act_one, idOfEq_rfl, eqToHomProof,
    normWordHom, normIdOfEq, normE, normF, normX, normτ, normη, normε, normσInv, normρInv,
    normρInvPos, normρInvNeg, normInterp]);
  (try simp only [eqToHomProof, normWordHom, normIdOfEq, normE, normF, normX, normτ, normη, normε,
    normσInv, normρInv, normρInvPos, normρInvNeg, normInterp,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    idCompDefeq, eqToHomDefeq]);
  (repeat' (first
    | erw [Bicategory.comp_whiskerRight]
    | erw [Bicategory.whiskerLeft_comp]
    | erw [Bicategory.eqToHom_whiskerRight]
    | erw [Bicategory.whiskerLeft_eqToHom]
    | erw [eqToHom_trans]
    | erw [eqToHom_trans_assoc]));
  (try simp only [eqToHomProof, normWordHom, normIdOfEq, normE, normF, normX, normτ, normη, normε,
    normσInv, normρInv, normρInvPos, normρInvNeg, normInterp,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    idCompDefeq, eqToHomDefeq])))

/-- Cancel the `eqToHom`s at both ends of an equation. -/
macro "cancel_ends" : tactic => `(tactic| (
  (try simp only [← Category.assoc, cancel_mono]);
  (try simp only [Category.assoc, cancel_epi])))

/-! ### The structural relations (bicategory and linearity axioms) -/

/-- Discharger for the middle words of vertical composites. -/
macro "mid_tac" : tactic => `(tactic| first | assumption | wt_with [])

section Structural

variable (G k)

/-- The relation `r` holds after interpretation. -/
def Holds {a : Λ} {W W' : Word (Fin n)} (p q : Pre k α pairing a W W') : Prop :=
  ∀ (a' b : Λ) (ha : a = a') (h : act α W a' = b) (h' : act α W' a' = b),
    G.interp k p a' b ha h h' = G.interp k q a' b ha h h'

variable {G k}

lemma holds_of_eq {a : Λ} {W W' : Word (Fin n)} {p q : Pre k α pairing a W W'}
    (e : G.interp k p = G.interp k q) : Holds G k p q := by
  intro a' b ha h h'; rw [e]

lemma h_vcomp_right {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} (p : Pre k α pairing a W₁ W₂)
    {q q' : Pre k α pairing a W₂ W₃} (e : G.interp k q = G.interp k q') :
    G.interp k (p.vcomp q) = G.interp k (p.vcomp q') := by
  funext a' b ha h h'; simp only [interp, e]

lemma h_vcomp_left {a : Λ} {W₁ W₂ W₃ : Word (Fin n)} {p p' : Pre k α pairing a W₁ W₂}
    (q : Pre k α pairing a W₂ W₃) (e : G.interp k p = G.interp k p') :
    G.interp k (p.vcomp q) = G.interp k (p'.vcomp q) := by
  funext a' b ha h h'; simp only [interp, e]

lemma h_whiskerLeft_congr {a b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b)
    {W W' : Word (Fin n)} {p p' : Pre k α pairing b W W'} (e : G.interp k p = G.interp k p') :
    G.interp k (.whiskerLeft U hU p) = G.interp k (.whiskerLeft U hU p') := by
  funext a' c ha h h'; simp only [interp]; rw [e]

lemma h_whiskerRight_congr {a : Λ} (U : Word (Fin n)) {W W' : Word (Fin n)}
    {p p' : Pre k α pairing a W W'} (e : G.interp k p = G.interp k p') :
    G.interp k (.whiskerRight U p) = G.interp k (.whiskerRight U p') := by
  funext a' c ha h h'; simp only [interp, e]

lemma h_add_congr {a : Λ} {W W' : Word (Fin n)} {p p' q q' : Pre k α pairing a W W'}
    (e : G.interp k p = G.interp k p') (e' : G.interp k q = G.interp k q') :
    G.interp k (p.add q) = G.interp k (p'.add q') := by
  funext a' c ha h h'; simp only [interp, e, e']

lemma h_smul_congr {a : Λ} {W W' : Word (Fin n)} (c : k) {p p' : Pre k α pairing a W W'}
    (e : G.interp k p = G.interp k p') :
    G.interp k (p.smul c) = G.interp k (p'.smul c) := by
  funext a' b ha h h'; simp only [interp, e]

lemma h_id_comp {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') :
    Holds G k ((Pre.id a W).vcomp p) p := by
  intro a' b ha h h'
  rw [interp_vcomp_of _ _ _ _ _ _ h]; simp

lemma h_comp_id {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') :
    Holds G k (p.vcomp (.id a W')) p := by
  intro a' b ha h h'
  rw [interp_vcomp_of _ _ _ _ _ _ h']; simp

lemma h_assoc_comp {a : Λ} {W₁ W₂ W₃ W₄ : Word (Fin n)} (p : Pre k α pairing a W₁ W₂)
    (q : Pre k α pairing a W₂ W₃) (r : Pre k α pairing a W₃ W₄) :
    Holds G k ((p.vcomp q).vcomp r) (p.vcomp (q.vcomp r)) := by
  intro a' b ha h h'
  by_cases h₃ : act α W₃ a' = b
  · rw [interp_vcomp_of _ _ _ _ _ _ h₃]
    by_cases h₂ : act α W₂ a' = b
    · rw [interp_vcomp_of _ _ _ _ _ _ h₂, interp_vcomp_of _ _ _ _ _ _ h₂,
        interp_vcomp_of _ _ _ _ _ _ h₃, Category.assoc]
    · rw [interp_vcomp_of_not _ _ _ _ _ _ h₂, interp_vcomp_of_not _ _ _ _ _ _ h₂,
        Limits.zero_comp]
  · rw [interp_vcomp_of_not _ _ _ _ _ _ h₃]
    by_cases h₂ : act α W₂ a' = b
    · rw [interp_vcomp_of _ _ _ _ _ _ h₂, interp_vcomp_of_not _ _ _ _ _ _ h₃,
        Limits.comp_zero]
    · rw [interp_vcomp_of_not _ _ _ _ _ _ h₂]

lemma h_whiskerLeft_id {a b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b) (W : Word (Fin n)) :
    Holds G k (.whiskerLeft U hU (.id b W)) (.id a (.comp W U)) := by
  intro a' c ha h h'
  simp only [interp]
  exact whiskerLeft_id _ _

lemma h_whiskerLeft_comp {a b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b)
    {W₁ W₂ W₃ : Word (Fin n)} (p : Pre k α pairing b W₁ W₂) (q : Pre k α pairing b W₂ W₃) :
    Holds G k (.whiskerLeft U hU (p.vcomp q)) ((Pre.whiskerLeft U hU p).vcomp (.whiskerLeft U hU q)) := by
  intro a' c ha h h'
  by_cases h₂ : act α W₂ (act α U a') = c
  · rw [interp_vcomp_of (Pre.whiskerLeft U hU p) (Pre.whiskerLeft U hU q) a' c ha h h₂ h']
    simp only [interp]
    rw [dif_pos' h₂]
    exact whiskerLeft_comp _ _ _
  · rw [interp_vcomp_of_not (Pre.whiskerLeft U hU p) (Pre.whiskerLeft U hU q) a' c ha h h₂ h']
    simp only [interp]
    rw [dif_neg' h₂]
    exact whiskerLeft_zero' _

lemma h_id_whiskerLeft {a : Λ} (hh : a + Word.shift α .one = a) {W W' : Word (Fin n)}
    (p : Pre k α pairing a W W') :
    Holds G k (.whiskerLeft .one hh p) ((Pre.leftUnitor a W).vcomp (p.vcomp (.leftUnitorInv a W'))) := by
  intro a' c ha h h'
  rw [interp_vcomp_of (Pre.leftUnitor a W) (p.vcomp (Pre.leftUnitorInv a W')) a' c ha h h h',
    interp_vcomp_of p (Pre.leftUnitorInv a W') a' c ha h h' h']
  simp only [interp]
  exact id_whiskerLeft _

lemma h_comp_whiskerLeft {a b c : Λ} (f g : Word (Fin n)) (hf : a + f.shift α = b)
    (hg : b + g.shift α = c) (hfg : a + (Word.comp g f).shift α = c) {W W' : Word (Fin n)}
    (p : Pre k α pairing c W W') :
    Holds G k (.whiskerLeft (.comp g f) hfg p)
      ((Pre.assoc a f g W).vcomp ((Pre.whiskerLeft f hf (.whiskerLeft g hg p)).vcomp
        (.assocInv a f g W'))) := by
  intro a' d ha h h'
  rw [interp_vcomp_of (Pre.assoc a f g W) _ a' d ha h h h',
    interp_vcomp_of (Pre.whiskerLeft f hf (Pre.whiskerLeft g hg p)) (Pre.assocInv a f g W')
      a' d ha h h' h']
  simp only [interp]
  exact comp_whiskerLeft _ _ _

lemma h_id_whiskerRight {a : Λ} (U W : Word (Fin n)) :
    Holds G k (.whiskerRight U (.id a W) : Pre k α pairing a _ _) (.id a (.comp U W)) := by
  intro a' c ha h h'
  simp only [interp, idCompDefeq]
  exact id_whiskerRight _ _

lemma h_comp_whiskerRight {a : Λ} (U : Word (Fin n)) {W₁ W₂ W₃ : Word (Fin n)}
    (p : Pre k α pairing a W₁ W₂) (q : Pre k α pairing a W₂ W₃) :
    Holds G k (.whiskerRight U (p.vcomp q)) ((Pre.whiskerRight U p).vcomp (.whiskerRight U q)) := by
  intro a' c ha h h'
  have hm' : act α W₃ a' = act α W₁ a' := act_cancel α U h h'
  by_cases h₂ : act α W₂ a' = act α W₁ a'
  · have h₂' : act α (.comp U W₂) a' = c := by simp only [act_comp]; rw [h₂]; exact h
    rw [interp_vcomp_of (Pre.whiskerRight U p) _ a' c ha h h₂' h',
      interp_whiskerRight_of U (p.vcomp q) a' c ha h h' _ rfl hm' h,
      interp_whiskerRight_of U p a' c ha h h₂' _ rfl h₂ h,
      interp_whiskerRight_of U q a' c ha h₂' h' _ h₂ hm' h,
      interp_vcomp_of p q a' _ ha rfl h₂ hm']
    norm_eq
  · have h₂' : ¬ act α (.comp U W₂) a' = c := by
      simp only [act_comp]; intro e; exact h₂ (act_cancel α U h e)
    rw [interp_vcomp_of_not (Pre.whiskerRight U p) _ a' c ha h h₂' h',
      interp_whiskerRight_of U (p.vcomp q) a' c ha h h' _ rfl hm' h,
      interp_vcomp_of_not p q a' _ ha rfl h₂ hm', zero_whiskerRight']
    simp

lemma h_whiskerRight_id {a : Λ} {W W' : Word (Fin n)} (p : Pre k α pairing a W W') :
    Holds G k (.whiskerRight .one p)
      ((Pre.rightUnitor a W).vcomp (p.vcomp (.rightUnitorInv a W'))) := by
  intro a' c ha h h'
  have e : act α W a' = c := h
  have e' : act α W' a' = c := h'
  rw [interp_vcomp_of (Pre.rightUnitor a W) (p.vcomp (Pre.rightUnitorInv a W')) a' c ha h e h',
    interp_vcomp_of p (Pre.rightUnitorInv a W') a' c ha e e' h',
    interp_whiskerRight_of .one p a' c ha h h' c e e' rfl,
    interp_rightUnitor_of a W a' c ha h e rfl, interp_rightUnitorInv_of a W' a' c ha e' h']
  norm_eq
  cancel_ends
  exact Bicategory.whiskerRight_id _

lemma h_whiskerRight_comp {a : Λ} {f f' : Word (Fin n)} (g h : Word (Fin n))
    (p : Pre k α pairing a f f') :
    Holds G k (.whiskerRight (.comp h g) p)
      ((Pre.assocInv a f g h).vcomp ((Pre.whiskerRight h (.whiskerRight g p)).vcomp
        (.assoc a f' g h))) := by
  intro a' d ha hd hd'
  have hm : act α f' a' = act α f a' := act_cancel α (.comp h g) hd hd'
  have e : act α (.comp h (.comp g f')) a' = d := hd'
  rw [interp_vcomp_of (Pre.assocInv a f g h) _ a' d ha hd hd hd',
    interp_vcomp_of (Pre.whiskerRight h (.whiskerRight g p)) (Pre.assoc a f' g h) a' d ha hd e hd',
    interp_whiskerRight_of (.comp h g) p a' d ha hd hd' _ rfl hm hd,
    interp_whiskerRight_of h (.whiskerRight g p) a' d ha hd e _ rfl
      (by simp only [act_comp]; rw [hm]) hd,
    interp_whiskerRight_of g p a' _ ha rfl (by simp only [act_comp]; rw [hm]) _ rfl hm rfl,
    interp_assocInv_of a f g h a' d ha hd hd _ _ rfl rfl hd,
    interp_assoc_of a f' g h a' d ha e hd' _ _ hm rfl hd]
  norm_eq
  cancel_ends
  exact Bicategory.whiskerRight_comp _ _ _

lemma h_whisker_assoc {a b : Λ} (f : Word (Fin n)) (hf : a + f.shift α = b) {g g' : Word (Fin n)}
    (p : Pre k α pairing b g g') (h : Word (Fin n)) :
    Holds G k (.whiskerRight h (.whiskerLeft f hf p))
      ((Pre.assoc a f g h).vcomp ((Pre.whiskerLeft f hf (.whiskerRight h p)).vcomp
        (.assocInv a f g' h))) := by
  intro a' d ha hd hd'
  have hb : b = act α f a' := by subst ha; rw [act_eq]; exact hf.symm
  have hm : act α g' (act α f a') = act α g (act α f a') := act_cancel α h hd hd'
  have e : act α (.comp (.comp h g') f) a' = d := hd'
  rw [interp_vcomp_of (Pre.assoc a f g h) _ a' d ha hd hd hd',
    interp_vcomp_of (Pre.whiskerLeft f hf (.whiskerRight h p)) (Pre.assocInv a f g' h)
      a' d ha hd e hd',
    interp_whiskerRight_of h (.whiskerLeft f hf p) a' d ha hd hd' _ rfl hm hd,
    interp_whiskerLeft_of f hf (.whiskerRight h p) a' d ha hd e _ rfl hb hd e,
    interp_whiskerRight_of h p _ d hb hd e _ rfl hm hd,
    interp_whiskerLeft_of f hf p a' _ ha rfl hm _ rfl hb rfl hm,
    interp_assoc_of a f g h a' d ha hd hd _ _ rfl rfl hd,
    interp_assocInv_of a f g' h a' d ha e hd' _ _ rfl hm hd]
  norm_eq
  cancel_ends
  exact Bicategory.whisker_assoc _ _ _

lemma h_whisker_exchange {a b : Λ} {f g h i : Word (Fin n)} (hf : a + f.shift α = b)
    (hg : a + g.shift α = b) (p : Pre k α pairing a f g) (q : Pre k α pairing b h i) :
    Holds G k ((Pre.whiskerLeft f hf q).vcomp (.whiskerRight i p))
      ((Pre.whiskerRight h p).vcomp (.whiskerLeft g hg q)) := by
  intro a' d ha hd hd'
  have hbf : act α f a' = b := by subst ha; rw [act_eq]; exact hf
  have hbg : act α g a' = b := by subst ha; rw [act_eq]; exact hg
  have e₁ : act α h b = d := by rw [← hbf]; exact hd
  have e₂ : act α i b = d := by rw [← hbg]; exact hd'
  have m₁ : act α (.comp i f) a' = d := by simp only [act_comp]; rw [hbf]; exact e₂
  have m₂ : act α (.comp h g) a' = d := by simp only [act_comp]; rw [hbg]; exact e₁
  rw [interp_vcomp_of (Pre.whiskerLeft f hf q) _ a' d ha hd m₁ hd',
    interp_vcomp_of (Pre.whiskerRight h p) _ a' d ha hd m₂ hd',
    interp_whiskerLeft_of f hf q a' d ha hd m₁ b hbf rfl e₁ e₂,
    interp_whiskerRight_of i p a' d ha m₁ hd' b hbf hbg e₂,
    interp_whiskerRight_of h p a' d ha hd m₂ b hbf hbg e₁,
    interp_whiskerLeft_of g hg q a' d ha m₂ hd' b hbg rfl e₁ e₂]
  norm_eq
  cancel_ends
  exact Bicategory.whisker_exchange _ _

lemma h_assoc_hom_inv (a : Λ) (f g h : Word (Fin n)) :
    Holds G k (Pre.assoc a f g h |>.vcomp (Pre.assocInv a f g h)) (Pre.id a _) := by
  intro a' d ha hd hd'
  rw [interp_vcomp_of (Pre.assoc a f g h) (Pre.assocInv a f g h) a' d ha hd hd hd']
  simp only [interp]; exact Iso.hom_inv_id _

lemma h_assoc_inv_hom (a : Λ) (f g h : Word (Fin n)) :
    Holds G k (Pre.assocInv a f g h |>.vcomp (Pre.assoc a f g h)) (Pre.id a _) := by
  intro a' d ha hd hd'
  rw [interp_vcomp_of (Pre.assocInv a f g h) (Pre.assoc a f g h) a' d ha hd hd hd']
  simp only [interp]; exact Iso.inv_hom_id _

lemma h_leftUnitor_hom_inv (a : Λ) (f : Word (Fin n)) :
    Holds G k (Pre.leftUnitor a f |>.vcomp (Pre.leftUnitorInv a f)) (Pre.id a _) := by
  intro a' d ha hd hd'
  rw [interp_vcomp_of (Pre.leftUnitor a f) (Pre.leftUnitorInv a f) a' d ha hd hd hd']
  simp only [interp]; exact Iso.hom_inv_id _

lemma h_leftUnitor_inv_hom (a : Λ) (f : Word (Fin n)) :
    Holds G k (Pre.leftUnitorInv a f |>.vcomp (Pre.leftUnitor a f)) (Pre.id a _) := by
  intro a' d ha hd hd'
  rw [interp_vcomp_of (Pre.leftUnitorInv a f) (Pre.leftUnitor a f) a' d ha hd hd hd']
  simp only [interp]; exact Iso.inv_hom_id _

lemma h_rightUnitor_hom_inv (a : Λ) (f : Word (Fin n)) :
    Holds G k (Pre.rightUnitor a f |>.vcomp (Pre.rightUnitorInv a f)) (Pre.id a _) := by
  intro a' d ha hd hd'
  have e : act α f a' = d := hd
  rw [interp_vcomp_of (Pre.rightUnitor a f) (Pre.rightUnitorInv a f) a' d ha hd e hd',
    interp_rightUnitor_of a f a' d ha hd e rfl, interp_rightUnitorInv_of a f a' d ha e hd']
  simp

lemma h_rightUnitor_inv_hom (a : Λ) (f : Word (Fin n)) :
    Holds G k (Pre.rightUnitorInv a f |>.vcomp (Pre.rightUnitor a f)) (Pre.id a _) := by
  intro a' d ha hd hd'
  have e : act α (.comp .one f) a' = d := hd
  rw [interp_vcomp_of (Pre.rightUnitorInv a f) (Pre.rightUnitor a f) a' d ha hd e hd',
    interp_rightUnitor_of a f a' d ha e hd rfl, interp_rightUnitorInv_of a f a' d ha hd e]
  simp

lemma h_pentagon {a b : Λ} (f : Word (Fin n)) (hf : a + f.shift α = b) (g h i : Word (Fin n)) :
    Holds G k ((Pre.whiskerRight i (Pre.assoc a f g h)).vcomp
        ((Pre.assoc a f (.comp h g) i).vcomp (.whiskerLeft f hf (.assoc b g h i))) :
          Pre k α pairing a _ _)
      ((Pre.assoc a (.comp g f) h i).vcomp (.assoc a f g (.comp i h))) := by
  intro a' e ha he he'
  have hb : b = act α f a' := by subst ha; rw [act_eq]; exact hf.symm
  rw [interp_vcomp_of (Pre.whiskerRight i (Pre.assoc a f g h)) _ a' e ha he he he',
    interp_vcomp_of (Pre.assoc a f (.comp h g) i) _ a' e ha he he he',
    interp_vcomp_of (Pre.assoc a (.comp g f) h i) _ a' e ha he he he',
    interp_whiskerLeft_of f hf (.assoc b g h i) a' e ha he he' _ rfl hb he he']
  simp only [interp, idCompDefeq]
  norm_eq
  exact Bicategory.pentagon _ _ _ _

lemma h_triangle {a b : Λ} (f : Word (Fin n)) (hf : a + f.shift α = b) (g : Word (Fin n)) :
    Holds G k ((Pre.assoc a f .one g).vcomp (.whiskerLeft f hf (.leftUnitor b g)) :
        Pre k α pairing a _ _) (.whiskerRight g (.rightUnitor a f)) := by
  intro a' e ha he he'
  have hb : b = act α f a' := by subst ha; rw [act_eq]; exact hf.symm
  rw [interp_vcomp_of (Pre.assoc a f .one g) _ a' e ha he he he',
    interp_whiskerLeft_of f hf (.leftUnitor b g) a' e ha he he' _ rfl hb he he',
    interp_whiskerRight_of g (.rightUnitor a f) a' e ha he he' _ rfl rfl he',
    interp_rightUnitor_of a f a' _ ha rfl rfl rfl]
  simp only [interp, idCompDefeq]
  norm_eq
  exact Bicategory.triangle _ _

section Linear

variable {a : Λ} {W W' : Word (Fin n)}

lemma h_add_assoc (p q r : Pre k α pairing a W W') : Holds G k ((p.add q).add r) (p.add (q.add r)) := by
  intro a' b ha h h'; simp only [interp, add_assoc]

lemma h_add_comm (p q : Pre k α pairing a W W') : Holds G k (p.add q) (q.add p) := by
  intro a' b ha h h'; simp only [interp, add_comm]

lemma h_zero_add (p : Pre k α pairing a W W') : Holds G k ((Pre.zero a W W').add p) p := by
  intro a' b ha h h'; simp only [interp, zero_add]

lemma h_one_smul (p : Pre k α pairing a W W') : Holds G k (p.smul 1) p := by
  intro a' b ha h h'; simp only [interp, one_smul]

lemma h_mul_smul (c d : k) (p : Pre k α pairing a W W') :
    Holds G k (p.smul (c * d)) ((p.smul d).smul c) := by
  intro a' b ha h h'; simp only [interp, mul_smul]

lemma h_smul_add (c : k) (p q : Pre k α pairing a W W') :
    Holds G k ((p.add q).smul c) ((p.smul c).add (q.smul c)) := by
  intro a' b ha h h'; simp only [interp, smul_add]

lemma h_add_smul (c d : k) (p : Pre k α pairing a W W') :
    Holds G k (p.smul (c + d)) ((p.smul c).add (p.smul d)) := by
  intro a' b ha h h'; simp only [interp, add_smul]

lemma h_zero_smul (p : Pre k α pairing a W W') : Holds G k (p.smul 0) (.zero a W W') := by
  intro a' b ha h h'; simp only [interp, zero_smul]

lemma h_add_comp {W₂ : Word (Fin n)} (p p' : Pre k α pairing a W W₂) (q : Pre k α pairing a W₂ W') :
    Holds G k ((p.add p').vcomp q) ((p.vcomp q).add (p'.vcomp q)) := by
  intro a' b ha h h'
  by_cases h₂ : act α W₂ a' = b
  · simp only [interp_vcomp_of _ _ _ _ _ _ h₂, interp_add, Preadditive.add_comp]
  · simp only [interp_vcomp_of_not _ _ _ _ _ _ h₂, interp_add, add_zero]

lemma h_comp_add {W₂ : Word (Fin n)} (p : Pre k α pairing a W W₂) (q q' : Pre k α pairing a W₂ W') :
    Holds G k (p.vcomp (q.add q')) ((p.vcomp q).add (p.vcomp q')) := by
  intro a' b ha h h'
  by_cases h₂ : act α W₂ a' = b
  · simp only [interp_vcomp_of _ _ _ _ _ _ h₂, interp_add, Preadditive.comp_add]
  · simp only [interp_vcomp_of_not _ _ _ _ _ _ h₂, interp_add, add_zero]

lemma h_smul_comp {W₂ : Word (Fin n)} (c : k) (p : Pre k α pairing a W W₂)
    (q : Pre k α pairing a W₂ W') : Holds G k ((p.smul c).vcomp q) ((p.vcomp q).smul c) := by
  intro a' b ha h h'
  by_cases h₂ : act α W₂ a' = b
  · simp only [interp_vcomp_of _ _ _ _ _ _ h₂, interp_smul, Linear.smul_comp]
  · simp only [interp_vcomp_of_not _ _ _ _ _ _ h₂, interp_smul, smul_zero]

lemma h_comp_smul {W₂ : Word (Fin n)} (c : k) (p : Pre k α pairing a W W₂)
    (q : Pre k α pairing a W₂ W') : Holds G k (p.vcomp (q.smul c)) ((p.vcomp q).smul c) := by
  intro a' b ha h h'
  by_cases h₂ : act α W₂ a' = b
  · simp only [interp_vcomp_of _ _ _ _ _ _ h₂, interp_smul, Linear.comp_smul]
  · simp only [interp_vcomp_of_not _ _ _ _ _ _ h₂, interp_smul, smul_zero]

lemma h_whiskerLeft_add {b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b)
    (p q : Pre k α pairing b W W') :
    Holds G k (.whiskerLeft U hU (p.add q)) ((Pre.whiskerLeft U hU p).add (.whiskerLeft U hU q)) := by
  intro a' c ha h h'
  simp only [interp]
  exact PreadditiveBicategory.whiskerLeft_add _ _ _

lemma h_whiskerLeft_smul {b : Λ} (U : Word (Fin n)) (hU : a + U.shift α = b) (c : k)
    (p : Pre k α pairing b W W') :
    Holds G k (.whiskerLeft U hU (p.smul c)) ((Pre.whiskerLeft U hU p).smul c) := by
  intro a' d ha h h'
  simp only [interp]
  exact LinearBicategory.whiskerLeft_smul _ _ _

lemma h_whiskerRight_add (U : Word (Fin n)) (p q : Pre k α pairing a W W') :
    Holds G k (.whiskerRight U (p.add q)) ((Pre.whiskerRight U p).add (.whiskerRight U q)) := by
  intro a' c ha h h'
  simp only [interp]
  erw [PreadditiveBicategory.add_whiskerRight, Preadditive.add_comp]

lemma h_whiskerRight_smul (U : Word (Fin n)) (c : k) (p : Pre k α pairing a W W') :
    Holds G k (.whiskerRight U (p.smul c)) ((Pre.whiskerRight U p).smul c) := by
  intro a' d ha h h'
  simp only [interp]
  erw [LinearBicategory.smul_whiskerRight, Linear.smul_comp]

end Linear

end Structural

end KLData

end TwoKM

end CatSW

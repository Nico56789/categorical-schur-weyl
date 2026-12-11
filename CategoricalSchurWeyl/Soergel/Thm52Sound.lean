/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm52Psi

/-!
# Theorem 5.2 (`thm:KL-2rep`), first sentence, part 5: soundness

**Soundness of the bimodule interpretation** (`sound`): for every formal 2-morphism
`p : W 1_a ⇒ W' 1_a` of `𝒜_{n+1}` (`TwoKM.Pre`) and every target weight `c`, the bimodule map
`G.interp p : G(W) ⟶ G(W')` (`TwoKM.KLData.interp`, built from the assignments of §5.2), inflated
to `1_c ⊗ G(W) ⟶ 1_c ⊗ G(W')` and conjugated by the canonical isomorphisms `Ψ`, is `Hofo p`, the
bimodule map realizing the family `TwoKM.interp p` of the 2-representation `DKL` of Theorem 5.2
on `𝒱_{m,n}`.  Proof: induction on `p` (generators: by definition of `G`; structural
constructors: `Hofo_*` and coherence).

Consequently (`interp_eq_of_rel`) every relation of Definition 4.1 (`TwoKM.Rel`) holds for the
bimodule maps `G.interp`, because it holds for `TwoKM.interp` (`TwoKM.interp_congr`, i.e. the
relations of Definition 4.2 proved for `DKL` in `theorem_5_2`), `Hofo` only depends on
`TwoKM.interp`, and `1_c ⊗ -` is faithful (`whisker_injective`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory Opposite

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp LiftBicatSimp

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

lemma ne_or_none_of_act_ne {c c' : Wt n} (h : c' ≠ c) : cw m c ≠ cw m c' ∨ cw m c = none := by
  rcases e : cw m c with _ | μ
  · exact Or.inr rfl
  · refine Or.inl fun e' => h ?_
    have h1 := cw_eq_some.1 e
    have h2 := cw_eq_some.1 e'.symm
    rw [← h1, ← h2]

/-- **Soundness**: the bimodule interpretation of a formal 2-morphism realizes its interpretation
on `𝒱_{m,n}`. -/
theorem sound {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') :
    ∀ (a' c : Wt n) (ha : a = a') (h : actW W a' = c) (h' : actW W' a' = c),
      (Ψ k m W a' c h).hom ≫ Pwo k (cw m c) ◁ Θ ((G k n m).interp k p a' c ha h h') =
        Hofo k p (cw m a') ≫ (Ψ k m W' a' c h').hom := by
  induction p with
  | id a W =>
    intro a' c ha h h'
    subst ha
    rw [TwoKM.KLData.interp_id, Θ_id, Bicategory.whiskerLeft_id, Category.comp_id,
      Hofo_id W _ (ho_cw rfl), Category.id_comp]
  | @vcomp a W₁ W₂ W₃ p q ihp ihq =>
    intro a' c ha h h'
    subst ha
    by_cases h₂ : actW W₂ a = c
    · rw [TwoKM.KLData.interp_vcomp_of p q a c rfl h h₂ h', Θ_comp, Bicategory.whiskerLeft_comp,
        reassoc_of% (ihp a c rfl h h₂), ihq a c rfl h₂ h', Hofo_vcomp, Category.assoc]
    · have hp0 : Hofo k p (cw m a) = 0 :=
        hom_eq_zero_of_conc (concO_word_Pwo W₁ h) (concO_word_Pwo W₂ rfl)
          (ne_or_none_of_act_ne h₂) _
      rw [TwoKM.KLData.interp_vcomp_of_not p q a c rfl h h₂ h', Θ_zero, wl_zero, comp_zero,
        Hofo_vcomp, hp0, zero_comp, zero_comp]
  | @whiskerLeft a b U hU W W' p ihp =>
    intro a' c ha
    subst ha
    intro (h : actW W (actW U a) = c) (h' : actW W' (actW U a) = c)
    have hb : b = actW U a := by
      show b = TwoKM.act Vmn.α U a
      rw [TwoKM.act_eq]; exact hU.symm
    exact step_whiskerLeft (Ψ k m U a (actW U a) rfl) (Ψ k m W (actW U a) c h)
      (Ψ k m W' (actW U a) c h') _ _ _ (ihp (actW U a) c hb h h')
      (Hofo_whiskerLeft U hU p (cw m a) (cw m (actW U a)) (ho_cw rfl) (ho_cw hb)
        (concO_word_Pwo U rfl) (Ψ k m U a (actW U a) rfl))
  | @whiskerRight a W W' U p ihp =>
    intro a' c ha
    subst ha
    intro (h : actW U (actW W a) = c) (h' : actW U (actW W' a) = c)
    have hW' : actW W' a = actW W a := TwoKM.act_cancel Vmn.α U h h'
    have ih := ihp a (actW W a) rfl rfl hW'
    have e1 : Θ ((G k n m).interp k (.whiskerRight U p) a c rfl h h') =
        Θo ((G k n m).wordHom U (actW W a) c h) ◁ Θ ((G k n m).interp k p a (actW W a) rfl rfl hW') ≫
          Θ (eqToHom ((G k n m).wordHom_mid U W' hW'.symm hW' h rfl h')) := rfl
    have step : (Ψ k m (.comp U W) a c h).hom ≫ Pwo k (cw m c) ◁
        (Θo ((G k n m).wordHom U (actW W a) c h) ◁
          Θ ((G k n m).interp k p a (actW W a) rfl rfl hW')) =
        Hofo k (TwoKM.Pre.whiskerRight U p) (cw m a) ≫
          (Ψc (Ψ k m U (actW W a) c h) (Ψ k m W' a (actW W a) hW')).hom := by
      rw [Hofo_whiskerRight]
      exact step_whiskerRight _ _ _ _ _ ih
    rw [e1, Θ_eqToHom]
    calc _ = ((Ψ k m (.comp U W) a c h).hom ≫ Pwo k (cw m c) ◁
          (Θo ((G k n m).wordHom U (actW W a) c h) ◁
            Θ ((G k n m).interp k p a (actW W a) rfl rfl hW'))) ≫
          Pwo k (cw m c) ◁ eqToHom (congrArg Θo ((G k n m).wordHom_mid U W' hW'.symm hW' h rfl h')) := by
          exact comp_wl_comp _ _ _ _
      _ = (Hofo k (TwoKM.Pre.whiskerRight U p) (cw m a) ≫
          (Ψc (Ψ k m U (actW W a) c h) (Ψ k m W' a (actW W a) hW')).hom) ≫
          Pwo k (cw m c) ◁ eqToHom (congrArg Θo ((G k n m).wordHom_mid U W' hW'.symm hW' h rfl h')) := by
          rw [step]
      _ = _ := by
          rw [Category.assoc, Ψc_mid U W' hW'.symm hW' h rfl h']
          rfl
  | assoc a f g h =>
    intro a' d ha hd hd'
    subst ha
    rw [Hofo_assoc f g h _ (ho_cw rfl)]
    exact step_assoc _ _ _
  | assocInv a f g h =>
    intro a' d ha hd hd'
    subst ha
    rw [Hofo_assocInv f g h _ (ho_cw rfl)]
    exact step_assocInv _ _ _
  | leftUnitor a f =>
    intro a' d ha hd hd'
    subst ha
    rw [Hofo_leftUnitor f _ (ho_cw rfl)]
    exact step_leftUnitor _
  | leftUnitorInv a f =>
    intro a' d ha hd hd'
    subst ha
    rw [Hofo_leftUnitorInv f _ (ho_cw rfl)]
    exact step_leftUnitorInv _
  | rightUnitor a f =>
    intro a' d ha hd hd'
    subst ha hd
    have e1 : Θ ((G k n m).interp k (.rightUnitor a f) a _ rfl rfl hd') =
        (λ_ (Θo ((G k n m).wordHom f a _ hd'))).hom := by
      rw [TwoKM.KLData.interp_rightUnitor_of a f a _ rfl rfl hd' rfl, Θ_comp, Θ_eqToHom]
      simp only [idCompDefeq]
      rfl
    rw [e1, Hofo_rightUnitor f _ (ho_cw rfl)]
    exact step_rightUnitor _
  | rightUnitorInv a f =>
    intro a' d ha hd hd'
    subst ha hd
    have e1 : Θ ((G k n m).interp k (.rightUnitorInv a f) a _ rfl rfl hd') =
        (λ_ (Θo ((G k n m).wordHom f a _ rfl))).inv := by
      rw [TwoKM.KLData.interp_rightUnitorInv_of a f a _ rfl rfl hd', Θ_comp, Θ_eqToHom]
      simp only [idCompDefeq]
      rfl
    rw [e1, Hofo_rightUnitorInv f _ (ho_cw rfl)]
    exact step_rightUnitorInv _
  | zero a W W' =>
    intro a' c ha h h'
    subst ha
    rw [TwoKM.KLData.interp_zero, Θ_zero, wl_zero, comp_zero, Hofo_zero, zero_comp]
  | add p q ihp ihq =>
    intro a' c ha h h'
    rw [TwoKM.KLData.interp_add, Θ_add, wl_add, Preadditive.comp_add, ihp, ihq, Hofo_add,
      Preadditive.add_comp]
  | smul r p ihp =>
    intro a' c ha h h'
    rw [TwoKM.KLData.interp_smul, Θ_smul, wl_smul, Linear.comp_smul, ihp, Hofo_smul,
      Linear.smul_comp]
  | dot i a =>
    intro a' c ha h h'
    subst ha
    exact cellOf_spec _ _ _
  | cross i j a =>
    intro a' c ha h h'
    subst ha
    exact cellOf_spec _ _ _
  | cup i a =>
    intro a' c ha h h'
    subst ha
    obtain rfl : a = c := h
    exact cellOf_spec _ _ _
  | cap i a =>
    intro a' c ha h h'
    subst ha
    obtain rfl : a = c := h'
    exact cellOf_spec _ _ _
  | sigmaInv i j hij a =>
    intro a' c ha h h'
    subst ha
    exact cellOf_spec _ _ _
  | rhoInv i a =>
    intro a' c ha h h'
    subst ha
    exact cellOf_spec _ _ _
  | rhoInvPos i a mm hm =>
    intro a' c ha h h'
    subst ha
    obtain rfl : a = c := h
    exact cellOf_spec _ _ _
  | rhoInvNeg i a mm hm =>
    intro a' c ha h h'
    subst ha
    obtain rfl : a = c := h'
    exact cellOf_spec _ _ _

/-- **Every relation of Definition 4.1 holds for the bimodule maps of §5.2.** -/
theorem interp_eq_of_rel {a : Wt n} {W W' : Word (Fin n)} {p q : PreV k n a W W'}
    (r : TwoKM.Rel k Vmn.α Vmn.pairing p q) (a' c : Wt n) (ha : a = a')
    (h : actW W a' = c) (h' : actW W' a' = c) :
    (G k n m).interp k p a' c ha h h' = (G k n m).interp k q a' c ha h h' := by
  apply Θ_injective
  apply whisker_injective (k := k) (cw m c)
  have hp := sound (m := m) p a' c ha h h'
  have hq := sound (m := m) q a' c ha h h'
  rw [Hofo_congr r] at hp
  rw [← hq] at hp
  exact (cancel_epi _).1 hp

end Thm52

end CatSW

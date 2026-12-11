/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm52Img

/-!
# Theorem 5.2 (`thm:KL-2rep`), second sentence: postcomposition

Paper, Theorem 5.2 (l. 2104–2106): "Postcomposition gives an integrable 2-representation on
`𝒱_{m,n}`."  The 2-representation of `𝒜_{n+1}` on `𝒱_{m,n}` is `TwoKM.lift (theorem_5_2 k n m)`
(the Khovanov–Lauda datum `DKL` on `𝒱_{m,n} = Vcat`, integrable by `theorem_5_2_full`).  Here
we prove that it is obtained from `𝕍_{m,n} = VV` by "postcomposition", i.e. by tensoring with the
objects of `𝒱_{m,n}`:

`theorem_5_2_postcomposition` : for every 1-morphism `f : λ ⟶ λ'` of `𝒜_{n+1}` (a word `W`),
every object `M ∈ 𝒱_λ` and every decomposition `e : M ≅ 1_λ ⊗ Q` (e.g. `Q = M_λ`, the weight
piece, `concIso`), there is an isomorphism (of degree `0` bimodules)
`ξ : f(M) = 𝕍(W) ⊗ M ≅ 1_{λ'} ⊗ (VV(f) ⊗ Q)` (`ξ`, built from `ω`, `e` and `Ψ`) such that for
**every** 2-morphism `η : f ⟶ g` of `𝒜_{n+1}`
`(lift η)_M ≫ ξ_g = ξ_f ≫ 1_{λ'} ⊗ (VV(η) ⊗ Q)`
(after the identification `ω : f(M) ≅ 𝕍(W) ⊗ M`).  The isomorphisms `ξ` are natural in `M`
(`ξ_naturality`, for maps compatible with the decompositions; with `e = concIso` every map is
compatible, `pπ_naturality`).  In particular (`η` = the generators, `f = E_i 1_λ`, `F_i 1_λ`)
`VV(E_i 1_λ) ⊗ -` and `VV(F_i 1_λ) ⊗ -` are identified with `E_i`, `F_i` restricted to `𝒱_λ`,
intertwining the dots, crossings, cups, caps and the inverses of the inversion relations.

What is **not** formalized: the packaging of this as a pseudonatural equivalence of
pseudofunctors `TwoKM.lift ≃ (representable pseudofunctor) ∘ VV` (the representable pseudofunctor
`Hom(-, ·)` on `(SBimZero k m)ᵒᵖ` with values in `Cat` and its comparison with `Vcat` are not
constructed in the project); the statement above is its component-wise content.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open CategoryTheory Limits Bicategory Opposite

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp TwoKM

variable {k : Type u} [CommRing k] [IsDomain k] {n m : ℕ}

local notation "τ₀" => τKL k n m

/-! ### Generic coherence -/

section Generic

variable {𝔅 : Type*} [Bicategory 𝔅] {x a c d : 𝔅}

/-- (Generic) `W ⊗ M ≅ W ⊗ (P_a ⊗ Q) ≅ (W ⊗ P_a) ⊗ Q ≅ (P_c ⊗ P) ⊗ Q ≅ P_c ⊗ (P ⊗ Q)`. -/
def ξg {W : x ⟶ x} {M : x ⟶ d} {Pa : x ⟶ a} {Q : a ⟶ d} {Pc : x ⟶ c} {P : c ⟶ a}
    (e : M ≅ Pa ≫ Q) (eW : W ≫ Pa ≅ Pc ≫ P) : W ≫ M ≅ Pc ≫ (P ≫ Q) :=
  whiskerLeftIso W e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso eW Q ≪≫ α_ _ _ _

lemma step_post {W W' : x ⟶ x} {M : x ⟶ d} {Pa : x ⟶ a} {Q : a ⟶ d} {Pc : x ⟶ c}
    {P P' : c ⟶ a} (e : M ≅ Pa ≫ Q) (eW : W ≫ Pa ≅ Pc ≫ P) (eW' : W' ≫ Pa ≅ Pc ≫ P')
    (H : W ≫ Pa ⟶ W' ≫ Pa) (θ : P ⟶ P') (hs : eW.hom ≫ Pc ◁ θ = H ≫ eW'.hom) :
    (W ◁ e.hom ≫ (α_ W Pa Q).inv ≫ H ▷ Q ≫ (α_ W' Pa Q).hom ≫ W' ◁ e.inv) ≫ (ξg e eW').hom =
      (ξg e eW).hom ≫ Pc ◁ (θ ▷ Q) := by
  simp only [ξg, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc W' e.inv e.hom, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
    ← associator_naturality_middle, ← comp_whiskerRight_assoc, ← hs, comp_whiskerRight_assoc]

lemma ξg_naturality {W : x ⟶ x} {M M' : x ⟶ d} {Pa : x ⟶ a} {Q Q' : a ⟶ d} {Pc : x ⟶ c}
    {P : c ⟶ a} (e : M ≅ Pa ≫ Q) (e' : M' ≅ Pa ≫ Q') (eW : W ≫ Pa ≅ Pc ≫ P) (φ : M ⟶ M')
    (q : Q ⟶ Q') (hφ : φ ≫ e'.hom = e.hom ≫ Pa ◁ q) :
    W ◁ φ ≫ (ξg e' eW).hom = (ξg e eW).hom ≫ Pc ◁ (P ◁ q) := by
  simp only [ξg, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, hφ, Bicategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    ← associator_naturality_right]

end Generic

/-! ### Realization through a decomposition, extended to the zero object -/

lemma cj_fam_eq {a : Wt n} {W W' : Word (Fin n)} (p : PreV k n a W W') (M : Vcat k n m)
    (hM : (D τ₀).wt a M) (o : Option (WeakComp n m)) (ho : ∀ μ, o = some μ → ofComp μ = a)
    {Q : Ob k m o ⟶ RR k m} (e : M.obj ≅ Pwo k o ≫ Q) :
    cj τ₀ (fam p M hM) = wordB k m W ◁ e.hom ≫ (α_ _ _ _).inv ≫ Hofo k p o ▷ Q ≫
      (α_ _ _ _).hom ≫ wordB k m W' ◁ e.inv := by
  cases o with
  | none =>
    have hz : IsZero M.obj :=
      IsZero.of_iso (SBim0.isZero_comp_left (GrBimod.isZero_zeroObj _ _) Q) e
    exact (SBim0.isZero_comp_right _ hz).eq_of_src _ _
  | some μ => exact (Hof_spec p μ (ho μ rfl) M hM).trans (real_via (Hof p μ) e)

variable (k m) in
/-- The isomorphism `𝕍(W) ⊗ M ≅ 1_c ⊗ (VV(W) ⊗ Q)` attached to a decomposition
`e : M ≅ 1_a ⊗ Q`. -/
noncomputable def ξ (W : Word (Fin n)) (a c : Wt n) (h : actW W a = c) {B : GrAlg k}
    {M : AA k n m ⟶ B} {Q : Ob k m (cw m a) ⟶ B} (e : M ≅ Pwo k (cw m a) ≫ Q) :
    wordB k m W ≫ M ≅ Pwo k (cw m c) ≫ (Θo ((G k n m).wordHom W a c h) ≫ Q) :=
  ξg e (Ψ k m W a c h)

/-- Naturality of `ξ` in `M` (for maps compatible with the decompositions). -/
lemma ξ_naturality (W : Word (Fin n)) (a c : Wt n) (h : actW W a = c) {B : GrAlg k}
    {M M' : AA k n m ⟶ B} {Q Q' : Ob k m (cw m a) ⟶ B} (e : M ≅ Pwo k (cw m a) ≫ Q)
    (e' : M' ≅ Pwo k (cw m a) ≫ Q') (φ : M ⟶ M') (q : Q ⟶ Q')
    (hφ : φ ≫ e'.hom = e.hom ≫ Pwo k (cw m a) ◁ q) :
    wordB k m W ◁ φ ≫ (ξ k m W a c h e').hom =
      (ξ k m W a c h e).hom ≫ Pwo k (cw m c) ◁ (Θo ((G k n m).wordHom W a c h) ◁ q) :=
  ξg_naturality e e' _ φ q hφ

/-- **Theorem 5.2, second sentence** (`thm:KL-2rep`): the 2-representation of `𝒜_{n+1}` on
`𝒱_{m,n}` (`TwoKM.lift (theorem_5_2 k n m)`, the Khovanov–Lauda datum `DKL`) is obtained by
postcomposing `𝕍_{m,n} = VV` with the tensor product: on `M ∈ 𝒱_λ`, for every 2-morphism
`η : f ⟶ g` of `𝒜_{n+1}`, the component `(lift η)_M` corresponds, through the isomorphisms
`ω` and `ξ`, to `1_{λ'} ⊗ (VV(η) ⊗ Q)`. -/
theorem theorem_5_2_postcomposition {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
    (η : f ⟶ g) (X : ((DKL k n m).wt (weight a)).FullSubcategory)
    {Q : Ob k m (cw m (weight a)) ⟶ RR k m} (e : X.obj.obj ≅ Pwo k (cw m (weight a)) ≫ Q) :
    cj τ₀ ((((TwoKM.lift (theorem_5_2 k n m)).map₂ η).toNatTrans.app X).hom) ≫
        (ξ k m (word g) (weight a) (weight c) (KLData.wordAct g) e).hom =
      (ξ k m (word f) (weight a) (weight c) (KLData.wordAct f) e).hom ≫
        Pwo k (cw m (weight c)) ◁ (Θ ((VV k n m).map₂ η) ▷ Q) := by
  obtain ⟨p⟩ := η
  have h1 := cj_fam_eq (k := k) p X.obj X.property (cw m (weight a)) (ho_cw rfl) e
  change cj τ₀ (fam p X.obj X.property) ≫ _ = _
  rw [h1]
  exact step_post e _ _ _ _ (sound p _ _ rfl _ _)

/-! ### The canonical decomposition `M ≅ 1_λ ⊗ M_λ` and naturality -/

/-- The weight piece `M_λ` (the zero bimodule if `λ` is not in the support). -/
noncomputable def Qo {B : GrAlg k} : (o : Option (WeakComp n m)) → (AA k n m ⟶ B) → (Ob k m o ⟶ B)
  | some μ, X => piece X μ
  | none, _ => GrBimod.zeroObj _ _

/-- `M ≅ 1_λ ⊗ M_λ` for `M` concentrated in the weight `λ` (`concIso`). -/
noncomputable def decompO {B : GrAlg k} : (o : Option (WeakComp n m)) → (X : AA k n m ⟶ B) →
    ConcO X o → (X ≅ Pwo k o ≫ Qo o X)
  | some _, _, hc => concIso hc.concAt
  | none, _, hc => (ConcO.isZero hc).iso
      (SBim0.isZero_comp_left (GrBimod.isZero_zeroObj _ _) _)

lemma concO_of_wt {a : Wt n} {M : Vcat k n m} (hM : (D τ₀).wt a M) : ConcO M.obj (cw m a) :=
  fun ρ hρ => hM ρ (fun e => hρ (cw_eq_some.2 e).symm)

/-- The canonical decompositions are compatible with all morphisms. -/
lemma decompO_naturality {B : GrAlg k} (o : Option (WeakComp n m)) {X Y : AA k n m ⟶ B}
    (hX : ConcO X o) (hY : ConcO Y o) (φ : X ⟶ Y) :
    ∃ q : Qo o X ⟶ Qo o Y, φ ≫ (decompO o Y hY).hom = (decompO o X hX).hom ≫ Pwo k o ◁ q := by
  cases o with
  | none => exact ⟨0, (ConcO.isZero hX).eq_of_src _ _⟩
  | some μ => exact ⟨pieceMap φ μ, pπ_naturality φ μ⟩

/-- **Theorem 5.2, second sentence, with the canonical decomposition** `M ≅ 1_λ ⊗ M_λ`: the
isomorphisms `ξ_f(M) : f(M) ≅ 1_{λ'} ⊗ (VV(f) ⊗ M_λ)` (`M ∈ 𝒱_λ`) are natural in `M`
(`theorem_5_2_postcomposition_natural`) and intertwine every 2-morphism. -/
theorem theorem_5_2_postcomposition' {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing} {f g : a ⟶ c}
    (η : f ⟶ g) (X : ((DKL k n m).wt (weight a)).FullSubcategory) :
    cj τ₀ ((((TwoKM.lift (theorem_5_2 k n m)).map₂ η).toNatTrans.app X).hom) ≫
        (ξ k m (word g) (weight a) (weight c) (KLData.wordAct g)
          (decompO _ _ (concO_of_wt X.property))).hom =
      (ξ k m (word f) (weight a) (weight c) (KLData.wordAct f)
          (decompO _ _ (concO_of_wt X.property))).hom ≫
        Pwo k (cw m (weight c)) ◁ (Θ ((VV k n m).map₂ η) ▷ Qo _ X.obj.obj) :=
  theorem_5_2_postcomposition η X _

/-- Naturality in `M ∈ 𝒱_λ` of `ξ_f(M) : f(M) ≅ 1_{λ'} ⊗ (VV(f) ⊗ M_λ)`. -/
theorem theorem_5_2_postcomposition_natural {a c : TwoKM k n (Wt n) Vmn.α Vmn.pairing}
    (f : a ⟶ c) {X Y : ((DKL k n m).wt (weight a)).FullSubcategory} (φ : X ⟶ Y) :
    ∃ q : Qo (cw m (weight a)) X.obj.obj ⟶ Qo (cw m (weight a)) Y.obj.obj,
      wordB k m (word f) ◁ φ.hom.hom ≫
          (ξ k m (word f) (weight a) (weight c) (KLData.wordAct f)
            (decompO _ _ (concO_of_wt Y.property))).hom =
        (ξ k m (word f) (weight a) (weight c) (KLData.wordAct f)
            (decompO _ _ (concO_of_wt X.property))).hom ≫
          Pwo k (cw m (weight c)) ◁ (Θo ((G k n m).wordHom (word f) (weight a) (weight c)
            (KLData.wordAct f)) ◁ q) := by
  obtain ⟨q, hq⟩ := decompO_naturality _ (concO_of_wt X.property) (concO_of_wt Y.property)
    φ.hom.hom
  exact ⟨q, ξ_naturality _ _ _ _ _ _ _ q hq⟩

end Thm52

end CatSW

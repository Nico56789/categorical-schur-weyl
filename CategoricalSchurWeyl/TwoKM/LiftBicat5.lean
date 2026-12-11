/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.LiftBicat4

/-!
# The universal property of `𝒜_{n+1}`, part 5: the pseudofunctor `𝒜_{n+1} ⥤ᵖ 𝔅`

Let `𝔅` be a `k`-linear bicategory (`[∀ a b, Linear k (a ⟶ b)] [LinearBicategory k 𝔅]`) and let
`G : KLData α pairing 𝔅` be Khovanov–Lauda data satisfying the relations of Definition 4.1
(`hG : G.IsKL`).  Then

  `CatSW.TwoKM.KLData.liftB hG : TwoKM k n Λ α pairing ⥤ᵖ 𝔅`

is a pseudofunctor extending the data: `λ ↦ X λ`, `E_i 1_λ ↦ E i λ (λ + α_i)`,
`F_i 1_λ ↦ F i λ (λ - α_i)` (`liftB_map_E`, `liftB_map_F`), and the generating 2-morphisms go
to the given ones, up to the structure isomorphisms `mapComp` (`liftB_map₂_x`, `liftB_map₂_τ`,
`liftB_map₂_η`, `liftB_map₂_ε`, `liftB_map₂_σInv`, `liftB_map₂_ρInv`, `liftB_map₂_ρInvPos`,
`liftB_map₂_ρInvNeg`).  It is `k`-linear on 2-morphisms (`liftB_map₂_add`, `liftB_map₂_smul`).
Its `mapId` is the identity; its `mapComp` are `eqToIso`s, which are identities as soon as the
intermediate weight is the canonical one (`a + α_i` etc.): the 2-functor is "strict up to the
identification of equal weights".

This is the universal property of the presentation of Definition 4.1 for an arbitrary target
(existence part).  The relations are used exactly once each (`interp_congr`).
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

lemma eq_of_holds {a : Λ} {W W' : Word (Fin n)} {p q : Pre k α pairing a W W'}
    (h : Holds G k p q) : G.interp k p = G.interp k q := by
  funext a' b ha h₁ h₂; exact h a' b ha h₁ h₂

/-- **The relations of Definition 4.1 (and the structural ones) hold in `𝔅`**: the interpretation
is constant on the classes of `TwoKM.Rel`. -/
theorem interp_congr (hG : G.IsKL) {a : Λ} {W W' : Word (Fin n)} {p q : Pre k α pairing a W W'}
    (r : Rel k α pairing p q) : G.interp k p = G.interp k q := by
  induction r with
  | vcomp_right p _ ih => exact h_vcomp_right p ih
  | vcomp_left q _ ih => exact h_vcomp_left q ih
  | whiskerLeft_congr U hU _ ih => exact h_whiskerLeft_congr U hU ih
  | whiskerRight_congr U _ ih => exact h_whiskerRight_congr U ih
  | add_congr_left q _ ih => exact h_add_congr ih rfl
  | add_congr_right p _ ih => exact h_add_congr rfl ih
  | smul_congr c _ ih => exact h_smul_congr c ih
  | id_comp p => exact eq_of_holds (h_id_comp p)
  | comp_id p => exact eq_of_holds (h_comp_id p)
  | assoc_comp p q r => exact eq_of_holds (h_assoc_comp p q r)
  | whiskerLeft_id U hU W => exact eq_of_holds (h_whiskerLeft_id U hU W)
  | whiskerLeft_comp U hU p q => exact eq_of_holds (h_whiskerLeft_comp U hU p q)
  | id_whiskerLeft h p => exact eq_of_holds (h_id_whiskerLeft h p)
  | comp_whiskerLeft f g hf hg hfg p => exact eq_of_holds (h_comp_whiskerLeft f g hf hg hfg p)
  | id_whiskerRight U W => exact eq_of_holds (h_id_whiskerRight U W)
  | comp_whiskerRight U p q => exact eq_of_holds (h_comp_whiskerRight U p q)
  | whiskerRight_id p => exact eq_of_holds (h_whiskerRight_id p)
  | whiskerRight_comp g h p => exact eq_of_holds (h_whiskerRight_comp g h p)
  | whisker_assoc f hf p h => exact eq_of_holds (h_whisker_assoc f hf p h)
  | whisker_exchange hf hg p q => exact eq_of_holds (h_whisker_exchange hf hg p q)
  | assoc_hom_inv a f g h => exact eq_of_holds (h_assoc_hom_inv a f g h)
  | assoc_inv_hom a f g h => exact eq_of_holds (h_assoc_inv_hom a f g h)
  | leftUnitor_hom_inv a f => exact eq_of_holds (h_leftUnitor_hom_inv a f)
  | leftUnitor_inv_hom a f => exact eq_of_holds (h_leftUnitor_inv_hom a f)
  | rightUnitor_hom_inv a f => exact eq_of_holds (h_rightUnitor_hom_inv a f)
  | rightUnitor_inv_hom a f => exact eq_of_holds (h_rightUnitor_inv_hom a f)
  | pentagon f hf g h i => exact eq_of_holds (h_pentagon f hf g h i)
  | triangle f hf g => exact eq_of_holds (h_triangle f hf g)
  | add_assoc p q r => exact eq_of_holds (h_add_assoc p q r)
  | add_comm p q => exact eq_of_holds (h_add_comm p q)
  | zero_add p => exact eq_of_holds (h_zero_add p)
  | one_smul p => exact eq_of_holds (h_one_smul p)
  | mul_smul c d p => exact eq_of_holds (h_mul_smul c d p)
  | smul_add c p q => exact eq_of_holds (h_smul_add c p q)
  | add_smul c d p => exact eq_of_holds (h_add_smul c d p)
  | zero_smul p => exact eq_of_holds (h_zero_smul p)
  | add_comp p p' q => exact eq_of_holds (h_add_comp p p' q)
  | comp_add p q q' => exact eq_of_holds (h_comp_add p q q')
  | smul_comp c p q => exact eq_of_holds (h_smul_comp c p q)
  | comp_smul c p q => exact eq_of_holds (h_comp_smul c p q)
  | whiskerLeft_add U hU p q => exact eq_of_holds (h_whiskerLeft_add U hU p q)
  | whiskerLeft_smul U hU c p => exact eq_of_holds (h_whiskerLeft_smul U hU c p)
  | whiskerRight_add U p q => exact eq_of_holds (h_whiskerRight_add U p q)
  | whiskerRight_smul U c p => exact eq_of_holds (h_whiskerRight_smul U c p)
  | dot_cross_left i j hij a => exact eq_of_holds (h_dot_cross_left hG i j hij a)
  | dot_cross_left_self i a => exact eq_of_holds (h_dot_cross_left_self hG i a)
  | dot_cross_right i j hij a => exact eq_of_holds (h_dot_cross_right hG i j hij a)
  | dot_cross_right_self i a => exact eq_of_holds (h_dot_cross_right_self hG i a)
  | cross_sq_self i a => exact eq_of_holds (h_cross_sq_self hG i a)
  | cross_sq_succ i j h a => exact eq_of_holds (h_cross_sq_succ hG i j h a)
  | cross_sq_pred i j h a => exact eq_of_holds (h_cross_sq_pred hG i j h a)
  | cross_sq_far i j h a => exact eq_of_holds (h_cross_sq_far hG i j h a)
  | braid_succ i j h a => exact eq_of_holds (h_braid_succ hG i j h a)
  | braid_pred i j h a => exact eq_of_holds (h_braid_pred hG i j h a)
  | braid_zero i j l h a => exact eq_of_holds (h_braid_zero hG i j l h a)
  | zigzagE i a b h => exact eq_of_holds (h_zigzagE hG i a b h)
  | zigzagF i a b h => exact eq_of_holds (h_zigzagF hG i a b h)
  | sigma_hom_inv i j hij a => exact eq_of_holds (h_sigma_hom_inv hG i j hij a)
  | sigma_inv_hom i j hij a => exact eq_of_holds (h_sigma_inv_hom hG i j hij a)
  | rhoPos_1 i a h => exact eq_of_holds (h_rhoPos_1 hG i a h)
  | rhoPos_2 i a h => exact eq_of_holds (h_rhoPos_2 hG i a h)
  | rhoPos_3 i a m hm => exact eq_of_holds (h_rhoPos_3 hG i a m hm)
  | rhoPos_4 i a m hm => exact eq_of_holds (h_rhoPos_4 hG i a m hm)
  | rhoPos_5 i a m hm m' hm' => exact eq_of_holds (h_rhoPos_5 hG i a m hm m' hm')
  | rhoNeg_1 i a h => exact eq_of_holds (h_rhoNeg_1 hG i a h)
  | rhoNeg_2 i a h => exact eq_of_holds (h_rhoNeg_2 hG i a h)
  | rhoNeg_3 i a m hm => exact eq_of_holds (h_rhoNeg_3 hG i a m hm)
  | rhoNeg_4 i a m hm => exact eq_of_holds (h_rhoNeg_4 hG i a m hm)
  | rhoNeg_5 i a m hm m' hm' => exact eq_of_holds (h_rhoNeg_5 hG i a m hm m' hm')

/-! ### The pseudofunctor -/

section Pseudofunctor

variable (hG : G.IsKL)

/-- The word of a 1-morphism `f : a ⟶ b` of `𝒜_{n+1}` acts from `a` to `b`. -/
lemma wordAct {a b : TwoKM k n Λ α pairing} (f : a ⟶ b) :
    act α (word f) (weight a) = weight b :=
  (act_eq α _ _).trans (wt_eq f)

/-- The 2-morphism of `𝔅` attached to a 2-morphism of `𝒜_{n+1}`. -/
noncomputable def liftBMap₂ {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b} (η : f ⟶ g) :
    G.wordHom (word f) (weight a) (weight b) (wordAct f) ⟶
      G.wordHom (word g) (weight a) (weight b) (wordAct g) :=
  Quot.lift (fun p => G.interp k p (weight a) (weight b) rfl (wordAct f) (wordAct g))
    (fun _ _ r => by rw [interp_congr hG r]) η

@[simp] lemma liftBMap₂_mk {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b}
    (p : Pre k α pairing (weight a) (word f) (word g)) :
    liftBMap₂ hG (TwoKM.mk p : f ⟶ g) = G.interp k p (weight a) (weight b) rfl (wordAct f) (wordAct g) :=
  rfl

/-- The structure isomorphism `liftB (f ≫ g) ≅ liftB f ≫ liftB g` (an `eqToHom`: the two sides
differ only by the intermediate weight, `act α (word f) a` versus `b`). -/
noncomputable def liftBMapComp {a b c : TwoKM k n Λ α pairing} (f : a ⟶ b) (g : b ⟶ c) :
    G.wordHom (word (f ≫ g)) _ _ (wordAct (f ≫ g)) ≅
      G.wordHom (word f) _ _ (wordAct f) ≫ G.wordHom (word g) _ _ (wordAct g) where
  hom := eqToHom (G.wordHom_comp _ _ (weight a) (weight b) (weight c) _ (wordAct f) (wordAct g))
  inv := eqToHom (G.wordHom_comp _ _ (weight a) (weight b) (weight c) _ (wordAct f)
    (wordAct g)).symm
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- **The 2-functor `𝒜_{n+1} → 𝔅` defined by Khovanov–Lauda data** (universal property of the
presentation of Definition 4.1). -/
noncomputable def liftB : TwoKM k n Λ α pairing ⥤ᵖ B where
  obj a := G.X (weight a)
  map f := G.wordHom (word f) _ _ (wordAct f)
  map₂ η := liftBMap₂ hG η
  map₂_id f := rfl
  map₂_comp := by
    rintro a b f g h ⟨p⟩ ⟨q⟩
    exact interp_vcomp_of p q _ _ rfl _ (wordAct g) _
  mapId a := Iso.refl _
  mapComp {a b c} f g := liftBMapComp f g
  map₂_whisker_left := by
    rintro a b c f g h ⟨p⟩
    exact interp_whiskerLeft_of _ _ p _ _ rfl _ _ (weight b) (wordAct f) rfl (wordAct g) (wordAct h)
  map₂_whisker_right := by
    rintro a b c f g ⟨p⟩ h
    exact interp_whiskerRight_of _ p _ _ rfl _ _ (weight b) (wordAct f) (wordAct g) (wordAct h)
  map₂_associator := by
    intro a b c d f g h
    change G.interp k (.assoc _ _ _ _) _ _ rfl _ _ = _
    erw [interp_assoc_of _ _ _ _ _ _ rfl _ _ (weight b) (weight c) (wordAct f) (wordAct g)
      (wordAct h)]
    dsimp only [liftBMapComp]
    norm_eq
    rfl
  map₂_left_unitor := by
    intro a b f
    change G.interp k (.leftUnitor _ _) _ _ rfl _ _ = _
    erw [interp_leftUnitor]
    dsimp only [liftBMapComp, Iso.refl_hom]
    erw [id_whiskerRight]
    norm_eq
  map₂_right_unitor := by
    intro a b f
    change G.interp k (.rightUnitor _ _) _ _ rfl _ _ = _
    erw [interp_rightUnitor_of _ _ _ _ rfl _ (wordAct f) rfl]
    dsimp only [liftBMapComp, Iso.refl_hom]
    erw [whiskerLeft_id]
    norm_eq
    rfl

/-! ### Values on the generators -/

section Values

variable {a b b' c : TwoKM k n Λ α pairing}

@[simp] lemma liftB_obj (a : TwoKM k n Λ α pairing) : (liftB hG).obj a = G.X (weight a) := rfl

@[simp] lemma liftB_map_E (i : Fin n) (a b : TwoKM k n Λ α pairing) (h : weight a + α i = weight b) :
    (liftB hG).map (TwoKM.E i a b h) = G.E i (weight a) (weight b) h := rfl

@[simp] lemma liftB_map_F (i : Fin n) (a b : TwoKM k n Λ α pairing) (h : weight a - α i = weight b) :
    (liftB hG).map (TwoKM.F i a b h) =
      G.F i (weight a) (weight b) ((sub_eq_add_neg _ _).symm.trans h) := rfl

lemma liftB_mapId_hom (a : TwoKM k n Λ α pairing) : ((liftB hG).mapId a).hom = 𝟙 _ := rfl

@[simp] lemma liftB_map₂_x (i : Fin n) (h : weight a + α i = weight b) :
    (liftB hG).map₂ (TwoKM.x i h) = G.x i h := rfl

lemma liftB_map₂_τ (i j : Fin n) (h₁ : weight a + α j = weight b) (h₂ : weight b + α i = weight c)
    (h₃ : weight a + α i = weight b') (h₄ : weight b' + α j = weight c) :
    (liftB hG).map₂ (TwoKM.τ i j h₁ h₂ h₃ h₄) =
      ((liftB hG).mapComp _ _).hom ≫ G.τ i j h₁ h₂ h₃ h₄ ≫ ((liftB hG).mapComp _ _).inv := by
  change G.interp k (.cross i j _) _ _ rfl _ _ = _
  erw [interp_cross_of i j _ _ _ rfl _ _ h₁ h₂ h₃ h₄]
  rfl

lemma liftB_map₂_η (i : Fin n) (h₁ : weight a + α i = weight b) (h₂ : weight b - α i = weight a) :
    (liftB hG).map₂ (TwoKM.η i h₁ h₂) =
      ((liftB hG).mapId a).hom ≫ G.η i h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
        ((liftB hG).mapComp (TwoKM.E i a b h₁) (TwoKM.F i b a h₂)).inv := by
  change G.interp k (.cup i _) _ _ rfl _ _ = _
  erw [interp_cup_of i _ _ rfl _ _ h₁ ((sub_eq_add_neg _ _).symm.trans h₂)]
  rfl

lemma liftB_map₂_ε (i : Fin n) (h₁ : weight a - α i = weight b) (h₂ : weight b + α i = weight a) :
    (liftB hG).map₂ (TwoKM.ε i h₁ h₂) =
      ((liftB hG).mapComp _ _).hom ≫ G.ε i ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
        ((liftB hG).mapId a).inv := by
  change G.interp k (.cap i _) _ _ rfl _ _ = _
  erw [interp_cap_of i _ _ rfl _ _ ((sub_eq_add_neg _ _).symm.trans h₁) h₂]
  rfl

lemma liftB_map₂_σInv (i j : Fin n) (hij : i ≠ j) (h₁ : weight a + α j = weight b)
    (h₂ : weight b - α i = weight c) (h₃ : weight a - α i = weight b')
    (h₄ : weight b' + α j = weight c) :
    (liftB hG).map₂ (TwoKM.σInv i j hij h₁ h₂ h₃ h₄) =
      ((liftB hG).mapComp _ _).hom ≫
        G.σInv i j hij h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
          ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫ ((liftB hG).mapComp _ _).inv := by
  change G.interp k (.sigmaInv i j hij _) _ _ rfl _ _ = _
  erw [interp_sigmaInv_of i j hij _ _ _ rfl _ _ h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
    ((sub_eq_add_neg _ _).symm.trans h₃) h₄]
  rfl

lemma liftB_map₂_ρInv (i : Fin n) (h₁ : weight a + α i = weight b)
    (h₂ : weight b - α i = weight a) (h₃ : weight a - α i = weight b')
    (h₄ : weight b' + α i = weight a) :
    (liftB hG).map₂ (TwoKM.ρInv i h₁ h₂ h₃ h₄) =
      ((liftB hG).mapComp _ _).hom ≫
        G.ρInv i h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
          ((sub_eq_add_neg _ _).symm.trans h₃) h₄ ≫ ((liftB hG).mapComp _ _).inv := by
  change G.interp k (.rhoInv i _) _ _ rfl _ _ = _
  erw [interp_rhoInv_of i _ _ _ rfl _ _ h₁ ((sub_eq_add_neg _ _).symm.trans h₂)
    ((sub_eq_add_neg _ _).symm.trans h₃) h₄]
  rfl

lemma liftB_map₂_ρInvPos (i : Fin n) (m : ℕ) (hm : m < (pairing (weight a) i).toNat)
    (h₁ : weight a - α i = weight b) (h₂ : weight b + α i = weight a) :
    (liftB hG).map₂ (TwoKM.ρInvPos i m hm h₁ h₂) =
      ((liftB hG).mapId a).hom ≫ G.ρInvPos i m hm ((sub_eq_add_neg _ _).symm.trans h₁) h₂ ≫
        ((liftB hG).mapComp (TwoKM.F i a b h₁) (TwoKM.E i b a h₂)).inv := by
  change G.interp k (.rhoInvPos i (weight a) m hm) (weight a) (weight a) rfl (wordAct (𝟙 a))
    (wordAct (TwoKM.F i a b h₁ ≫ TwoKM.E i b a h₂)) = _
  erw [interp_rhoInvPos_of i _ m hm _ rfl _ _ ((sub_eq_add_neg _ _).symm.trans h₁) h₂]
  rfl

lemma liftB_map₂_ρInvNeg (i : Fin n) (m : ℕ) (hm : m < (-pairing (weight a) i).toNat)
    (h₁ : weight a + α i = weight b) (h₂ : weight b - α i = weight a) :
    (liftB hG).map₂ (TwoKM.ρInvNeg i m hm h₁ h₂) =
      ((liftB hG).mapComp _ _).hom ≫ G.ρInvNeg i m hm h₁ ((sub_eq_add_neg _ _).symm.trans h₂) ≫
        ((liftB hG).mapId a).inv := by
  change G.interp k (.rhoInvNeg i (weight a) m hm) (weight a) (weight a) rfl
    (wordAct (TwoKM.E i a b h₁ ≫ TwoKM.F i b a h₂)) (wordAct (𝟙 a)) = _
  erw [interp_rhoInvNeg_of i _ m hm _ rfl _ _ h₁ ((sub_eq_add_neg _ _).symm.trans h₂)]
  rfl

end Values

/-! ### `k`-linearity -/

lemma liftB_map₂_add {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (liftB hG).map₂ (η + θ) = (liftB hG).map₂ η + (liftB hG).map₂ θ := by
  rcases η with ⟨p⟩; rcases θ with ⟨q⟩; rfl

lemma liftB_map₂_smul {a b : TwoKM k n Λ α pairing} {f g : a ⟶ b} (r : k) (η : f ⟶ g) :
    (liftB hG).map₂ (r • η) = r • (liftB hG).map₂ η := by
  rcases η with ⟨p⟩; rfl

/-- `liftB` on 2-morphisms, as a `k`-linear map. -/
noncomputable def liftBMap₂Linear {a b : TwoKM k n Λ α pairing} (f g : a ⟶ b) :
    (f ⟶ g) →ₗ[k] ((liftB hG).map f ⟶ (liftB hG).map g) where
  toFun := (liftB hG).map₂
  map_add' := liftB_map₂_add hG
  map_smul' := liftB_map₂_smul hG

end Pseudofunctor

/-! ### Landing in a locally full sub-bicategory -/

/-- If a class `P` of 1-morphisms of `𝔅` contains the identities, is closed under composition and
contains the images of the generating 1-morphisms `E_i 1_λ`, `F_i 1_λ`, then it contains the
image under `liftB hG` of every 1-morphism of `𝒜_{n+1}` (2-morphisms are not restricted: this is
the statement "the 2-functor lands in the locally full sub-bicategory defined by `P`"). -/
theorem liftB_map_mem (hG : G.IsKL) (P : ∀ {x y : B}, (x ⟶ y) → Prop) (hid : ∀ x : B, P (𝟙 x))
    (hcomp : ∀ {x y z : B} {f : x ⟶ y} {g : y ⟶ z}, P f → P g → P (f ≫ g))
    (hE : ∀ i a b h, P (G.E i a b h)) (hF : ∀ i a b h, P (G.F i a b h))
    {a b : TwoKM k n Λ α pairing} (f : a ⟶ b) : P ((liftB hG).map f) := by
  change P (G.wordHom (word f) _ _ (wordAct f))
  generalize wordAct f = hf
  generalize word f = W at hf ⊢
  generalize weight a = x at hf ⊢
  generalize weight b = y at hf ⊢
  induction W generalizing x y with
  | one => subst hf; exact hid _
  | E i => exact hE i x y hf
  | F i => exact hF i x y hf
  | comp U W ihU ihW => exact hcomp (ihW _ _ rfl) (ihU _ _ hf)

end KLData

end TwoKM

end CatSW

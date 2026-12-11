/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm52Data

/-!
# Theorem 5.2 (`thm:KL-2rep`), first sentence, part 4: words and the structural constructors

* `Θ`-lemmas: the bicategory structure of `𝒮Bim_0 = (SBimZero k m)ᵒᵖ` in terms of bimodules;
* `Ψ W a c h : 𝕍(W) ⊗ 1_a ≅ 1_c ⊗ G(W)` for every word `W` (`G(W) = G.wordHom W a c h`);
* the values of `Hofo` on the structural constructors, for an arbitrary `o : Option`.
-/

@[expose] public section

open CategoryTheory Limits Bicategory Opposite

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### The bicategory structure of `𝒮Bim_0` on bimodules -/

section Theta

variable {a b c d : Wt n}

@[simp] lemma Θ_id (f : Xo k m a ⟶ Xo k m b) : Θ (𝟙 f) = 𝟙 (Θo f) := rfl
@[simp] lemma Θ_comp {f g h : Xo k m a ⟶ Xo k m b} (η : f ⟶ g) (θ : g ⟶ h) : Θ (η ≫ θ) = Θ η ≫ Θ θ := rfl
lemma Θo_comp (f : Xo k m a ⟶ Xo k m b) (g : Xo k m b ⟶ Xo k m c) : Θo (f ≫ g) = Θo g ≫ Θo f := rfl
lemma Θo_id (a : Wt n) : Θo (𝟙 (Xo k m a)) = 𝟙 _ := rfl
@[simp] lemma Θ_whiskerLeft (f : Xo k m a ⟶ Xo k m b) {g h : Xo k m b ⟶ Xo k m c} (η : g ⟶ h) :
    Θ (f ◁ η) = Θ η ▷ Θo f := rfl
@[simp] lemma Θ_whiskerRight {f g : Xo k m a ⟶ Xo k m b} (η : f ⟶ g) (h : Xo k m b ⟶ Xo k m c) :
    Θ (η ▷ h) = Θo h ◁ Θ η := rfl
@[simp] lemma Θ_assoc_hom (f : Xo k m a ⟶ Xo k m b) (g : Xo k m b ⟶ Xo k m c) (h : Xo k m c ⟶ Xo k m d) :
    Θ (α_ f g h).hom = (α_ (Θo h) (Θo g) (Θo f)).inv := rfl
@[simp] lemma Θ_assoc_inv (f : Xo k m a ⟶ Xo k m b) (g : Xo k m b ⟶ Xo k m c) (h : Xo k m c ⟶ Xo k m d) :
    Θ (α_ f g h).inv = (α_ (Θo h) (Θo g) (Θo f)).hom := rfl
@[simp] lemma Θ_leftUnitor_hom (f : Xo k m a ⟶ Xo k m b) : Θ (λ_ f).hom = (ρ_ (Θo f)).hom := rfl
@[simp] lemma Θ_leftUnitor_inv (f : Xo k m a ⟶ Xo k m b) : Θ (λ_ f).inv = (ρ_ (Θo f)).inv := rfl
@[simp] lemma Θ_rightUnitor_hom (f : Xo k m a ⟶ Xo k m b) : Θ (ρ_ f).hom = (λ_ (Θo f)).hom := rfl
@[simp] lemma Θ_rightUnitor_inv (f : Xo k m a ⟶ Xo k m b) : Θ (ρ_ f).inv = (λ_ (Θo f)).inv := rfl
@[simp] lemma Θ_eqToHom {f g : Xo k m a ⟶ Xo k m b} (e : f = g) :
    Θ (eqToHom e) = eqToHom (congrArg Θo e) := by subst e; rfl
@[simp] lemma Θ_zero {f g : Xo k m a ⟶ Xo k m b} : Θ (0 : f ⟶ g) = 0 := rfl
@[simp] lemma Θ_add {f g : Xo k m a ⟶ Xo k m b} (η θ : f ⟶ g) : Θ (η + θ) = Θ η + Θ θ := rfl
@[simp] lemma Θ_smul {f g : Xo k m a ⟶ Xo k m b} (c : k) (η : f ⟶ g) : Θ (c • η) = c • Θ η := rfl
@[simp] lemma Θ_neg {f g : Xo k m a ⟶ Xo k m b} (η : f ⟶ g) : Θ (-η) = -Θ η := rfl
@[simp] lemma Θ_sub {f g : Xo k m a ⟶ Xo k m b} (η θ : f ⟶ g) : Θ (η - θ) = Θ η - Θ θ := rfl
lemma Θ_sum {f g : Xo k m a ⟶ Xo k m b} {ι : Type*} (s : Finset ι) (η : ι → (f ⟶ g)) :
    Θ (∑ i ∈ s, η i) = ∑ i ∈ s, Θ (η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Θ_add, ih]

end Theta

omit [CommRing k] in
lemma wl_add {k : Type u} [CommRing k] {A B C : GrAlg k} (f : A ⟶ B) {g h : B ⟶ C}
    (η θ : g ⟶ h) : f ◁ (η + θ) = f ◁ η + f ◁ θ :=
  PreadditiveBicategory.whiskerLeft_add f η θ

omit [CommRing k] in
lemma wl_smul {k : Type u} [CommRing k] {A B C : GrAlg k} (f : A ⟶ B) {g h : B ⟶ C} (c : k)
    (η : g ⟶ h) : f ◁ (c • η) = c • f ◁ η :=
  LinearBicategory.whiskerLeft_smul f c η

omit [CommRing k] in
lemma wr_add {k : Type u} [CommRing k] {A B C : GrAlg k} {f g : A ⟶ B} (η θ : f ⟶ g) (h : B ⟶ C) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h :=
  PreadditiveBicategory.add_whiskerRight η θ h

omit [CommRing k] in
lemma wr_smul {k : Type u} [CommRing k] {A B C : GrAlg k} {f g : A ⟶ B} (c : k) (η : f ⟶ g)
    (h : B ⟶ C) : (c • η) ▷ h = c • η ▷ h :=
  LinearBicategory.smul_whiskerRight c η h

/-! ### Generic coherence steps (in an arbitrary bicategory) -/

section Generic

variable {𝔅 : Type*} [Bicategory 𝔅] {x a b c d : 𝔅}

lemma comp_wl_comp {y z : 𝔅} (f : x ⟶ y) {g h i : y ⟶ z} {Y : x ⟶ z} (X : Y ⟶ f ≫ g)
    (η : g ⟶ h) (θ : h ⟶ i) : X ≫ f ◁ (η ≫ θ) = (X ≫ f ◁ η) ≫ f ◁ θ := by
  simp

lemma Ψcg_hom {U W : x ⟶ x} {Pa : x ⟶ a} {Pb : x ⟶ b} {Pc : x ⟶ c} {PU : c ⟶ b} {PW : b ⟶ a}
    (eU : U ≫ Pb ≅ Pc ≫ PU) (eW : W ≫ Pa ≅ Pb ≫ PW) :
    (Ψcg eU eW).hom = (α_ U W Pa).hom ≫ U ◁ eW.hom ≫ (α_ U Pb PW).inv ≫ eU.hom ▷ PW ≫
      (α_ Pc PU PW).hom := rfl

/-- Step for `1 ⊗ θ` on the right (TwoKM `whiskerLeft`). -/
lemma step_whiskerLeft {U W W' : x ⟶ x} {Pa : x ⟶ a} {Pb : x ⟶ b} {Pc : x ⟶ c} {PU : b ⟶ a}
    {PW PW' : c ⟶ b} (eU : U ≫ Pa ≅ Pb ≫ PU) (eW : W ≫ Pb ≅ Pc ≫ PW) (eW' : W' ≫ Pb ≅ Pc ≫ PW')
    (θ : PW ⟶ PW') (Hp : W ≫ Pb ⟶ W' ≫ Pb) (H : (W ≫ U) ≫ Pa ⟶ (W' ≫ U) ≫ Pa)
    (ih : eW.hom ≫ Pc ◁ θ = Hp ≫ eW'.hom)
    (hH : (α_ W U Pa).hom ≫ W ◁ eU.hom ≫ (α_ W Pb PU).inv ≫ Hp ▷ PU =
      H ≫ (α_ W' U Pa).hom ≫ W' ◁ eU.hom ≫ (α_ W' Pb PU).inv) :
    (Ψcg eW eU).hom ≫ Pc ◁ (θ ▷ PU) = H ≫ (Ψcg eW' eU).hom := by
  simp only [Ψcg_hom, Category.assoc]
  rw [← associator_naturality_middle, ← comp_whiskerRight_assoc, ih, comp_whiskerRight_assoc,
    reassoc_of% hH]

/-- Step for `θ ⊗ 1` on the left (TwoKM `whiskerRight`). -/
lemma step_whiskerRight {U W W' : x ⟶ x} {Pa : x ⟶ a} {Pb : x ⟶ b} {Pc : x ⟶ c} {PU : c ⟶ b}
    {PW PW' : b ⟶ a} (eU : U ≫ Pb ≅ Pc ≫ PU) (eW : W ≫ Pa ≅ Pb ≫ PW) (eW' : W' ≫ Pa ≅ Pb ≫ PW')
    (θ : PW ⟶ PW') (Hp : W ≫ Pa ⟶ W' ≫ Pa) (ih : eW.hom ≫ Pb ◁ θ = Hp ≫ eW'.hom) :
    (Ψcg eU eW).hom ≫ Pc ◁ (PU ◁ θ) =
      ((α_ U W Pa).hom ≫ U ◁ Hp ≫ (α_ U W' Pa).inv) ≫ (Ψcg eU eW').hom := by
  simp only [Ψcg_hom, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc, ← Bicategory.whiskerLeft_comp_assoc, ih,
    Bicategory.whiskerLeft_comp_assoc]
  simp only [Iso.inv_hom_id_assoc]

lemma step_assoc {f g h : x ⟶ x} {Pa : x ⟶ a} {Pb : x ⟶ b} {Pc : x ⟶ c} {Pd : x ⟶ d}
    {Pf : b ⟶ a} {Pg : c ⟶ b} {Ph : d ⟶ c} (ef : f ≫ Pa ≅ Pb ≫ Pf) (eg : g ≫ Pb ≅ Pc ≫ Pg)
    (eh : h ≫ Pc ≅ Pd ≫ Ph) :
    (Ψcg eh (Ψcg eg ef)).hom ≫ Pd ◁ (α_ Ph Pg Pf).inv =
      (α_ h g f).inv ▷ Pa ≫ (Ψcg (Ψcg eh eg) ef).hom := by
  simp only [Ψcg_hom]
  bicategory

lemma step_assocInv {f g h : x ⟶ x} {Pa : x ⟶ a} {Pb : x ⟶ b} {Pc : x ⟶ c} {Pd : x ⟶ d}
    {Pf : b ⟶ a} {Pg : c ⟶ b} {Ph : d ⟶ c} (ef : f ≫ Pa ≅ Pb ≫ Pf) (eg : g ≫ Pb ≅ Pc ≫ Pg)
    (eh : h ≫ Pc ≅ Pd ≫ Ph) :
    (Ψcg (Ψcg eh eg) ef).hom ≫ Pd ◁ (α_ Ph Pg Pf).hom =
      (α_ h g f).hom ▷ Pa ≫ (Ψcg eh (Ψcg eg ef)).hom := by
  simp only [Ψcg_hom]
  bicategory

/-- The isomorphism for the empty word. -/
def Ψ1g (Pa : x ⟶ a) : 𝟙 x ≫ Pa ≅ Pa ≫ 𝟙 a := λ_ _ ≪≫ (ρ_ _).symm

lemma step_leftUnitor {f : x ⟶ x} {Pa : x ⟶ a} {Pd : x ⟶ d} {Pf : d ⟶ a}
    (ef : f ≫ Pa ≅ Pd ≫ Pf) :
    (Ψcg ef (Ψ1g Pa)).hom ≫ Pd ◁ (ρ_ Pf).hom = (ρ_ f).hom ▷ Pa ≫ ef.hom := by
  simp only [Ψcg_hom, Ψ1g, Iso.trans_hom, Iso.symm_hom]
  bicategory

lemma step_leftUnitorInv {f : x ⟶ x} {Pa : x ⟶ a} {Pd : x ⟶ d} {Pf : d ⟶ a}
    (ef : f ≫ Pa ≅ Pd ≫ Pf) :
    ef.hom ≫ Pd ◁ (ρ_ Pf).inv = (ρ_ f).inv ▷ Pa ≫ (Ψcg ef (Ψ1g Pa)).hom := by
  simp only [Ψcg_hom, Ψ1g, Iso.trans_hom, Iso.symm_hom]
  bicategory

lemma step_rightUnitor {f : x ⟶ x} {Pa : x ⟶ a} {Pd : x ⟶ d} {Pf : d ⟶ a}
    (ef : f ≫ Pa ≅ Pd ≫ Pf) :
    (Ψcg (Ψ1g Pd) ef).hom ≫ Pd ◁ (λ_ Pf).hom = (λ_ f).hom ▷ Pa ≫ ef.hom := by
  simp only [Ψcg_hom, Ψ1g, Iso.trans_hom, Iso.symm_hom]
  bicategory

lemma step_rightUnitorInv {f : x ⟶ x} {Pa : x ⟶ a} {Pd : x ⟶ d} {Pf : d ⟶ a}
    (ef : f ≫ Pa ≅ Pd ≫ Pf) :
    ef.hom ≫ Pd ◁ (λ_ Pf).inv = (λ_ f).inv ▷ Pa ≫ (Ψcg (Ψ1g Pd) ef).hom := by
  simp only [Ψcg_hom, Ψ1g, Iso.trans_hom, Iso.symm_hom]
  bicategory

end Generic

/-! ### Words -/

variable [IsDomain k]

variable (k m) in
/-- **`𝕍(W) ⊗ 1_a ≅ 1_c ⊗ G(W)`**: the canonical (degree `0`) isomorphism between the global
word bimodule restricted to the weight `a` and the image under `G` of the word `W`, inflated to
`AA`. -/
noncomputable def Ψ : (W : Word (Fin n)) → (a c : Wt n) → (h : actW W a = c) →
    (wordB k m W ≫ Pwo k (cw m a) ≅ Pwo k (cw m c) ≫ Θo ((G k n m).wordHom W a c h))
  | .one, a, c, h => by subst h; exact Ψ1 a
  | .E i, a, c, h => ΨE i a c h
  | .F i, a, c, h => ΨF i a c h
  | .comp U W, a, c, h => Ψc (Ψ U (actW W a) c h) (Ψ W a (actW W a) rfl)

lemma Ψ_comp (U W : Word (Fin n)) (a c : Wt n) (h : actW U (actW W a) = c) :
    Ψ k m (.comp U W) a c h = Ψc (Ψ k m U (actW W a) c h) (Ψ k m W a (actW W a) rfl) := rfl

lemma Ψ_one (a : Wt n) : Ψ k m .one a a rfl = Ψ1 a := rfl

/-- Moving the intermediate weight of a composite word. -/
lemma Ψc_mid (U W : Word (Fin n)) {a' c mm mm' : Wt n} (e : mm = mm')
    (h₁ : actW W a' = mm) (h₂ : actW U mm = c) (h₁' : actW W a' = mm') (h₂' : actW U mm' = c) :
    (Ψc (Ψ k m U mm c h₂) (Ψ k m W a' mm h₁)).hom ≫ Pwo k (cw m c) ◁
      eqToHom (congrArg Θo ((G k n m).wordHom_mid U W e h₁ h₂ h₁' h₂')) =
    (Ψc (Ψ k m U mm' c h₂') (Ψ k m W a' mm' h₁')).hom := by
  subst e
  have e1 : h₁ = h₁' := rfl
  have e2 : h₂ = h₂' := rfl
  subst e1 e2
  erw [eqToHom_refl, Bicategory.whiskerLeft_id, Category.comp_id]

/-! ### `Hofo` on the structural constructors -/

section HofoStruct

variable {a : Wt n}

omit [IsDomain k] in
lemma eq_of_none_src {S : AA k n m ⟶ AA k n m} {X : AA k n m ⟶ Ob k m (none : Option (WeakComp n m))}
    (f g : S ≫ Pwo k (none : Option (WeakComp n m)) ⟶ X) : f = g :=
  (isZero_comp_zeroObj S).eq_of_src _ _

lemma ho_cw {a a' : Wt n} (ha : a = a') : ∀ μ : WeakComp n m, cw m a' = some μ → ofComp μ = a :=
  fun _ e => (cw_eq_some.1 e).trans ha.symm

lemma Hofo_id (W : Word (Fin n)) (o : Option (WeakComp n m))
    (ho : ∀ μ, o = some μ → ofComp μ = a) :
    Hofo k (TwoKM.Pre.id a W : PreV k n a W W) o = 𝟙 _ := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_id W μ (ho μ rfl)

lemma Hofo_vcomp {W₁ W₂ W₃ : Word (Fin n)} (p : PreV k n a W₁ W₂) (q : PreV k n a W₂ W₃)
    (o : Option (WeakComp n m)) : Hofo k (p.vcomp q) o = Hofo k p o ≫ Hofo k q o := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_vcomp p q μ

lemma Hofo_zero (W W' : Word (Fin n)) (o : Option (WeakComp n m)) :
    Hofo k (TwoKM.Pre.zero a W W' : PreV k n a W W') o = 0 := by
  cases o with
  | none => rfl
  | some μ => exact Hof_zero W W' μ

lemma Hofo_add {W W' : Word (Fin n)} (p q : PreV k n a W W') (o : Option (WeakComp n m)) :
    Hofo k (p.add q) o = Hofo k p o + Hofo k q o := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_add p q μ

lemma Hofo_smul {W W' : Word (Fin n)} (c : k) (p : PreV k n a W W') (o : Option (WeakComp n m)) :
    Hofo k (p.smul c) o = c • Hofo k p o := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_smul c p μ

lemma Hofo_whiskerRight {W W' : Word (Fin n)} (U : Word (Fin n)) (p : PreV k n a W W')
    (o : Option (WeakComp n m)) :
    Hofo k (TwoKM.Pre.whiskerRight U p) o =
      (α_ (wordB k m U) (wordB k m W) (Pwo k o)).hom ≫ wordB k m U ◁ Hofo k p o ≫
        (α_ (wordB k m U) (wordB k m W') (Pwo k o)).inv := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_whiskerRight U p μ

lemma Hof_whiskerLeft' {b : Wt n} {W W' : Word (Fin n)} (U : Word (Fin n))
    (hU : a + U.shift Vmn.α = b) (p : PreV k n b W W') (μ ν : WeakComp n m) (e₁ : ofComp μ = a)
    (e₂ : ofComp ν = b) {P : Rinv k m (L ν) ⟶ Rinv k m (L μ)}
    (e : wordB k m U ≫ Pw k μ ≅ Pw k ν ≫ P) :
    (α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫ wordB k m W ◁ e.hom ≫
        (α_ (wordB k m W) (Pw k ν) P).inv ≫ Hof p ν ▷ P =
      Hof (TwoKM.Pre.whiskerLeft U hU p) μ ≫ (α_ (wordB k m W') (wordB k m U) (Pw k μ)).hom ≫
        wordB k m W' ◁ e.hom ≫ (α_ (wordB k m W') (Pw k ν) P).inv := by
  have key := Hof_whiskerLeft U hU p μ ν e₁ e₂
  rw [real_via (Hof p ν) e] at key
  calc _ = ((α_ (wordB k m W) (wordB k m U) (Pw k μ)).hom ≫
        (wordB k m W ◁ e.hom ≫ (α_ (wordB k m W) (Pw k ν) P).inv ≫ Hof p ν ▷ P ≫
          (α_ (wordB k m W') (Pw k ν) P).hom ≫ wordB k m W' ◁ e.inv) ≫
        (α_ (wordB k m W') (wordB k m U) (Pw k μ)).inv) ≫
        (α_ (wordB k m W') (wordB k m U) (Pw k μ)).hom ≫ wordB k m W' ◁ e.hom ≫
          (α_ (wordB k m W') (Pw k ν) P).inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
          Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [key]; rfl

lemma Hofo_whiskerLeft {b : Wt n} {W W' : Word (Fin n)} (U : Word (Fin n))
    (hU : a + U.shift Vmn.α = b) (p : PreV k n b W W') (oa ob : Option (WeakComp n m))
    (hoa : ∀ μ, oa = some μ → ofComp μ = a) (hob : ∀ ν, ob = some ν → ofComp ν = b)
    (hconc : ConcO (wordB k m U ≫ Pwo k oa) ob) {P : Ob k m ob ⟶ Ob k m oa}
    (e : wordB k m U ≫ Pwo k oa ≅ Pwo k ob ≫ P) :
    (α_ (wordB k m W) (wordB k m U) (Pwo k oa)).hom ≫ wordB k m W ◁ e.hom ≫
        (α_ (wordB k m W) (Pwo k ob) P).inv ≫ Hofo k p ob ▷ P =
      Hofo k (TwoKM.Pre.whiskerLeft U hU p) oa ≫ (α_ (wordB k m W') (wordB k m U) (Pwo k oa)).hom ≫
        wordB k m W' ◁ e.hom ≫ (α_ (wordB k m W') (Pwo k ob) P).inv := by
  cases oa with
  | none => exact eq_of_none_src _ _
  | some μ =>
    cases ob with
    | none =>
      have hz : IsZero ((wordB k m W ≫ wordB k m U) ≫ Pw k μ) :=
        IsZero.of_iso (SBim0.isZero_comp_right _ (ConcO.isZero hconc)) (α_ _ _ _)
      exact hz.eq_of_src _ _
    | some ν => exact Hof_whiskerLeft' U hU p μ ν (hoa μ rfl) (hob ν rfl) e

lemma Hofo_assoc (f g h : Word (Fin n)) (o : Option (WeakComp n m))
    (ho : ∀ μ, o = some μ → ofComp μ = a) :
    Hofo k (TwoKM.Pre.assoc a f g h : PreV k n a _ _) o =
      (α_ (wordB k m h) (wordB k m g) (wordB k m f)).inv ▷ Pwo k o := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_assoc f g h μ (ho μ rfl)

lemma Hofo_assocInv (f g h : Word (Fin n)) (o : Option (WeakComp n m))
    (ho : ∀ μ, o = some μ → ofComp μ = a) :
    Hofo k (TwoKM.Pre.assocInv a f g h : PreV k n a _ _) o =
      (α_ (wordB k m h) (wordB k m g) (wordB k m f)).hom ▷ Pwo k o := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_assocInv f g h μ (ho μ rfl)

lemma Hofo_leftUnitor (f : Word (Fin n)) (o : Option (WeakComp n m))
    (ho : ∀ μ, o = some μ → ofComp μ = a) :
    Hofo k (TwoKM.Pre.leftUnitor a f : PreV k n a _ _) o = (ρ_ (wordB k m f)).hom ▷ Pwo k o := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_leftUnitor f μ (ho μ rfl)

lemma Hofo_leftUnitorInv (f : Word (Fin n)) (o : Option (WeakComp n m))
    (ho : ∀ μ, o = some μ → ofComp μ = a) :
    Hofo k (TwoKM.Pre.leftUnitorInv a f : PreV k n a _ _) o =
      (ρ_ (wordB k m f)).inv ▷ Pwo k o := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_leftUnitorInv f μ (ho μ rfl)

lemma Hofo_rightUnitor (f : Word (Fin n)) (o : Option (WeakComp n m))
    (ho : ∀ μ, o = some μ → ofComp μ = a) :
    Hofo k (TwoKM.Pre.rightUnitor a f : PreV k n a _ _) o =
      (λ_ (wordB k m f)).hom ▷ Pwo k o := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_rightUnitor f μ (ho μ rfl)

lemma Hofo_rightUnitorInv (f : Word (Fin n)) (o : Option (WeakComp n m))
    (ho : ∀ μ, o = some μ → ofComp μ = a) :
    Hofo k (TwoKM.Pre.rightUnitorInv a f : PreV k n a _ _) o =
      (λ_ (wordB k m f)).inv ▷ Pwo k o := by
  cases o with
  | none => exact eq_of_none_src _ _
  | some μ => exact Hof_rightUnitorInv f μ (ho μ rfl)

end HofoStruct

end Thm52

end CatSW

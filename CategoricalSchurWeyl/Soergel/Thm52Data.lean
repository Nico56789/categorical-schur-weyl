/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.Thm52Hof

/-!
# Theorem 5.2 (`thm:KL-2rep`), first sentence, part 3: the assignments of §5.2 as
Khovanov–Lauda data in `𝒮Bim_0`

Paper, `paper/main.tex` l. 2047–2100 (§5.2, `sec:KL-action`): the assignments

* `λ ↦ R^{L(μ)}` if `λ = ofComp μ` is in the support, `λ ↦ 0` otherwise;
* `E_i 1_λ ↦ E_i(μ){μ_{i+1} - 1}`, `F_i 1_λ ↦ F_i(μ){μ_i - 1}` (and `0` if the target weight
  leaves the support), here `VWo … (.E i)`, `VWo … (.F i)`, i.e. the weight pieces
  `1_{μ'} 𝕍(E_i) 1_μ` of the global bimodules (`VW_E_iso`, `VW_F_iso` of Thm69Bim.lean identify
  them, in degree `0`, with the paper's shifted bimodules);
* the dot, the crossing, the cup and the cap: the weight-`μ` parts of the global maps `xGlobal`
  (multiplication by `ξ_i`), `τKL` (the Khovanov–Lauda formulas, `tauGlobal`), `cupGlobal`,
  `capGlobal` (`Hofo_dot`, `Hofo_cross`, `Hofo_cup`, `Hofo_cap`, `G_x_spec`, …);
* the generators added for the inversion relations: the entries of the inverses of the images of
  `σ_ij` and `ρ_{i,λ}` (which exist: they are realized by the inverses on `𝒱_{m,n}`,
  `theorem_5_2`, via `Hof`).

These are packaged as `G : TwoKM.KLData Vmn.α Vmn.pairing (SBimZero k m)ᵒᵖ`.  Every 2-cell is
defined uniformly as `cellOf eS eS' H`: the unique bimodule map whose "inflation"
`1_{μ'} ⊗ -` is `H : 𝕍(W)1_μ ⟶ 𝕍(W')1_μ` conjugated by the canonical isomorphisms
`𝕍(W) ⊗ 1_μ ≅ 1_{μ'} ⊗ (image of W)` (`ΨE`, `ΨF`, `Ψ1`, `Ψc`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory Opposite

namespace CatSW

universe u

namespace Thm52

open Vmn GrBimod WeakComp

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### 1-morphisms -/

lemma is1Mor_VWo (oa ob : Option (WeakComp n m)) (W : Word (Fin n))
    (hW : ∀ μ ν : WeakComp n m, IsSingSoergel k m (L ν) (L μ) (VW k m μ ν W)) :
    SBim0.Is1Mor k m (ob.map L) (oa.map L) (VWo k m oa ob W) := by
  cases oa with
  | none => exact SBim0.Is1Mor.of_none_right _
  | some μ =>
    cases ob with
    | none => exact SBim0.Is1Mor.of_none_left _
    | some ν => exact hW μ ν

lemma isSingSoergel_VW_E (i : Fin n) (μ ν : WeakComp n m) :
    IsSingSoergel k m (L ν) (L μ) (VW k m μ ν (.E i)) := by
  by_cases hs : StepRel i μ ν
  · exact IsSingSoergel.of_iso ((isSingSoergel_Bim μ ν).shift _) (VW_E_iso hs)
      (VW_E_iso_hom_isHomogeneous hs)
  · exact IsSingSoergel.of_isZero (VW_E_isZero hs)

lemma isSingSoergel_VW_F (i : Fin n) (μ ν : WeakComp n m) :
    IsSingSoergel k m (L ν) (L μ) (VW k m μ ν (.F i)) := by
  by_cases hs : StepRel i ν μ
  · exact IsSingSoergel.of_iso ((isSingSoergel_Bim μ ν).shift _) (VW_F_iso hs)
      (VW_F_iso_hom_isHomogeneous hs)
  · exact IsSingSoergel.of_isZero (VW_F_isZero hs)

variable (k m) in
/-- The paper's `𝒮Bim_0`: the 1-cell opposite of `SBimZero k m` (Thm52SBim.lean). -/
abbrev SB := (SBimZero k m)ᵒᵖ

variable (k m) in
/-- The object of `𝒮Bim_0` attached to a weight. -/
noncomputable abbrev Xo (a : Wt n) : SB k m := op (((cw m a).map L : Option _) : SBimZero k m)

variable (k m) in
/-- The 1-morphism `X a ⟶ X b` of `𝒮Bim_0` given by the bimodule `VWo (cw a) (cw b) W`. -/
noncomputable def hom1 (a b : Wt n) (W : Word (Fin n))
    (hW : ∀ μ ν : WeakComp n m, IsSingSoergel k m (L ν) (L μ) (VW k m μ ν W)) :
    Xo k m a ⟶ Xo k m b :=
  Quiver.Hom.op (⟨VWo k m (cw m a) (cw m b) W, is1Mor_VWo _ _ W hW⟩ :
    SBimZero.Hom1 k m ((cw m b).map L) ((cw m a).map L))

/-- The underlying bimodule of a 1-morphism `X a ⟶ X b` of `𝒮Bim_0` (an
`(R^{L(b)}, R^{L(a)})`-bimodule). -/
noncomputable def Θo {a b : Wt n} (f : Xo k m a ⟶ Xo k m b) : Ob k m (cw m b) ⟶ Ob k m (cw m a) :=
  f.unop.obj

/-- The underlying bimodule map of a 2-morphism of `𝒮Bim_0`. -/
noncomputable def Θ {a b : Wt n} {f g : Xo k m a ⟶ Xo k m b} (η : f ⟶ g) : Θo f ⟶ Θo g :=
  η.unop2.hom

/-- A 2-morphism of `𝒮Bim_0` from a bimodule map. -/
noncomputable def mk2 {a b : Wt n} {f g : Xo k m a ⟶ Xo k m b} (t : Θo f ⟶ Θo g) : f ⟶ g :=
  _root_.Bicategory.Opposite.Hom2.op2' (ObjectProperty.homMk t)

@[simp] lemma Θ_mk2 {a b : Wt n} {f g : Xo k m a ⟶ Xo k m b} (t : Θo f ⟶ Θo g) :
    Θ (mk2 t) = t := rfl

lemma Θ_injective {a b : Wt n} {f g : Xo k m a ⟶ Xo k m b} {η θ : f ⟶ g} (h : Θ η = Θ θ) :
    η = θ := by
  rcases η with ⟨η⟩; rcases θ with ⟨θ⟩
  congr 1
  exact ObjectProperty.hom_ext _ h

variable (k m) in
/-- The image `E_i 1_a : X a ⟶ X b` (`b = a + α_i`). -/
noncomputable def Eo (i : Fin n) (a b : Wt n) : Xo k m a ⟶ Xo k m b :=
  hom1 k m a b (.E i) (fun μ ν => isSingSoergel_VW_E i μ ν)

variable (k m) in
/-- The image `F_i 1_a : X a ⟶ X b` (`b = a - α_i`). -/
noncomputable def Fo (i : Fin n) (a b : Wt n) : Xo k m a ⟶ Xo k m b :=
  hom1 k m a b (.F i) (fun μ ν => isSingSoergel_VW_F i μ ν)

/-! ### The canonical isomorphisms `𝕍(W) ⊗ 1_μ ≅ 1_{μ'} ⊗ (image of W)` -/

/-- For `E_i 1_a`. -/
noncomputable def ΨE (i : Fin n) (a b : Wt n) (h : a + Vmn.α i = b) :
    wordB k m (.E i) ≫ Pwo k (cw m a) ≅ Pwo k (cw m b) ≫ Θo (Eo k m i a b) :=
  ΨWo (.E i) (cw m a) (cw m b) (concO_word_Pwo (.E i) h)

/-- For `F_i 1_a`. -/
noncomputable def ΨF (i : Fin n) (a b : Wt n) (h : a + -Vmn.α i = b) :
    wordB k m (.F i) ≫ Pwo k (cw m a) ≅ Pwo k (cw m b) ≫ Θo (Fo k m i a b) :=
  ΨWo (.F i) (cw m a) (cw m b) (concO_word_Pwo (.F i) h)

/-- For the identity `1_a`. -/
noncomputable def Ψ1 (a : Wt n) :
    wordB k m .one ≫ Pwo k (cw m a) ≅ Pwo k (cw m a) ≫ Θo (𝟙 (Xo k m a)) :=
  λ_ _ ≪≫ (ρ_ _).symm

/-- (Generic) the isomorphism for a composite, in an arbitrary bicategory. -/
def Ψcg {𝔅 : Type*} [Bicategory 𝔅] {x a b c : 𝔅} {U W : x ⟶ x} {Pa : x ⟶ a} {Pb : x ⟶ b}
    {Pc : x ⟶ c} {PU : c ⟶ b} {PW : b ⟶ a} (eU : U ≫ Pb ≅ Pc ≫ PU) (eW : W ≫ Pa ≅ Pb ≫ PW) :
    (U ≫ W) ≫ Pa ≅ Pc ≫ (PU ≫ PW) :=
  α_ _ _ _ ≪≫ whiskerLeftIso U eW ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso eU PW ≪≫ α_ _ _ _

/-- For a composite. -/
noncomputable def Ψc {oa ob oc : Option (WeakComp n m)} {U W : Word (Fin n)}
    {PU : Ob k m oc ⟶ Ob k m ob} {PW : Ob k m ob ⟶ Ob k m oa}
    (eU : wordB k m U ≫ Pwo k ob ≅ Pwo k oc ≫ PU) (eW : wordB k m W ≫ Pwo k oa ≅ Pwo k ob ≫ PW) :
    wordB k m (.comp U W) ≫ Pwo k oa ≅ Pwo k oc ≫ (PU ≫ PW) :=
  Ψcg eU eW

lemma Ψc_hom {oa ob oc : Option (WeakComp n m)} {U W : Word (Fin n)}
    {PU : Ob k m oc ⟶ Ob k m ob} {PW : Ob k m ob ⟶ Ob k m oa}
    (eU : wordB k m U ≫ Pwo k ob ≅ Pwo k oc ≫ PU) (eW : wordB k m W ≫ Pwo k oa ≅ Pwo k ob ≫ PW) :
    (Ψc eU eW).hom = (α_ (wordB k m U) (wordB k m W) (Pwo k oa)).hom ≫ wordB k m U ◁ eW.hom ≫
      (α_ (wordB k m U) (Pwo k ob) PW).inv ≫ eU.hom ▷ PW ≫ (α_ (Pwo k oc) PU PW).hom := rfl

lemma Ψ1_hom (a : Wt n) :
    (Ψ1 (k := k) (m := m) a).hom = (λ_ (Pwo k (cw m a))).hom ≫ (ρ_ (Pwo k (cw m a))).inv := rfl

/-- The unique bimodule map `P ⟶ Q` whose inflation `1_{oc} ⊗ -` is `H`, conjugated by `eS`,
`eS'`. -/
noncomputable def cellOf {oa oc : Option (WeakComp n m)} {S S' : AA k n m ⟶ AA k n m}
    {P Q : Ob k m oc ⟶ Ob k m oa} (eS : S ≫ Pwo k oa ≅ Pwo k oc ≫ P)
    (eS' : S' ≫ Pwo k oa ≅ Pwo k oc ≫ Q) (H : S ≫ Pwo k oa ⟶ S' ≫ Pwo k oa) : P ⟶ Q :=
  descO oc (eS.inv ≫ H ≫ eS'.hom)

lemma cellOf_spec {oa oc : Option (WeakComp n m)} {S S' : AA k n m ⟶ AA k n m}
    {P Q : Ob k m oc ⟶ Ob k m oa} (eS : S ≫ Pwo k oa ≅ Pwo k oc ≫ P)
    (eS' : S' ≫ Pwo k oa ≅ Pwo k oc ≫ Q) (H : S ≫ Pwo k oa ⟶ S' ≫ Pwo k oa) :
    eS.hom ≫ Pwo k oc ◁ cellOf eS eS' H = H ≫ eS'.hom := by
  rw [cellOf, whisker_descO, Iso.hom_inv_id_assoc]

/-! ### The Khovanov–Lauda data -/

variable [IsDomain k]

variable (k n m) in
/-- **The assignments of §5.2 of the paper** (`sec:KL-action`, l. 2047–2100) as Khovanov–Lauda
data in `𝒮Bim_0 = (SBimZero k m)ᵒᵖ`. -/
noncomputable abbrev G : TwoKM.KLData (Vmn.α (n := n)) Vmn.pairing (SB k m) where
  X a := Xo k m a
  E i a b _ := Eo k m i a b
  F i a b _ := Fo k m i a b
  x i {a b} h := mk2 (cellOf (ΨE i a b h) (ΨE i a b h)
    (Hofo k (TwoKM.Pre.dot i a : PreV k n a _ _) (cw m a)))
  τ i j {a b b' c} h₁ h₂ h₃ h₄ := mk2 (cellOf (Ψc (ΨE i b c h₂) (ΨE j a b h₁))
    (Ψc (ΨE j b' c h₄) (ΨE i a b' h₃))
    (Hofo k (TwoKM.Pre.cross i j a : PreV k n a _ _) (cw m a)))
  η i {a b} h₁ h₂ := mk2 (cellOf (Ψ1 a) (Ψc (ΨF i b a h₂) (ΨE i a b h₁))
    (Hofo k (TwoKM.Pre.cup i a : PreV k n a _ _) (cw m a)))
  ε i {a b} h₁ h₂ := mk2 (cellOf (Ψc (ΨE i b a h₂) (ΨF i a b h₁)) (Ψ1 a)
    (Hofo k (TwoKM.Pre.cap i a : PreV k n a _ _) (cw m a)))
  σInv i j hij {a b b' c} h₁ h₂ h₃ h₄ := mk2 (cellOf (Ψc (ΨF i b c h₂) (ΨE j a b h₁))
    (Ψc (ΨE j b' c h₄) (ΨF i a b' h₃))
    (Hofo k (TwoKM.Pre.sigmaInv i j hij a : PreV k n a _ _) (cw m a)))
  ρInv i {a b b' c} h₁ h₂ h₃ h₄ := mk2 (cellOf (Ψc (ΨF i b c h₂) (ΨE i a b h₁))
    (Ψc (ΨE i b' c h₄) (ΨF i a b' h₃))
    (Hofo k (TwoKM.Pre.rhoInv i a : PreV k n a _ _) (cw m a)))
  ρInvPos i {a b} mm hm h₁ h₂ := mk2 (cellOf (Ψ1 a) (Ψc (ΨE i b a h₂) (ΨF i a b h₁))
    (Hofo k (TwoKM.Pre.rhoInvPos i a mm hm : PreV k n a _ _) (cw m a)))
  ρInvNeg i {a b} mm hm h₁ h₂ := mk2 (cellOf (Ψc (ΨF i b a h₂) (ΨE i a b h₁)) (Ψ1 a)
    (Hofo k (TwoKM.Pre.rhoInvNeg i a mm hm : PreV k n a _ _) (cw m a)))

end Thm52

end CatSW

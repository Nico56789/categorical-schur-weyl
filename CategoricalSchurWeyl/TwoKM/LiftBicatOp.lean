/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.DoubleCentralizer.Bicategory
public import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# `k`-linear structure on the 1-cell opposite of a `k`-linear bicategory

For a bicategory `𝔅`, Mathlib's `𝔅ᵒᵖ` (`Bicategory.Opposite`) reverses the 1-morphisms and keeps
the 2-morphisms (`(f ≫ g).unop = g.unop ≫ f.unop`).  If the hom-categories of `𝔅` are
preadditive / `k`-linear with bilinear horizontal composition, so are those of `𝔅ᵒᵖ`
(`CatSW.OpLinear.preadditive`, `linear`, `linearBicategory`); `unop2` is additive and
`k`-linear.

This is needed for the target of Theorem 5.2: the paper's `𝒮Bim_0` (1-morphisms `K → J` are
`(R^J, R^K)`-bimodules) is the 1-cell opposite of the sub-bicategory `SBimZero k m` of
`GrAlg k` (whose 1-morphisms `R^J ⟶ R^K` are `(R^J, R^K)`-bimodules).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Bicategory Opposite

universe w u v w'

namespace OpLinear

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]

open _root_.Bicategory.Opposite

variable {a b : Bᵒᵖ} {f g : a ⟶ b}

instance : Zero (f ⟶ g) := ⟨Hom2.op2' 0⟩
instance : Add (f ⟶ g) := ⟨fun η θ => Hom2.op2' (η.unop2 + θ.unop2)⟩
instance : Neg (f ⟶ g) := ⟨fun η => Hom2.op2' (-η.unop2)⟩
instance : Sub (f ⟶ g) := ⟨fun η θ => Hom2.op2' (η.unop2 - θ.unop2)⟩
instance : SMul ℕ (f ⟶ g) := ⟨fun c η => Hom2.op2' (c • η.unop2)⟩
instance : SMul ℤ (f ⟶ g) := ⟨fun c η => Hom2.op2' (c • η.unop2)⟩

omit [∀ a b : B, Preadditive (a ⟶ b)] in
lemma unop2_injective : Function.Injective (fun η : f ⟶ g => η.unop2) := by
  rintro ⟨η⟩ ⟨θ⟩ h; cases h; rfl

instance addCommGroup : AddCommGroup (f ⟶ g) :=
  Function.Injective.addCommGroup (fun η : f ⟶ g => η.unop2) unop2_injective rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma unop2_add (η θ : f ⟶ g) : (η + θ).unop2 = η.unop2 + θ.unop2 := rfl
@[simp] lemma unop2_zero : (0 : f ⟶ g).unop2 = 0 := rfl


instance preadditive (a b : Bᵒᵖ) : Preadditive (a ⟶ b) where
  homGroup _ _ := OpLinear.addCommGroup
  add_comp _ _ _ η η' θ := unop2_injective (Preadditive.add_comp _ _ _ η.unop2 η'.unop2 θ.unop2)
  comp_add _ _ _ η θ θ' := unop2_injective (Preadditive.comp_add _ _ _ η.unop2 θ.unop2 θ'.unop2)

instance preadditiveBicategory [PreadditiveBicategory B] : PreadditiveBicategory Bᵒᵖ where
  whiskerLeft_add f _ _ η θ :=
    unop2_injective (PreadditiveBicategory.add_whiskerRight η.unop2 θ.unop2 f.unop)
  add_whiskerRight η θ h :=
    unop2_injective (PreadditiveBicategory.whiskerLeft_add h.unop η.unop2 θ.unop2)

variable (k : Type w) [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]

instance smulK {a b : Bᵒᵖ} {f g : a ⟶ b} : SMul k (f ⟶ g) := ⟨fun c η => Hom2.op2' (c • η.unop2)⟩

instance module {a b : Bᵒᵖ} {f g : a ⟶ b} : Module k (f ⟶ g) :=
  Function.Injective.module k
    { toFun := fun η : f ⟶ g => η.unop2, map_zero' := rfl, map_add' := fun _ _ => rfl }
    unop2_injective (fun _ _ => rfl)

instance linear (a b : Bᵒᵖ) : Linear k (a ⟶ b) where
  homModule _ _ := OpLinear.module k
  smul_comp _ _ _ r η θ := unop2_injective (Linear.smul_comp _ _ _ r η.unop2 θ.unop2)
  comp_smul _ _ _ η r θ := unop2_injective (Linear.comp_smul _ _ _ η.unop2 r θ.unop2)

/-- The 1-cell opposite of a `k`-linear bicategory is `k`-linear. -/
instance linearBicategory [LinearBicategory k B] : LinearBicategory k Bᵒᵖ where
  whiskerLeft_smul f _ _ r η :=
    unop2_injective (LinearBicategory.smul_whiskerRight r η.unop2 f.unop)
  smul_whiskerRight r η h :=
    unop2_injective (LinearBicategory.whiskerLeft_smul h.unop r η.unop2)

end OpLinear

end CatSW

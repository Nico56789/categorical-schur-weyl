/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.K0
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The split Grothendieck ring of a monoidal preadditive category

For a monoidal preadditive category `C` (tensor product additive in each variable,
`MonoidalPreadditive C`), the split Grothendieck group `K0 C` is a ring with
`[X] * [Y] = [X ⊗ Y]` and `1 = [𝟙_ C]`; an additive monoidal functor induces a ring homomorphism.

## Main declarations

* `K0.mulHom : K0 C →+ K0 C →+ K0 C`, `instance : Ring (K0 C)`, `K0.mk_mul_mk`, `K0.one_def`;
* `K0.mapRingHom F : K0 C →+* K0 D` for `F` additive and monoidal; `K0.mapRingHom_mk`.

Note on conventions: the product is `[X][Y] = [X ⊗ Y]` with the tensor product of `C`.  For the
category `End_𝒜(𝒱)` of the project (whose monoidal structure is `G ⊗ H = G ⋙ H`, "first `G`"),
this is the paper's product in `End_𝒜(𝒱)^rev`, i.e. `[G][H] = [H ∘ G]`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits MonoidalCategory

universe v u v' u'

namespace K0

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

lemma mulHom_iso {X X' : C} (e : X ≅ X') : map (tensorLeft X) = map (tensorLeft X') :=
  map_eq_of_iso_obj fun Y => whiskerRightIso e Y

lemma mulHom_bil {X X' : C} (c : BinaryBicone X X') (hc : c.IsBilimit) :
    map (tensorLeft c.pt) = map (tensorLeft X) + map (tensorLeft X') :=
  hom_ext fun Y => by
    simp only [map_mk, AddMonoidHom.add_apply]
    exact mk_map_pt_of_isBilimit (tensorRight Y) c hc

/-- The multiplication of `K0 C`, as a biadditive map: `[X] ↦ ([Y] ↦ [X ⊗ Y])`. -/
noncomputable def mulHom : K0 C →+ K0 C →+ K0 C :=
  lift (fun X => map (tensorLeft X)) mulHom_iso mulHom_bil

@[simp] lemma mulHom_mk_mk (X Y : C) : mulHom (mk X) (mk Y) = mk (X ⊗ Y) := by
  rw [mulHom, lift_mk (fun X => map (tensorLeft X)) mulHom_iso mulHom_bil X, map_mk]
  rfl

noncomputable instance : Mul (K0 C) := ⟨fun x y => mulHom x y⟩

noncomputable instance : One (K0 C) := ⟨mk (𝟙_ C)⟩

lemma mul_def (x y : K0 C) : x * y = mulHom x y := rfl

omit [MonoidalPreadditive C] in
lemma one_def : (1 : K0 C) = mk (𝟙_ C) := rfl

/-- `[X] [Y] = [X ⊗ Y]`. -/
@[simp] lemma mk_mul_mk (X Y : C) : mk X * mk Y = mk (X ⊗ Y) := mulHom_mk_mk X Y

lemma mul_add' (x y z : K0 C) : x * (y + z) = x * y + x * z := by
  simp [mul_def]

lemma add_mul' (x y z : K0 C) : (x + y) * z = x * z + y * z := by
  simp [mul_def]

lemma zero_mul' (x : K0 C) : 0 * x = 0 := by simp [mul_def]

lemma mul_zero' (x : K0 C) : x * 0 = 0 := by simp [mul_def]

lemma neg_mul' (x y : K0 C) : -x * y = -(x * y) := by simp [mul_def]

lemma mul_neg' (x y : K0 C) : x * -y = -(x * y) := by simp [mul_def]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- Induction for statements which are additive in one variable. -/
private lemma ind {p : K0 C → Prop} (x : K0 C) (h0 : p 0) (hmk : ∀ X, p (mk X))
    (hneg : ∀ x, p x → p (-x)) (hadd : ∀ x y, p x → p y → p (x + y)) : p x :=
  induction_on x h0 hmk hneg hadd

lemma mul_assoc' (x y z : K0 C) : x * y * z = x * (y * z) := by
  induction x using ind with
  | h0 => simp only [zero_mul']
  | hneg x h => simp only [neg_mul', h]
  | hadd x x' h h' => simp only [add_mul', h, h']
  | hmk X =>
    induction y using ind with
    | h0 => simp only [zero_mul', mul_zero']
    | hneg y h => simp only [neg_mul', mul_neg', h]
    | hadd y y' h h' => simp only [add_mul', mul_add', h, h']
    | hmk Y =>
      induction z using ind with
      | h0 => simp only [mul_zero']
      | hneg z h => simp only [mul_neg', h]
      | hadd z z' h h' => simp only [mul_add', h, h']
      | hmk Z => simpa using mk_eq_of_iso (α_ X Y Z)

lemma one_mul' (x : K0 C) : 1 * x = x := by
  induction x using ind with
  | h0 => simp only [mul_zero']
  | hneg x h => simp only [mul_neg', h]
  | hadd x x' h h' => simp only [mul_add', h, h']
  | hmk X => simpa [one_def] using mk_eq_of_iso (λ_ X)

lemma mul_one' (x : K0 C) : x * 1 = x := by
  induction x using ind with
  | h0 => simp only [zero_mul']
  | hneg x h => simp only [neg_mul', h]
  | hadd x x' h h' => simp only [add_mul', h, h']
  | hmk X => simpa [one_def] using mk_eq_of_iso (ρ_ X)

/-- **The split Grothendieck ring** of a monoidal preadditive category: `[X][Y] = [X ⊗ Y]`. -/
noncomputable instance : Ring (K0 C) :=
  { (inferInstance : AddCommGroup (K0 C)) with
    mul := (· * ·)
    one := 1
    left_distrib := mul_add'
    right_distrib := add_mul'
    zero_mul := zero_mul'
    mul_zero := mul_zero'
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one' }

/-! ### Monoidal functors induce ring homomorphisms -/

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D]

/-- The ring homomorphism `K0 C →+* K0 D` induced by an additive monoidal functor. -/
noncomputable def mapRingHom (F : C ⥤ D) [F.Additive] [F.Monoidal] : K0 C →+* K0 D :=
  { map F with
    map_one' := by
      change map F (mk (𝟙_ C)) = mk (𝟙_ D)
      rw [map_mk]
      exact (mk_eq_of_iso (Functor.Monoidal.εIso F)).symm
    map_mul' := by
      intro x y
      change map F (x * y) = map F x * map F y
      induction x using ind with
      | h0 => simp only [zero_mul', map_zero]
      | hneg x h => simp only [neg_mul', map_neg, h]
      | hadd x x' h h' => simp only [add_mul', map_add, h, h']
      | hmk X =>
        induction y using ind with
        | h0 => simp only [mul_zero', map_zero]
        | hneg y h => simp only [mul_neg', map_neg, h]
        | hadd y y' h h' => simp only [mul_add', map_add, h, h']
        | hmk Y =>
          simp only [mk_mul_mk, map_mk]
          exact (mk_eq_of_iso (Functor.Monoidal.μIso F X Y)).symm }

@[simp] lemma mapRingHom_mk (F : C ⥤ D) [F.Additive] [F.Monoidal] (X : C) :
    mapRingHom F (mk X) = mk (F.obj X) := map_mk F X

lemma mapRingHom_toAddMonoidHom (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    (mapRingHom F).toAddMonoidHom = map F := rfl

end K0

end CatSW

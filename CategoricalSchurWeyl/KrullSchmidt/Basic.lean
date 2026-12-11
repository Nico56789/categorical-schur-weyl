/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Sum

/-!
# Objects with local endomorphism rings and the Krull–Remak–Schmidt–Azumaya theorem

Let `C` be a preadditive category.  We study objects `L` whose endomorphism ring `End L` is a
(noncommutative) local ring.

## Local rings

For a (not necessarily commutative) local ring `R`:
* `eq_zero_or_one_of_isIdempotentElem`: the only idempotents are `0` and `1`;
* `mul_eq_one_symm`: `a * b = 1 → b * a = 1`;
* `isUnit_of_isUnit_mul_left`, `isUnit_of_isUnit_mul_right`: the nonunits form a two-sided
  ideal.

## Objects with local endomorphism rings

* `isIso_of_isIso_comp`: if `End X` is local, `End L` is nontrivial, and `g ≫ f` is an isomorphism
  for `f : X ⟶ L`, `g : L ⟶ X`, then `f` is an isomorphism;
* `exists_retract_of_bicone`, `exists_iso_of_bicone`: an object with local endomorphism ring which
  is a retract of a finite direct sum is a retract of (resp. isomorphic to, when the summands
  have local endomorphism rings) one of the summands.

## Multiplicities

For `L` with local endomorphism ring and any `X` we define the *radical*
`radical L X ⊆ (X ⟶ L)` (the morphisms `f` with `g ≫ f` a nonunit for all `g : L ⟶ X`), an
`End L`-submodule, and the **multiplicity** `mult L X := length_{End L} ((X ⟶ L) / radical L X)`
(an element of `ℕ∞`).  Then:

* `mult_eq_of_iso`, `mult_pt_of_binary_total`, `mult_pt_of_total` (additivity on (finite)
  biproducts);
* `mult_self : mult L L = 1`, `mult_eq_one_of_iso`, and `mult_eq_zero_of_not_iso` (for `X` with
  local endomorphism ring not isomorphic to `L`);
* `mult_pt_eq_card`: the multiplicity of `L` in a finite direct sum of objects with local
  endomorphism rings is the number of summands isomorphic to `L`.

## Main result

* **`krull_remak_schmidt`** (Krull–Remak–Schmidt–Azumaya, finite case): if two finite direct sums
  `⨁_{i : ι} X_i` and `⨁_{j : κ} Y_j` of objects with local endomorphism rings are isomorphic,
  there is a bijection `σ : ι ≃ κ` with `X_i ≅ Y_{σ i}` for all `i`.
  `krull_remak_schmidt'` is the version for chosen biproducts `⨁ X ≅ ⨁ Y`.
-/

@[expose] public section

namespace CatSW.KrullSchmidt

open CategoryTheory Limits

universe v u

/-! ### Noncommutative local rings -/

section LocalRing

variable {R : Type*} [Ring R] [IsLocalRing R]

/-- In a local ring, the only idempotents are `0` and `1`. -/
lemma eq_zero_or_one_of_isIdempotentElem {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel e (1 : R)) with h | h
  · right
    obtain ⟨u, rfl⟩ := h
    have : u * u = u := Units.ext he
    simpa using this
  · left
    obtain ⟨u, hu⟩ := h
    have h1 : (1 - e) * (1 - e) = 1 - e := by
      have : e * e = e := he
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, this]; abel
    rw [← hu] at h1
    have hu1 : u = 1 := by
      have : u * u = u := Units.ext h1
      simpa using this
    rw [hu1, Units.val_one] at hu
    have : e = 1 - (1 - e) := by abel
    rw [this, ← hu, sub_self]

/-- Local rings are Dedekind-finite: a one-sided inverse is a two-sided inverse. -/
lemma mul_eq_one_symm {a b : R} (h : a * b = 1) : b * a = 1 := by
  have he : IsIdempotentElem (b * a) := by
    change b * a * (b * a) = b * a
    rw [mul_assoc, ← mul_assoc a, h, one_mul]
  rcases eq_zero_or_one_of_isIdempotentElem he with h0 | h1
  · exfalso
    have : a = 0 := by
      calc a = a * b * a := by rw [h, one_mul]
        _ = 0 := by rw [mul_assoc, h0, mul_zero]
    rw [this, zero_mul] at h
    exact zero_ne_one h
  · exact h1

lemma isUnit_of_mul_eq_one' {a b : R} (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, mul_eq_one_symm h⟩, rfl⟩

/-- In a local ring, if `a * b` is a unit then so is `a`. -/
lemma isUnit_of_isUnit_mul_left {a b : R} (h : IsUnit (a * b)) : IsUnit a := by
  obtain ⟨u, hu⟩ := h
  exact isUnit_of_mul_eq_one' (b := b * ↑u⁻¹) (by rw [← mul_assoc, ← hu, Units.mul_inv])

/-- In a local ring, if `a * b` is a unit then so is `b`. -/
lemma isUnit_of_isUnit_mul_right {a b : R} (h : IsUnit (a * b)) : IsUnit b := by
  obtain ⟨u, hu⟩ := h
  have : (↑u⁻¹ * a) * b = 1 := by rw [mul_assoc, ← hu, Units.inv_mul]
  exact isUnit_of_mul_eq_one' (mul_eq_one_symm this)

end LocalRing

/-! ### Objects with local endomorphism rings -/

variable {C : Type u} [Category.{v} C] [Preadditive C]

omit [Preadditive C] in
lemma isUnit_of_iff {X : C} (f : X ⟶ X) : IsUnit (End.of f) ↔ IsIso f :=
  isUnit_iff_isIso (End.of f)

/-- If `End X` is local, `End L` is nontrivial and `g ≫ f` is an isomorphism (`f : X ⟶ L`,
`g : L ⟶ X`), then `f` is an isomorphism. -/
lemma isIso_of_isIso_comp {X L : C} [IsLocalRing (End X)] [Nontrivial (End L)] (f : X ⟶ L)
    (g : L ⟶ X) [IsIso (g ≫ f)] : IsIso f := by
  obtain ⟨w, hw1, hw2⟩ := (inferInstance : IsIso (g ≫ f))
  have hw2' : w ≫ g ≫ f = 𝟙 L := by rw [hw2]
  have hgfw : g ≫ f ≫ w = 𝟙 L := by rw [← Category.assoc, hw1]
  have he : IsIdempotentElem (End.of (f ≫ w ≫ g)) := by
    apply End.ext
    change (f ≫ w ≫ g) ≫ (f ≫ w ≫ g) = f ≫ w ≫ g
    simp only [Category.assoc]
    rw [reassoc_of% hgfw]
  rcases eq_zero_or_one_of_isIdempotentElem he with h0 | h1
  · exfalso
    have h0' : f ≫ w ≫ g = 0 := congrArg End.asHom h0
    have h1 : (1 : End L) = 0 := by
      apply End.ext
      change 𝟙 L = 0
      calc 𝟙 L = (g ≫ f ≫ w) ≫ (g ≫ f ≫ w) := by rw [hgfw, Category.comp_id]
        _ = g ≫ (f ≫ w ≫ g) ≫ f ≫ w := by simp only [Category.assoc]
        _ = 0 := by rw [h0']; simp
    exact one_ne_zero h1
  · have h1' : f ≫ w ≫ g = 𝟙 X := congrArg End.asHom h1
    exact ⟨w ≫ g, h1', by rw [Category.assoc, hw2']⟩

/-- Variant of `isIso_of_isIso_comp` producing an isomorphism `X ≅ L`. -/
lemma nonempty_iso_of_isUnit {X L : C} [IsLocalRing (End X)] [Nontrivial (End L)] (f : X ⟶ L)
    (g : L ⟶ X) (h : IsUnit (End.of (g ≫ f))) : Nonempty (X ≅ L) := by
  have : IsIso (g ≫ f) := (isUnit_of_iff _).1 h
  have := isIso_of_isIso_comp f g
  exact ⟨asIso f⟩

/-- An object with local endomorphism ring which is a retract of the point of a (finite)
biproduct diagram is a retract of one of the summands. -/
lemma exists_retract_of_bicone {L : C} [IsLocalRing (End L)] {J : Type*} [Fintype J]
    {F : J → C} (c : Bicone F) (hc : ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt) (r : Retract L c.pt) :
    ∃ j, IsUnit (End.of ((r.i ≫ c.π j) ≫ (c.ι j ≫ r.r))) := by
  have h1 : (1 : End L) = ∑ j, End.of ((r.i ≫ c.π j) ≫ (c.ι j ≫ r.r)) := by
    apply End.ext
    rw [End.sum_asHom]
    change 𝟙 L = ∑ j, (r.i ≫ c.π j) ≫ (c.ι j ≫ r.r)
    rw [show (∑ j, (r.i ≫ c.π j) ≫ (c.ι j ≫ r.r)) = r.i ≫ (∑ j, c.π j ≫ c.ι j) ≫ r.r by
      rw [Preadditive.sum_comp, Preadditive.comp_sum]; simp only [Category.assoc],
      hc, Category.id_comp, r.retract]
  have := isUnit_one (M := End L)
  rw [h1] at this
  obtain ⟨j, -, hj⟩ := IsLocalRing.exists_of_isUnit_sum this
  exact ⟨j, hj⟩

/-- **An object with local endomorphism ring which is a retract of a finite direct sum is a
retract of one of the summands.** -/
lemma nonempty_retract_of_bicone {L : C} [IsLocalRing (End L)] {J : Type*} [Fintype J]
    {F : J → C} (c : Bicone F) (hc : ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt) (r : Retract L c.pt) :
    ∃ j, Nonempty (Retract L (F j)) := by
  obtain ⟨j, hj⟩ := exists_retract_of_bicone c hc r
  have : IsIso ((r.i ≫ c.π j) ≫ (c.ι j ≫ r.r)) := (isUnit_of_iff _).1 hj
  refine ⟨j, ⟨⟨r.i ≫ c.π j, (c.ι j ≫ r.r) ≫ inv ((r.i ≫ c.π j) ≫ (c.ι j ≫ r.r)), ?_⟩⟩⟩
  rw [← Category.assoc, IsIso.hom_inv_id]

/-- An object with local endomorphism ring which is a retract of a finite direct sum of objects
with local endomorphism rings is isomorphic to one of the summands. -/
lemma exists_iso_of_bicone {L : C} [IsLocalRing (End L)] {J : Type*} [Fintype J]
    {F : J → C} (hF : ∀ j, IsLocalRing (End (F j))) (c : Bicone F)
    (hc : ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt) (r : Retract L c.pt) :
    ∃ j, Nonempty (L ≅ F j) := by
  obtain ⟨j, hj⟩ := exists_retract_of_bicone c hc r
  have := hF j
  obtain ⟨e⟩ := nonempty_iso_of_isUnit (c.ι j ≫ r.r) (r.i ≫ c.π j) hj
  exact ⟨j, ⟨e.symm⟩⟩

/-! ### The radical and multiplicities -/

section Mult

variable (L : C) [IsLocalRing (End L)]

/-- The *radical* `rad(X, L) ⊆ (X ⟶ L)`: morphisms `f` such that `g ≫ f` is not invertible for
any `g : L ⟶ X`.  It is an `End L`-submodule (`End L` acting by postcomposition). -/
def radical (X : C) : Submodule (End L) (X ⟶ L) where
  carrier := {f | ∀ g : L ⟶ X, End.of (g ≫ f) ∈ nonunits (End L)}
  add_mem' {f f'} hf hf' g := by
    have : End.of (g ≫ (f + f')) = End.of (g ≫ f) + End.of (g ≫ f') := by
      rw [Preadditive.comp_add]; rfl
    rw [this]
    exact IsLocalRing.nonunits_add (hf g) (hf' g)
  zero_mem' g := by
    rw [comp_zero]
    exact zero_mem_nonunits.2 zero_ne_one
  smul_mem' a f hf g := by
    have : End.of (g ≫ (a • f)) = a * End.of (g ≫ f) := by
      change End.of (g ≫ f ≫ a.asHom) = _
      rw [← Category.assoc]; rfl
    rw [this]
    exact fun h => hf g (isUnit_of_isUnit_mul_right h)

lemma mem_radical_iff {X : C} (f : X ⟶ L) :
    f ∈ radical L X ↔ ∀ g : L ⟶ X, ¬ IsIso (g ≫ f) := by
  change (∀ g : L ⟶ X, End.of (g ≫ f) ∈ nonunits (End L)) ↔ _
  simp only [mem_nonunits_iff, isUnit_of_iff]

/-- The quotient `(X ⟶ L) / rad(X, L)`, a module over `End L` (killed by the maximal ideal, hence
a vector space over the division ring `End L / rad`). -/
abbrev RadQuot (X : C) := (X ⟶ L) ⧸ radical L X

/-- Precomposition with `u : X ⟶ Y`, as an `End L`-linear map. -/
@[simps]
def precomp {X Y : C} (u : X ⟶ Y) : (Y ⟶ L) →ₗ[End L] (X ⟶ L) where
  toFun f := u ≫ f
  map_add' f f' := Preadditive.comp_add _ _ _ _ _ _
  map_smul' a f := by
    change u ≫ f ≫ a.asHom = (u ≫ f) ≫ a.asHom
    rw [Category.assoc]

/-- The map induced on the quotients `(Y ⟶ L)/rad → (X ⟶ L)/rad` by `u : X ⟶ Y`. -/
def radMap {X Y : C} (u : X ⟶ Y) : RadQuot L Y →ₗ[End L] RadQuot L X :=
  (radical L Y).mapQ (radical L X) (precomp L u) (fun f hf g => by
    change End.of (g ≫ u ≫ f) ∈ _
    rw [← Category.assoc]
    exact hf _)

@[simp]
lemma radMap_mk {X Y : C} (u : X ⟶ Y) (f : Y ⟶ L) :
    radMap L u (Submodule.Quotient.mk f) = Submodule.Quotient.mk (u ≫ f) := rfl

lemma radMap_id (X : C) : radMap L (𝟙 X) = LinearMap.id := by
  ext f
  simp

lemma radMap_comp {X Y Z : C} (u : X ⟶ Y) (w : Y ⟶ Z) :
    radMap L (u ≫ w) = radMap L u ∘ₗ radMap L w := by
  ext f
  simp

lemma radMap_comp_apply {X Y Z : C} (u : X ⟶ Y) (w : Y ⟶ Z) (x : RadQuot L Z) :
    radMap L u (radMap L w x) = radMap L (u ≫ w) x := by
  rw [radMap_comp]; rfl

lemma radMap_add {X Y : C} (u u' : X ⟶ Y) :
    radMap L (u + u') = radMap L u + radMap L u' := by
  ext f
  simp [Preadditive.add_comp]

lemma radMap_zero {X Y : C} : radMap L (0 : X ⟶ Y) = 0 := by
  ext f
  simp

lemma radMap_sum {X Y : C} {J : Type*} (s : Finset J) (u : J → (X ⟶ Y)) :
    radMap L (∑ j ∈ s, u j) = ∑ j ∈ s, radMap L (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radMap_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, radMap_add, ih]

/-- The **multiplicity** of `L` in `X`: the length of `(X ⟶ L)/rad(X, L)` over `End L`. -/
noncomputable def mult (X : C) : ℕ∞ := Module.length (End L) (RadQuot L X)

/-- Isomorphic objects induce isomorphic quotients `(X ⟶ L)/rad`. -/
def radQuotEquivOfIso {X Y : C} (e : X ≅ Y) : RadQuot L X ≃ₗ[End L] RadQuot L Y :=
  LinearEquiv.ofLinearMap (radMap L e.inv) (radMap L e.hom)
    (by rw [← radMap_comp, e.inv_hom_id, radMap_id])
    (by rw [← radMap_comp, e.hom_inv_id, radMap_id])

lemma mult_eq_of_iso {X Y : C} (e : X ≅ Y) : mult L X = mult L Y :=
  (radQuotEquivOfIso L e).length_eq

/-- The quotient for a binary biproduct is the product of the quotients. -/
def radQuotBinaryEquiv {X Y : C} (c : BinaryBicone X Y)
    (total : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt) :
    RadQuot L c.pt ≃ₗ[End L] RadQuot L X × RadQuot L Y where
  toFun x := (radMap L c.inl x, radMap L c.inr x)
  map_add' x y := by simp
  map_smul' a x := by simp
  invFun p := radMap L c.fst p.1 + radMap L c.snd p.2
  left_inv x := by
    simp only [radMap_comp_apply, ← LinearMap.add_apply, ← radMap_add, total, radMap_id,
      LinearMap.id_apply]
  right_inv p := by
    obtain ⟨x, y⟩ := p
    simp [radMap_comp_apply, radMap_id, radMap_zero]

/-- **Additivity of multiplicities** on binary biproducts. -/
lemma mult_pt_of_binary_total {X Y : C} (c : BinaryBicone X Y)
    (total : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt) :
    mult L c.pt = mult L X + mult L Y := by
  rw [mult, (radQuotBinaryEquiv L c total).length_eq, Module.length_prod]; rfl

/-- The quotient for a finite biproduct is the product of the quotients. -/
def radQuotPiEquiv {J : Type*} [Fintype J] {F : J → C} (c : Bicone F)
    (total : ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt) :
    RadQuot L c.pt ≃ₗ[End L] ∀ j, RadQuot L (F j) where
  toFun x j := radMap L (c.ι j) x
  map_add' x y := by funext j; simp
  map_smul' a x := by funext j; simp
  invFun φ := ∑ j, radMap L (c.π j) (φ j)
  left_inv x := by
    simp only [radMap_comp_apply, ← LinearMap.sum_apply, ← radMap_sum, total, radMap_id,
      LinearMap.id_apply]
  right_inv φ := by
    classical
    funext j
    simp only [map_sum, radMap_comp_apply]
    rw [Finset.sum_eq_single j]
    · simp [radMap_id]
    · intro j' _ hj'
      rw [bicone_ι_π_ne c (Ne.symm hj'), radMap_zero, LinearMap.zero_apply]
    · intro h; exact absurd (Finset.mem_univ j) h

/-- **Additivity of multiplicities** on finite biproducts. -/
lemma mult_pt_of_total {J : Type*} [Fintype J] {F : J → C} (c : Bicone F)
    (total : ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt) :
    mult L c.pt = ∑ j, mult L (F j) := by
  rw [mult, (radQuotPiEquiv L c total).length_eq, Module.length_pi_of_fintype]; rfl

lemma radical_self_isCoatom : IsCoatom (radical L L) := by
  constructor
  · intro h
    have : (𝟙 L) ∈ radical L L := by rw [h]; trivial
    exact (mem_radical_iff L _).1 this (𝟙 L) (by simp; infer_instance)
  · intro N hN
    obtain ⟨f, hfN, hf⟩ := IsConcreteLE.exists_of_lt hN
    rw [mem_radical_iff] at hf
    push Not at hf
    obtain ⟨g, hg⟩ := hf
    have hu : IsUnit (End.of f * End.of g) := (isUnit_of_iff (g ≫ f)).2 hg
    have : IsIso f := (isUnit_of_iff f).1 (isUnit_of_isUnit_mul_left hu)
    rw [eq_top_iff]
    intro h _
    have : h = (End.of (inv f ≫ h)) • f := by
      change h = f ≫ inv f ≫ h
      simp
    rw [this]
    exact N.smul_mem _ hfN

/-- `mult L L = 1`. -/
lemma mult_self : mult L L = 1 := by
  have : IsSimpleModule (End L) (RadQuot L L) :=
    isSimpleModule_iff_isCoatom.2 (radical_self_isCoatom L)
  exact Module.length_eq_one _ _

lemma mult_eq_one_of_iso {X : C} (e : X ≅ L) : mult L X = 1 := by
  rw [mult_eq_of_iso L e, mult_self]

/-- If `End X` is local and `X ≇ L` then `mult L X = 0`. -/
lemma mult_eq_zero_of_not_iso {X : C} [IsLocalRing (End X)] (h : ¬ Nonempty (X ≅ L)) :
    mult L X = 0 := by
  have htop : radical L X = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [mem_radical_iff]
    intro g hg
    exact h (nonempty_iso_of_isUnit f g ((isUnit_of_iff _).2 hg))
  rw [mult, Module.length_eq_zero_iff]
  exact Submodule.Quotient.subsingleton_iff.2 htop

open Classical in
/-- For an object with local endomorphism ring `X`, `mult L X` is `1` if `X ≅ L` and `0`
otherwise. -/
lemma mult_of_isLocalRing (X : C) [IsLocalRing (End X)] :
    mult L X = if Nonempty (X ≅ L) then 1 else 0 := by
  split_ifs with h
  · exact mult_eq_one_of_iso L h.some
  · exact mult_eq_zero_of_not_iso L h

open Classical in
/-- **The multiplicity of `L` in a finite direct sum of objects with local endomorphism rings is
the number of summands isomorphic to `L`.** -/
lemma mult_pt_eq_card {J : Type*} [Fintype J] {F : J → C} (hF : ∀ j, IsLocalRing (End (F j)))
    (c : Bicone F) (total : ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt) :
    mult L c.pt = ((Finset.univ.filter fun j => Nonempty (F j ≅ L)).card : ℕ∞) := by
  rw [mult_pt_of_total L c total]
  simp_rw [fun j => @mult_of_isLocalRing _ _ _ L _ (F j) (hF j)]
  rw [Finset.sum_boole]

end Mult

/-! ### Krull–Remak–Schmidt–Azumaya -/

/-- **Krull–Remak–Schmidt–Azumaya theorem** (finite case).  Let `c` and `d` be biproduct diagrams
for finite families `X : ι → C` and `Y : κ → C` of objects with local endomorphism rings.  If the
direct sums `c.pt` and `d.pt` are isomorphic, there is a bijection `σ : ι ≃ κ` with
`X i ≅ Y (σ i)` for all `i`. -/
theorem krull_remak_schmidt {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → C} {Y : κ → C}
    (hX : ∀ i, IsLocalRing (End (X i))) (hY : ∀ j, IsLocalRing (End (Y j)))
    (c : Bicone X) (hc : c.IsBilimit) (d : Bicone Y) (hd : d.IsBilimit) (e : c.pt ≅ d.pt) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (X i ≅ Y (σ i)) := by
  classical
  let q : C → Quotient (isIsomorphicSetoid C) := fun Z => Quotient.mk _ Z
  -- fibers of the iso-class maps have the same cardinality
  have hcard : ∀ L : C, IsLocalRing (End L) →
      Fintype.card {i // q (X i) = q L} = Fintype.card {j // q (Y j) = q L} := by
    intro L hL
    have h1 := mult_pt_eq_card L hX c (IsBilimit.total hc)
    have h2 := mult_pt_eq_card L hY d (IsBilimit.total hd)
    rw [mult_eq_of_iso L e, h2] at h1
    have h3 := (Nat.cast_inj (R := ℕ∞)).1 h1
    rw [Fintype.card_subtype, Fintype.card_subtype]
    convert h3.symm using 3 <;> exact Quotient.eq
  have hfib : ∀ x : Quotient (isIsomorphicSetoid C),
      Fintype.card {i // q (X i) = x} = Fintype.card {j // q (Y j) = x} := by
    intro x
    by_cases hx : (∃ i, q (X i) = x)
    · obtain ⟨i, rfl⟩ := hx
      exact hcard _ (hX i)
    by_cases hy : (∃ j, q (Y j) = x)
    · obtain ⟨j, rfl⟩ := hy
      exact hcard _ (hY j)
    push Not at hx hy
    rw [Fintype.card_eq_zero_iff.2 ⟨fun i => hx i.1 i.2⟩,
      Fintype.card_eq_zero_iff.2 ⟨fun j => hy j.1 j.2⟩]
  let σ : ι ≃ κ := Equiv.ofFiberEquiv (f := fun i => q (X i)) (g := fun j => q (Y j))
    (fun x => Fintype.equivOfCardEq (hfib x))
  refine ⟨σ, fun i => ?_⟩
  have := Equiv.ofFiberEquiv_map (f := fun i => q (X i)) (g := fun j => q (Y j))
    (fun x => Fintype.equivOfCardEq (hfib x)) i
  exact (Quotient.exact this.symm)

/-- **Krull–Remak–Schmidt–Azumaya theorem** (finite case), for chosen biproducts. -/
theorem krull_remak_schmidt' [HasFiniteBiproducts C] {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : ι → C} {Y : κ → C} (hX : ∀ i, IsLocalRing (End (X i)))
    (hY : ∀ j, IsLocalRing (End (Y j))) (e : ⨁ X ≅ ⨁ Y) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (X i ≅ Y (σ i)) :=
  krull_remak_schmidt hX hY _ (biproduct.isBilimit X) _ (biproduct.isBilimit Y) e

end CatSW.KrullSchmidt

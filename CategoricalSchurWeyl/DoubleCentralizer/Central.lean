/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoRep.Diagrams

/-!
# Abstract form of Lemma 6.10

Let `X` be a word (in the paper a single letter `E_{j-1}` or `F_1`) and `x : X ⇒ X` a diagram
without central elements (in the paper: the dot).  Suppose that on objects of weight `lam`

* (`hrel`) `x^d = ∑_{r<d} x^r ∘ X(c_r)` for families of endomorphisms `c_r` of the identity
  (in the paper `c_r = ± λ_{e_{d-r}}`, coming from `z^d - e_1 z^{d-1} + ⋯ ± e_d = 0`), and
* (`hindep`) the "coefficients" of `1, x, …, x^{d-1}` are unique: if
  `∑_{r<d} x_N^r ∘ X(b_r) = ∑_{r<d} x_N^r ∘ X(b'_r)` for endomorphisms `b_r, b'_r` of `N`
  then `b = b'` (in the paper: `K` is free over `A` with basis `1, z, …, z^{d-1}`).

Then every strongly equivariant functor satisfies `G(c_r) = c_r`.
-/

@[expose] public section

namespace CatSW

open CategoryTheory

universe w v u

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
variable {D : KMData k I Λ V} {pairing : Λ → I → ℤ}

/-- The empty central system. -/
def CentralSystem.empty (D : KMData k I Λ V) : CentralSystem D := fun _ => ∅

/-- `r`-th power of an endomorphism. -/
def endPow {C : Type*} [Category C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => endPow f n ≫ f

/-- The empty central system is (vacuously) natural. -/
theorem CentralSystem.empty_isNatural : (CentralSystem.empty D).IsNatural :=
  fun _ z hz => absurd hz (Set.notMem_empty z)

/-- Every strongly equivariant functor (vacuously) respects the empty central system. -/
theorem StrEquivEnd.respectsCentral_empty (G : StrEquivEnd D) :
    G.RespectsCentral (CentralSystem.empty D) :=
  fun _ z hz => absurd hz (Set.notMem_empty z)

/-- Powers of endomorphisms intertwined by a morphism `ζ` are intertwined by `ζ`. -/
lemma endPow_comm {C : Type*} [Category C] {X Y : C} {f : X ⟶ X} {g : Y ⟶ Y} {ζ : X ⟶ Y}
    (hζ : ζ ≫ g = f ≫ ζ) (n : ℕ) : ζ ≫ endPow g n = endPow f n ≫ ζ := by
  induction n with
  | zero => simp [endPow]
  | succ n ih => simp only [endPow, ← Category.assoc, ih]; simp only [Category.assoc, hζ]

/-- A functor maps powers to powers. -/
lemma map_endPow {C C' : Type*} [Category C] [Category C'] (F : C ⥤ C') {X : C}
    (f : X ⟶ X) (n : ℕ) : F.map (endPow f n) = endPow (F.map f) n := by
  induction n with
  | zero => simp [endPow]
  | succ n ih => simp [endPow, ih]

/-- **Abstract Lemma 6.10.** -/
theorem StrEquivEnd.map_central_of_charPoly (G : StrEquivEnd D) (lam : Λ) (X : Word I)
    (x : WtFamily D lam X X) (hx : Diag D pairing (CentralSystem.empty D) lam X X x)
    (d : ℕ) (c : Fin d → WtFamily D lam .one .one)
    (hrel : ∀ (M : V) (h : D.wt lam M),
      endPow (x M h) d = ∑ r : Fin d, endPow (x M h) r ≫ (X.functor D).map (c r M h))
    (hindep : ∀ (N : V) (h : D.wt lam N) (b b' : Fin d → (N ⟶ N)),
      ∑ r : Fin d, endPow (x N h) r ≫ (X.functor D).map (b r) =
        ∑ r : Fin d, endPow (x N h) r ≫ (X.functor D).map (b' r) → b = b')
    (r : Fin d) (M : V) (h : D.wt lam M) :
    G.G.map (c r M h) = c r (G.G.obj M) (G.map_wt lam M h) := by
  set x' := x (G.G.obj M) (G.map_wt lam M h)
  set ζ := (G.ζW X).hom.app M
  -- the coefficients at `M`, as plain endomorphisms of `M`
  let c' : Fin d → (M ⟶ M) := fun r => c r M h
  have hrel' : endPow (x M h) d = ∑ r : Fin d, endPow (x M h) r ≫ (X.functor D).map (c' r) :=
    hrel M h
  -- `G` commutes with the diagram `x` (paper, equation (4.1)).
  have hcomp : ζ ≫ G.G.map (x M h) = x' ≫ ζ :=
    G.diag_compat G.respectsCentral_empty CentralSystem.empty_isNatural hx M h
  have hpow : ∀ n, ζ ≫ G.G.map (endPow (x M h) n) = endPow x' n ≫ ζ := fun n => by
    rw [map_endPow]; exact endPow_comm hcomp n
  have hnat : ∀ f : M ⟶ M,
      ζ ≫ G.G.map ((X.functor D).map f) = (X.functor D).map (G.G.map f) ≫ ζ := fun f =>
    ((G.ζW X).hom.naturality f).symm
  -- apply `G` to the relation `hrel` at `M`
  have e1 : endPow x' d ≫ ζ =
      ∑ r : Fin d, endPow x' r ≫ (X.functor D).map (G.G.map (c' r)) ≫ ζ := by
    rw [← hpow d, hrel', G.G.map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Functor.map_comp, ← Category.assoc, hpow, Category.assoc, hnat]
  have e2 : endPow x' d = ∑ r : Fin d, endPow x' r ≫ (X.functor D).map (G.G.map (c' r)) := by
    rw [← cancel_mono ζ, e1, Preadditive.sum_comp]
    simp only [Category.assoc]
  have hb := hindep (G.G.obj M) (G.map_wt lam M h) (fun r => G.G.map (c' r))
    (fun r => c r (G.G.obj M) (G.map_wt lam M h)) (e2.symm.trans (hrel _ _))
  exact congrFun hb r

/-- Closure of a central system under the `k`-algebra operations. -/
inductive CentralSystem.Closure (Z : CentralSystem D) :
    ∀ lam : Λ, WtFamily D lam .one .one → Prop
  | of (lam : Λ) (z : WtFamily D lam .one .one) : z ∈ Z lam → Closure Z lam z
  | one (lam : Λ) : Closure Z lam (fun M _ => 𝟙 M)
  | zero (lam : Λ) : Closure Z lam (fun _ _ => 0)
  | add {lam : Λ} {z₁ z₂ : WtFamily D lam .one .one} :
      Closure Z lam z₁ → Closure Z lam z₂ → Closure Z lam (fun M h => z₁ M h + z₂ M h)
  | mul {lam : Λ} {z₁ z₂ : WtFamily D lam .one .one} :
      Closure Z lam z₁ → Closure Z lam z₂ → Closure Z lam (fun M h => z₁ M h ≫ z₂ M h)
  | smul {lam : Λ} {z : WtFamily D lam .one .one} (a : k) :
      Closure Z lam z → Closure Z lam (fun M h => a • z M h)

/-- The `k`-algebra generated by a central system. -/
def CentralSystem.closure (Z : CentralSystem D) : CentralSystem D :=
  fun lam => {z | CentralSystem.Closure Z lam z}

/-! Elementary facts used for the closure properties below.  They are stated for plain
morphisms; the families of a `CentralSystem` have type `(Word.one.functor D).obj M ⟶ _`, which is
only definitionally equal to `M ⟶ M`, so these lemmas are applied with `exact`. -/

section ClosureAux

variable {C : Type*} [Category C] [Preadditive C] [Linear k C] {X Y : C} {f : X ⟶ Y}

/-- `0` commutes with every morphism. -/
lemma comm_zero_aux : (0 : X ⟶ X) ≫ f = f ≫ (0 : Y ⟶ Y) := by simp

/-- Sums of commuting endomorphisms commute. -/
lemma comm_add_aux {a b : X ⟶ X} {a' b' : Y ⟶ Y} (h₁ : a ≫ f = f ≫ a') (h₂ : b ≫ f = f ≫ b') :
    (a + b) ≫ f = f ≫ (a' + b') := by
  rw [Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]

omit [Preadditive C] in
/-- Composites of commuting endomorphisms commute. -/
lemma comm_comp_aux {a b : X ⟶ X} {a' b' : Y ⟶ Y} (h₁ : a ≫ f = f ≫ a') (h₂ : b ≫ f = f ≫ b') :
    (a ≫ b) ≫ f = f ≫ (a' ≫ b') := by
  rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc]

/-- Scalar multiples of commuting endomorphisms commute. -/
lemma comm_smul_aux {a : X ⟶ X} {a' : Y ⟶ Y} (c : k) (h : a ≫ f = f ≫ a') :
    (c • a) ≫ f = f ≫ (c • a') := by
  rw [Linear.smul_comp, Linear.comp_smul, h]

variable {C' : Type*} [Category C'] [Preadditive C'] [Linear k C'] (F : C ⥤ C')

/-- An additive functor preserves `0`. -/
lemma map_zero_aux [F.Additive] : F.map (0 : X ⟶ X) = (0 : F.obj X ⟶ F.obj X) := F.map_zero _ _

/-- An additive functor preserves sums. -/
lemma map_add_aux [F.Additive] {a b : X ⟶ X} {a' b' : F.obj X ⟶ F.obj X}
    (h₁ : F.map a = a') (h₂ : F.map b = b') : F.map (a + b) = a' + b' := by
  rw [F.map_add, h₁, h₂]

omit [Preadditive C] [Preadditive C'] in
/-- A functor preserves composites. -/
lemma map_comp_aux {a b : X ⟶ X} {a' b' : F.obj X ⟶ F.obj X}
    (h₁ : F.map a = a') (h₂ : F.map b = b') : F.map (a ≫ b) = a' ≫ b' := by
  rw [F.map_comp, h₁, h₂]

/-- A linear functor preserves scalar multiples. -/
lemma map_smul_aux [F.Linear k] {a : X ⟶ X} {a' : F.obj X ⟶ F.obj X} (c : k)
    (h : F.map a = a') : F.map (c • a) = c • a' := by
  rw [F.map_smul, h]

end ClosureAux

theorem CentralSystem.IsNatural.closure {Z : CentralSystem D} (hZ : Z.IsNatural) :
    Z.closure.IsNatural := by
  intro lam z hz
  induction hz with
  | of z hz => exact hZ lam z hz
  | one => intro M M' h h' f; simp
  | zero => intro M M' h h' f; exact comm_zero_aux
  | add _ _ ih₁ ih₂ =>
    intro M M' h h' f; exact comm_add_aux (ih₁ M M' h h' f) (ih₂ M M' h h' f)
  | mul _ _ ih₁ ih₂ =>
    intro M M' h h' f; exact comm_comp_aux (ih₁ M M' h h' f) (ih₂ M M' h h' f)
  | smul a _ ih =>
    intro M M' h h' f; exact comm_smul_aux a (ih M M' h h' f)

/-- If `G` respects `Z` it respects the `k`-algebra generated by `Z`
("since `G` is `k`-linear, it suffices to prove the result for the elementary symmetric
polynomials", beginning of the proof of Lemma 6.10). -/
theorem StrEquivEnd.RespectsCentral.closure {G : StrEquivEnd D} {Z : CentralSystem D}
    (hG : G.RespectsCentral Z) : G.RespectsCentral Z.closure := by
  intro lam z hz
  induction hz with
  | of z hz => exact hG lam z hz
  | one => intro M h; exact G.G.map_id M
  | zero => intro M h; exact map_zero_aux G.G
  | add _ _ ih₁ ih₂ => intro M h; exact map_add_aux G.G (ih₁ M h) (ih₂ M h)
  | mul _ _ ih₁ ih₂ => intro M h; exact map_comp_aux G.G (ih₁ M h) (ih₂ M h)
  | smul a _ ih => intro M h; exact map_smul_aux G.G a (ih M h)

/-- Enlarging the central system enlarges the class of diagrams. -/
theorem Diag.mono {Z Z' : CentralSystem D} (hZ : ∀ lam, Z lam ⊆ Z' lam)
    {lam : Λ} {W W' : Word I} {a : WtFamily D lam W W'} (ha : Diag D pairing Z lam W W' a) :
    Diag D pairing Z' lam W W' a := by
  induction ha with
  | dot lam i => exact .dot lam i
  | cross lam i j => exact .cross lam i j
  | cup lam i => exact .cup lam i
  | cap lam i => exact .cap lam i
  | central lam z hz => exact .central lam z (hZ lam hz)
  | id lam W => exact .id lam W
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | whiskerLeft U _ ih => exact .whiskerLeft U ih
  | whiskerRight U hU _ ih => exact .whiskerRight U hU ih
  | assoc_hom lam A B C => exact .assoc_hom lam A B C
  | assoc_inv lam A B C => exact .assoc_inv lam A B C
  | leftUnit_hom lam W => exact .leftUnit_hom lam W
  | leftUnit_inv lam W => exact .leftUnit_inv lam W
  | rightUnit_hom lam W => exact .rightUnit_hom lam W
  | rightUnit_inv lam W => exact .rightUnit_inv lam W
  | zero lam W W' => exact .zero lam W W'
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | smul c _ ih => exact .smul c ih
  | sigmaInv i j hij σ' h₁ h₂ => exact .sigmaInv i j hij σ' h₁ h₂
  | rhoPosInv i c hc σ' γ hinv => exact .rhoPosInv i c hc σ' γ hinv
  | rhoPosInvDot i c hc σ' γ hinv m => exact .rhoPosInvDot i c hc σ' γ hinv m
  | rhoNegInv i c hc σ' δ hinv => exact .rhoNegInv i c hc σ' δ hinv
  | rhoNegInvDot i c hc σ' δ hinv m => exact .rhoNegInvDot i c hc σ' δ hinv m

end CatSW

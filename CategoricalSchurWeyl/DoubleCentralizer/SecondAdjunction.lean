/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.DoubleCentralizer.LocalFullness
public import CategoricalSchurWeyl.DoubleCentralizer.Central

/-!
# The second adjunction is given by diagrams (abstract part)

In the setting of `local_fullness` (a datum `D`, a central system `Z`, a set `𝒢` of strongly
equivariant functors, the `𝒢`-linear families `LinFamily 𝒢`), we show that, under the inversion
relations (R4), **every** `𝒢`-linear family `1 ⇒ E_i F_i` or `F_i E_i ⇒ 1` is a diagram, provided
that

* (`hbase`) every `𝒢`-linear endomorphism of the identity is a central element, and
* (`hEE`, `hFF`) every `𝒢`-linear family `E_i ⇒ E_i`, resp. `F_i ⇒ F_i`, is a diagram.

In particular, the unit and counit of any second adjunction `F_i ⊣ E_i` (paper's notation) whose
unit and counit are `𝒢`-linear are diagrams.  No computation with the second cup and cap is
needed.

## Main results

* `SecondAdjunction.diag_of_linFamily_one_FE`, `SecondAdjunction.diag_of_linFamily_EF_one`
  (Step 1, the first adjunction `E_i ⊣ F_i`): `𝒢`-linear families `1 ⇒ F_i E_i` and
  `E_i F_i ⇒ 1` are diagrams (from `hEE`, `hFF`).
* `SecondAdjunction.diag_of_linFamily_one_EF`, `SecondAdjunction.diag_of_linFamily_FE_one`
  (Step 2, the inversion relations): `𝒢`-linear families `1 ⇒ E_i F_i` and `F_i E_i ⇒ 1` are
  diagrams.
* `SecondAdjunction.diag_of_basis`: an abstract criterion for `hEE`/`hFF`: if `U(M)` is "free"
  over `End(M)` with basis the powers of a dot `d` (uniqueness of the coefficients), and a
  `𝒢`-linear family `ψ : U ⇒ U` has an expansion `ψ = ∑ d^t ∘ U(β_t)` at one object `X₀` of which
  all objects of the weight are retracts of `G(X₀)` (`G ∈ 𝒢`), then `ψ` is a diagram: the
  coefficients `β_t` are `𝒢`-linear endomorphisms of the identity, hence central (`hbase`).

## Composition conventions

Words: `.comp (.F i) (.E i)` is "first `E_i`, then `F_i`".  Morphisms are composed
diagrammatically (`≫`).  `η_i : 1 ⇒ F_i E_i` and `ε_i : E_i F_i ⇒ 1` are the unit and counit of
the first adjunction `E_i ⊣ F_i` (`Diag.cup`, `Diag.cap`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory Limits

universe w v u

variable {k : Type w} [CommRing k] {I : Type*} {Λ : Type*}
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]

namespace SecondAdjunction

open LocalFullness

variable {D : KMData k I Λ V} {pairing : Λ → I → ℤ} {Z : CentralSystem D}
  {𝒢 : Set (StrEquivEnd D)}

/-! ### Generalities -/

section General

/-- Diagrams without central elements are `𝒢`-linear (no hypothesis on `𝒢` is needed). -/
theorem lin_of_diag₀ {lam : Λ} {W W' : Word I} {a : WtFamily D lam W W'}
    (ha : Diag D pairing (CentralSystem.empty D) lam W W' a) : a ∈ LinFamily 𝒢 lam W W' :=
  lin_of_diag CentralSystem.empty_isNatural (fun G _ => G.respectsCentral_empty) ha

/-- Powers of a diagram `U ⇒ U` are diagrams. -/
theorem diag_endPow {lam : Λ} {U : Word I} {d : WtFamily D lam U U}
    (hd : Diag D pairing Z lam U U d)
    (t : ℕ) : Diag D pairing Z lam U U (fun M h => endPow (d M h) t) := by
  induction t with
  | zero => exact diag_of_eq (Diag.id lam U) fun _ _ => rfl
  | succ t ih => exact diag_of_eq (Diag.comp ih hd) fun _ _ => rfl

/-- Splitting `a` through a decomposition of the identity `s ≫ s' + ∑ c_m ≫ g_m = 𝟙`. -/
lemma split_left {X Y Y' W : V} {ι : Type*} [Fintype ι] (a : X ⟶ Y) (s : Y ⟶ Y') (s' : Y' ⟶ Y)
    (c : ι → (Y ⟶ W)) (g : ι → (W ⟶ Y)) (h : s ≫ s' + ∑ m, c m ≫ g m = 𝟙 Y) :
    (a ≫ s) ≫ s' + ∑ m, (a ≫ c m) ≫ g m = a := by
  have e := congrArg (a ≫ ·) h
  simp only [Preadditive.comp_add, Preadditive.comp_sum, Category.comp_id] at e
  simpa only [Category.assoc] using e

/-- Splitting `b` through a decomposition of the identity `s' ≫ s + ∑ g_m ≫ c_m = 𝟙`. -/
lemma split_right {X Y Y' W : V} {ι : Type*} [Fintype ι] (b : Y ⟶ X) (s : Y' ⟶ Y)
    (s' : Y ⟶ Y') (c : ι → (W ⟶ Y)) (g : ι → (Y ⟶ W)) (h : s' ≫ s + ∑ m, g m ≫ c m = 𝟙 Y) :
    s' ≫ (s ≫ b) + ∑ m, g m ≫ (c m ≫ b) = b := by
  have e := congrArg (· ≫ b) h
  simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.id_comp] at e
  simpa only [Category.assoc] using e

omit [Preadditive V] in
lemma split_left' {X Y Y' : V} (a : X ⟶ Y) (s : Y ⟶ Y') (s' : Y' ⟶ Y) (h : s ≫ s' = 𝟙 Y) :
    (a ≫ s) ≫ s' = a := by
  rw [Category.assoc, h, Category.comp_id]

omit [Preadditive V] in
lemma split_right' {X Y Y' : V} (b : Y ⟶ X) (s : Y' ⟶ Y) (s' : Y ⟶ Y') (h : s' ≫ s = 𝟙 Y) :
    s' ≫ (s ≫ b) = b := by
  rw [← Category.assoc, h, Category.id_comp]

/-- First triangle-type identity for `E_i ⊣ F_i`: `F(ε_{E M} ∘ E φ) ∘ η_M = φ`. -/
lemma adj_aux₁ (i : I) {M : V} (φ : M ⟶ (D.F i).obj ((D.E i).obj M)) :
    (D.η i).app M ≫ (D.F i).map ((D.E i).map φ ≫ (D.ε i).app ((D.E i).obj M)) = φ := by
  rw [Functor.map_comp]
  have hn := (D.η i).naturality φ
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [← Category.assoc, ← hn, Category.assoc]
  erw [(D.adj i).right_triangle_components ((D.E i).obj M)]
  exact Category.comp_id _

/-- Second triangle-type identity for `E_i ⊣ F_i`: `ε_M ∘ E(F φ ∘ η_{F M}) = φ`. -/
lemma adj_aux₂ (i : I) {M : V} (φ : (D.E i).obj ((D.F i).obj M) ⟶ M) :
    (D.E i).map ((D.η i).app ((D.F i).obj M) ≫ (D.F i).map φ) ≫ (D.ε i).app M = φ := by
  rw [Functor.map_comp, Category.assoc]
  have hn := (D.ε i).naturality φ
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [hn, ← Category.assoc]
  erw [(D.adj i).left_triangle_components ((D.F i).obj M)]
  exact Category.id_comp _

end General

/-! ### The basic diagrams with the words used here -/

section Basic

variable [AddCommGroup Λ] {α : I → Λ}
  (hE : ∀ i lam M, D.wt lam M → D.wt (lam + α i) ((D.E i).obj M))
  (hF : ∀ i lam M, D.wt lam M → D.wt (lam - α i) ((D.F i).obj M))

include hE hF in
/-- A word `U` maps objects of weight `lam` to objects of weight `lam + U.shift α`. -/
lemma wordWt (U : Word I) : ∀ (lam : Λ) (M : V), D.wt lam M →
    D.wt (lam + U.shift α) ((U.functor D).obj M) := by
  induction U with
  | one => intro lam M h; simpa [Word.shift] using h
  | E i => intro lam M h; exact hE i lam M h
  | F i => intro lam M h; simpa [Word.shift, sub_eq_add_neg] using hF i lam M h
  | comp W W' ihW ihW' =>
      intro lam M h
      have := ihW _ _ (ihW' _ _ h)
      rwa [show lam + W'.shift α + W.shift α = lam + (W.comp W').shift α by
        simp only [Word.shift]; abel] at this

include hE hF in
/-- The mixed crossing `σ_ij : E_j F_i ⇒ F_i E_j` is a diagram (words ending with `1`). -/
lemma diag_sigma' (ν : Λ) (i j : I) :
    Diag D pairing Z ν (.comp (.E j) (.comp (.F i) .one)) (.comp (.F i) (.comp (.E j) .one))
      (fun M _ => (D.σ i j).app M) := by
  have d₁ : Diag D pairing Z ν (.comp (.E j) (.comp (.F i) .one))
      (.comp (.F i) (.comp (.E i) (.comp (.E j) (.comp (.F i) .one))))
      (fun M _ => (D.η i).app ((D.E j).obj ((D.F i).obj M))) :=
    diag_assocR_hom (diag_leftUnitL (Diag.whiskerRight _ (wordWt hE hF _ ν) (Diag.cup _ i)))
  have d₂ : Diag D pairing Z ν (.comp (.E i) (.comp (.E j) (.comp (.F i) .one)))
      (.comp (.E j) (.comp (.E i) (.comp (.F i) .one)))
      (fun M _ => (D.τ i j).app ((D.F i).obj M)) :=
    diag_assocL_hom (diag_assocR_hom (Diag.whiskerRight _ (wordWt hE hF _ ν) (Diag.cross _ i j)))
  have d₃ : Diag D pairing Z ν (.comp (.E i) (.comp (.F i) .one)) .one (fun M _ => (D.ε i).app M) :=
    diag_assocL_hom (diag_unitL' (Diag.cap ν i))
  refine diag_of_eq (Diag.comp d₁ (Diag.whiskerLeft (.F i)
    (Diag.comp d₂ (Diag.whiskerLeft (.E j) d₃)))) fun M _ => ?_
  erw [Functor.map_comp]
  rfl

include hE hF in
/-- `σ_ii : E_i F_i ⇒ F_i E_i` is a diagram. -/
lemma diag_sigma (ν : Λ) (i : I) :
    Diag D pairing Z ν (.comp (.E i) (.F i)) (.comp (.F i) (.E i))
        (fun M _ => (D.σ i i).app M) := by
  have h₁ := Diag.whiskerLeft (pairing := pairing) (Z := Z) (.E i) (Diag.rightUnit_inv ν (.F i))
  have h₂ := Diag.whiskerLeft (pairing := pairing) (Z := Z) (.F i) (Diag.rightUnit_hom ν (.E i))
  refine diag_of_eq (Diag.comp (Diag.comp h₁ (diag_sigma' hE hF ν i i)) h₂) fun M _ => ?_
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).trans (Category.id_comp _)

include hF in
/-- A cap with `m` dots is a diagram. -/
lemma diag_capDots (ν : Λ) (i : I) (m : ℕ) :
    Diag D pairing Z ν (.comp (.E i) (.F i)) .one (fun M _ => (D.capDots i m).app M) := by
  induction m with
  | zero => exact Diag.cap ν i
  | succ m ih =>
      exact diag_of_eq (Diag.comp (Diag.whiskerRight (.F i) (hF i ν) (Diag.dot _ i)) ih)
        fun M _ => rfl

omit [AddCommGroup Λ] in
/-- A cup with `m` dots is a diagram. -/
lemma diag_cupDots (ν : Λ) (i : I) (m : ℕ) :
    Diag D pairing Z ν .one (.comp (.F i) (.E i)) (fun M _ => (D.cupDots i m).app M) := by
  induction m with
  | zero => exact Diag.cup ν i
  | succ m ih =>
      exact diag_of_eq (Diag.comp ih (Diag.whiskerLeft (.F i) (Diag.dot ν i))) fun M _ => rfl

end Basic

/-! ### Step 1: the first adjunction -/

section Step1

variable [AddCommGroup Λ] {α : I → Λ}
  (hE : ∀ i lam M, D.wt lam M → D.wt (lam + α i) ((D.E i).obj M))
  (hF : ∀ i lam M, D.wt lam M → D.wt (lam - α i) ((D.F i).obj M))

omit [AddCommGroup Λ] in
/-- Cast of a `𝒢`-linear family along the right unit, on the source. -/
lemma lin_rightUnitL {lam : Λ} {W X : Word I} {f : WtFamily D lam (.comp W .one) X}
    (hf : f ∈ LinFamily 𝒢 lam _ _) : (f : WtFamily D lam W X) ∈ LinFamily 𝒢 lam W X :=
  lin_of_eq (lin_comp (lin_of_diag₀ (pairing := 0) (Diag.rightUnit_inv lam W)) hf)
    fun _ _ => Category.id_comp _

omit [AddCommGroup Λ] in
/-- Cast of a `𝒢`-linear family along the right unit, on the target. -/
lemma lin_rightUnitR {lam : Λ} {W X : Word I} {f : WtFamily D lam X (.comp W .one)}
    (hf : f ∈ LinFamily 𝒢 lam _ _) : (f : WtFamily D lam X W) ∈ LinFamily 𝒢 lam X W :=
  lin_of_eq (lin_comp hf (lin_of_diag₀ (pairing := 0) (Diag.rightUnit_hom lam W)))
    fun _ _ => Category.comp_id _

omit [AddCommGroup Λ] in
/-- Cast of a `𝒢`-linear family along the left unit, on the source. -/
lemma lin_leftUnitL {lam : Λ} {W X : Word I} {f : WtFamily D lam (.comp .one W) X}
    (hf : f ∈ LinFamily 𝒢 lam _ _) : (f : WtFamily D lam W X) ∈ LinFamily 𝒢 lam W X :=
  lin_of_eq (lin_comp (lin_of_diag₀ (pairing := 0) (Diag.leftUnit_inv lam W)) hf)
    fun _ _ => Category.id_comp _

include hE in
/-- **Step 1.** Under `hEE`, every `𝒢`-linear family `φ : 1 ⇒ F_i E_i` is a diagram:
`φ = F_i(ψ) ∘ η_i` with `ψ := ε_i E_i ∘ E_i(φ) : E_i ⇒ E_i` (triangle identity of `E_i ⊣ F_i`). -/
theorem diag_of_linFamily_one_FE {i : I} {lam : Λ}
    (hEE : ∀ ψ ∈ LinFamily 𝒢 lam (.E i) (.E i), Diag D pairing Z lam _ _ ψ)
    (φ : WtFamily D lam .one (.comp (.F i) (.E i))) (hφ : φ ∈ LinFamily 𝒢 lam _ _) :
    Diag D pairing Z lam _ _ φ := by
  -- `ψ_N = ε_{E N} ∘ E(φ_N)`
  have l₁ : ((fun N h => (D.E i).map (φ N h)) : WtFamily D lam (.E i)
      (.comp (.E i) (.comp (.F i) (.E i)))) ∈
        LinFamily 𝒢 lam (.E i) (.comp (.E i) (.comp (.F i) (.E i))) :=
    lin_rightUnitL (lin_whiskerLeft (.E i) hφ)
  have d₂ : Diag D pairing (CentralSystem.empty D) lam (.comp (.E i) (.comp (.F i) (.E i))) (.E i)
      (fun N _ => (D.ε i).app ((D.E i).obj N)) :=
    diag_leftUnitR (diag_assocL_hom
      (Diag.whiskerRight (.E i) (fun N h => hE i lam N h) (Diag.cap (lam + α i) i)))
  have hψ := hEE _ (lin_comp l₁ (lin_of_diag₀ d₂))
  refine diag_of_eq (Diag.comp (Diag.cup lam i) (Diag.whiskerLeft (.F i) hψ)) fun M h => ?_
  exact adj_aux₁ i (φ M h)

include hF in
/-- **Step 1, dual.** Under `hFF`, every `𝒢`-linear family `φ : E_i F_i ⇒ 1` is a diagram:
`φ = ε_i ∘ E_i(ψ')` with `ψ' := F_i(φ) ∘ η_i F_i : F_i ⇒ F_i`. -/
theorem diag_of_linFamily_EF_one {i : I} {lam : Λ}
    (hFF : ∀ ψ ∈ LinFamily 𝒢 lam (.F i) (.F i), Diag D pairing Z lam _ _ ψ)
    (φ : WtFamily D lam (.comp (.E i) (.F i)) .one) (hφ : φ ∈ LinFamily 𝒢 lam _ _) :
    Diag D pairing Z lam _ _ φ := by
  have d₁ : Diag D pairing (CentralSystem.empty D) lam (.F i) (.comp (.F i) (.comp (.E i) (.F i)))
      (fun N _ => (D.η i).app ((D.F i).obj N)) :=
    diag_assocR_hom (diag_leftUnitL
      (Diag.whiskerRight (.F i) (fun N h => hF i lam N h) (Diag.cup (lam - α i) i)))
  have l₂ : ((fun N h => (D.F i).map (φ N h)) : WtFamily D lam
      (.comp (.F i) (.comp (.E i) (.F i))) (.F i)) ∈
        LinFamily 𝒢 lam (.comp (.F i) (.comp (.E i) (.F i))) (.F i) :=
    lin_rightUnitR (lin_whiskerLeft (.F i) hφ)
  have hψ := hFF _ (lin_comp (lin_of_diag₀ d₁) l₂)
  refine diag_of_eq (Diag.comp (Diag.whiskerLeft (.E i) hψ) (Diag.cap lam i)) fun M h => ?_
  exact adj_aux₂ i (φ M h)

end Step1

/-! ### Step 2: the inversion relations -/

section Step2

variable [AddCommGroup Λ] {α : I → Λ}
  (hE : ∀ i lam M, D.wt lam M → D.wt (lam + α i) ((D.E i).obj M))
  (hF : ∀ i lam M, D.wt lam M → D.wt (lam - α i) ((D.F i).obj M))

include hE hF in
/-- **Step 2, `1 ⇒ E_i F_i`.** Under the inversion relations, `hbase`, `hEE` and `hFF`, every
`𝒢`-linear family `a : 1 ⇒ E_i F_i` is a diagram.  If `⟨lam, α_i^∨⟩ = c ≥ 0`,
`a = σ' ∘ (σ ∘ a) + ∑_m γ_m ∘ (capDots_m ∘ a)`; if `⟨lam, α_i^∨⟩ = -c ≤ 0`, `a = σ' ∘ (σ ∘ a)`,
where `σ'`, `γ_m` are the entries of the inverse of `ρ_{i,lam}` (diagrams: generators of (R4),
`Diag.rhoPosInv`, `Diag.rhoPosInvDot`),
`σ ∘ a : 1 ⇒ F_i E_i` is a diagram by Step 1 and `capDots_m ∘ a` is central by `hbase`. -/
theorem diag_of_linFamily_one_EF (i : I) (lam : Λ)
    (hbase : LinFamily 𝒢 lam .one .one ⊆ Z lam)
    (hEE : ∀ ψ ∈ LinFamily 𝒢 lam (.E i) (.E i), Diag D pairing Z lam _ _ ψ)
    (hρpos : ∀ (c : ℕ), pairing lam i = c → ∀ M, D.wt lam M → D.RhoPosInvertibleAt i c M)
    (hρneg : ∀ (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M, D.wt lam M →
      D.RhoNegInvertibleAt i c M)
    (a : WtFamily D lam .one (.comp (.E i) (.F i))) (ha : a ∈ LinFamily 𝒢 lam _ _) :
    Diag D pairing Z lam _ _ a := by
  have hσlin : ((fun M _ => (D.σ i i).app M) : WtFamily D lam (.comp (.E i) (.F i))
      (.comp (.F i) (.E i))) ∈ LinFamily 𝒢 lam (.comp (.E i) (.F i)) (.comp (.F i) (.E i)) :=
    lin_of_diag₀ (pairing := pairing) (diag_sigma hE hF lam i)
  have hstep1 : Diag D pairing Z lam .one (.comp (.F i) (.E i))
      (fun M h => a M h ≫ (D.σ i i).app M) :=
    diag_of_linFamily_one_FE hE hEE _ (lin_comp ha hσlin)
  rcases Int.natAbs_eq (pairing lam i) with hc | hc
  · set c := (pairing lam i).natAbs
    choose σ' γ hspec using fun M (h : D.wt lam M) => hρpos c hc M h
    -- the entries of the inverse of `ρ_{i,lam}` are diagrams (generators of (R4))
    have hσ' : Diag D pairing Z lam (.comp (.F i) (.E i)) (.comp (.E i) (.F i))
        (fun M h => σ' M h) :=
      Diag.rhoPosInv i c hc _ (fun m M h => γ M h m) hspec
    have hγ : ∀ m : Fin c, Diag D pairing Z lam .one (.comp (.E i) (.F i))
        (fun M h => γ M h m) :=
      Diag.rhoPosInvDot i c hc (fun M h => σ' M h) (fun m M h => γ M h m) hspec
    -- the summands
    have hz : ∀ m : Fin c, Diag D pairing Z lam .one .one
        (fun M h => a M h ≫ (D.capDots i m).app M) :=
      fun m => Diag.central _ _ (hbase (lin_comp ha
        (lin_of_diag₀ (pairing := pairing) (diag_capDots hF lam i m))))
    refine diag_of_eq (Diag.add (Diag.comp hstep1 hσ')
      (diag_sum Finset.univ _ fun m => Diag.comp (hz m) (hγ m))) fun M h => ?_
    exact split_left (a M h) _ _ _ _ (hspec M h).1
  · set c := (pairing lam i).natAbs
    choose σ' δ hspec using fun M (h : D.wt lam M) => hρneg c hc M h
    have hσ' : Diag D pairing Z lam (.comp (.F i) (.E i)) (.comp (.E i) (.F i))
        (fun M h => σ' M h) :=
      Diag.rhoNegInv i c hc _ (fun m M h => δ M h m) hspec
    refine diag_of_eq (Diag.comp hstep1 hσ') fun M h => ?_
    exact split_left' (a M h) _ _ (hspec M h).2.1

include hE hF in
/-- **Step 2, `F_i E_i ⇒ 1`.** Under the inversion relations, `hbase`, `hEE` and `hFF`, every
`𝒢`-linear family `b : F_i E_i ⇒ 1` is a diagram.  If `⟨lam, α_i^∨⟩ ≥ 0`,
`b = (b ∘ σ) ∘ σ'`; if `⟨lam, α_i^∨⟩ = -c ≤ 0`,
`b = (b ∘ σ) ∘ σ' + ∑_m (b ∘ cupDots_m) ∘ δ_m`. -/
theorem diag_of_linFamily_FE_one (i : I) (lam : Λ)
    (hbase : LinFamily 𝒢 lam .one .one ⊆ Z lam)
    (hFF : ∀ ψ ∈ LinFamily 𝒢 lam (.F i) (.F i), Diag D pairing Z lam _ _ ψ)
    (hρpos : ∀ (c : ℕ), pairing lam i = c → ∀ M, D.wt lam M → D.RhoPosInvertibleAt i c M)
    (hρneg : ∀ (c : ℕ), pairing lam i = -(c : ℤ) → ∀ M, D.wt lam M →
      D.RhoNegInvertibleAt i c M)
    (b : WtFamily D lam (.comp (.F i) (.E i)) .one) (hb : b ∈ LinFamily 𝒢 lam _ _) :
    Diag D pairing Z lam _ _ b := by
  have hσlin : ((fun M _ => (D.σ i i).app M) : WtFamily D lam (.comp (.E i) (.F i))
      (.comp (.F i) (.E i))) ∈ LinFamily 𝒢 lam (.comp (.E i) (.F i)) (.comp (.F i) (.E i)) :=
    lin_of_diag₀ (pairing := pairing) (diag_sigma hE hF lam i)
  have hstep1 : Diag D pairing Z lam (.comp (.E i)
      (.F i)) .one (fun M h => (D.σ i i).app M ≫ b M h) :=
    diag_of_linFamily_EF_one hF hFF _ (lin_comp hσlin hb)
  rcases Int.natAbs_eq (pairing lam i) with hc | hc
  · set c := (pairing lam i).natAbs
    choose σ' γ hspec using fun M (h : D.wt lam M) => hρpos c hc M h
    have hσ' : Diag D pairing Z lam (.comp (.F i) (.E i)) (.comp (.E i) (.F i))
        (fun M h => σ' M h) :=
      Diag.rhoPosInv i c hc _ (fun m M h => γ M h m) hspec
    refine diag_of_eq (Diag.comp hσ' hstep1) fun M h => ?_
    exact split_right' (b M h) _ _ (hspec M h).2.1
  · set c := (pairing lam i).natAbs
    choose σ' δ hspec using fun M (h : D.wt lam M) => hρneg c hc M h
    -- the entries of the inverse of `ρ_{i,lam}` are diagrams (generators of (R4))
    have hσ' : Diag D pairing Z lam (.comp (.F i) (.E i)) (.comp (.E i) (.F i))
        (fun M h => σ' M h) :=
      Diag.rhoNegInv i c hc _ (fun m M h => δ M h m) hspec
    have hδ : ∀ m : Fin c, Diag D pairing Z lam (.comp (.F i) (.E i)) .one
        (fun M h => δ M h m) :=
      Diag.rhoNegInvDot i c hc (fun M h => σ' M h) (fun m M h => δ M h m) hspec
    have hz : ∀ m : Fin c, Diag D pairing Z lam .one .one
        (fun M h => (D.cupDots i m).app M ≫ b M h) :=
      fun m => Diag.central _ _ (hbase (lin_comp
        (lin_of_diag₀ (pairing := pairing) (diag_cupDots lam i m)) hb))
    refine diag_of_eq (Diag.add (Diag.comp hσ' hstep1)
      (diag_sum Finset.univ _ fun m => Diag.comp (hδ m) (hz m))) fun M h => ?_
    exact split_right (b M h) _ _ _ _ (hspec M h).1

end Step2

/-! ### An abstract criterion for `hEE` / `hFF` -/

section Basis

variable {lam : Λ}

/-- Transport of an expansion `ψ_M = ∑ d^t ∘ U(β_t)` along a strongly equivariant functor
compatible with `ψ` and with the dot `d`. -/
lemma expansion_map {U : Word I} {d ψ : WtFamily D lam U U} {b : ℕ} (G : StrEquivEnd D)
    (hdG : G.CompatWith d) (hψG : G.CompatWith ψ) (M : V) (h : D.wt lam M)
    (β : Fin b → (M ⟶ M))
    (hβ : ψ M h = ∑ t : Fin b, endPow (d M h) t ≫ (U.functor D).map (β t)) :
    ψ (G.G.obj M) (G.map_wt lam M h) = ∑ t : Fin b, endPow (d (G.G.obj M) (G.map_wt lam M h)) t ≫
      (U.functor D).map (G.G.map (β t)) := by
  rw [← cancel_mono ((G.ζW U).hom.app M), ← hψG M h, hβ, Functor.map_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hpow : (G.ζW U).hom.app M ≫ endPow (G.G.map (d M h)) t =
      endPow (d (G.G.obj M) (G.map_wt lam M h)) t ≫ (G.ζW U).hom.app M :=
    endPow_comm (hdG M h) t
  have hnat := (G.ζW U).hom.naturality (β t)
  simp only [Functor.comp_map] at hnat
  rw [Functor.map_comp, ← Category.assoc, map_endPow, hpow, Category.assoc, Category.assoc]
  congr 1
  exact hnat.symm

/-- **Abstract criterion for `hEE`/`hFF`.**  Let `d : U ⇒ U` be a dot (a diagram without central
elements) such that the coefficients of expansions `∑_{t<b} d^t ∘ U(γ_t)` are unique (`huniq`),
and let `X₀` be an object of weight `lam` such that every object of weight `lam` is a retract of
some `G(X₀)`, `G ∈ 𝒢`.  If a `𝒢`-linear family `ψ : U ⇒ U` has an expansion at `X₀`, then `ψ`
is a diagram: its coefficients form `𝒢`-linear endomorphisms of the identity, which are central
by `hbase`. -/
theorem diag_of_basis (hbase : LinFamily 𝒢 lam .one .one ⊆ Z lam)
    {U : Word I} (d : WtFamily D lam U U) (hd₀ : Diag D pairing (CentralSystem.empty D) lam U U d)
    (hd : Diag D pairing Z lam U U d) (b : ℕ)
    (huniq : ∀ (M M' : V) (h : D.wt lam M) (γ γ' : Fin b → (M ⟶ M')),
      ∑ t : Fin b, endPow (d M h) t ≫ (U.functor D).map (γ t) =
        ∑ t : Fin b, endPow (d M h) t ≫ (U.functor D).map (γ' t) → γ = γ')
    (X₀ : V) (hX₀ : D.wt lam X₀)
    (hret : ∀ M, D.wt lam M → ∃ G ∈ 𝒢, ∃ (ι : M ⟶ G.G.obj X₀) (π : G.G.obj X₀ ⟶ M),
      ι ≫ π = 𝟙 M)
    (ψ : WtFamily D lam U U) (hψ : ψ ∈ LinFamily 𝒢 lam U U)
    (hex : ∃ β : Fin b → (X₀ ⟶ X₀),
      ψ X₀ hX₀ = ∑ t : Fin b, endPow (d X₀ hX₀) t ≫ (U.functor D).map (β t)) :
    Diag D pairing Z lam U U ψ := by
  have hdlin : d ∈ LinFamily 𝒢 lam U U := lin_of_diag₀ hd₀
  -- existence of an expansion at every object
  have hall : ∀ M (h : D.wt lam M), ∃ β : Fin b → (M ⟶ M),
      ψ M h = ∑ t : Fin b, endPow (d M h) t ≫ (U.functor D).map (β t) := by
    intro M h
    obtain ⟨G, hG, ι, π, hιπ⟩ := hret M h
    obtain ⟨β, hβ⟩ := hex
    have hGX := expansion_map G (hdlin.2 G hG) (hψ.2 G hG) X₀ hX₀ β hβ
    set h' := G.map_wt lam X₀ hX₀
    refine ⟨fun t => ι ≫ G.G.map (β t) ≫ π, ?_⟩
    have e1 : ψ M h = (U.functor D).map ι ≫ ψ _ h' ≫ (U.functor D).map π := by
      rw [← Category.assoc, ← hψ.1 M _ h h' ι, Category.assoc, ← Functor.map_comp, hιπ,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have hpow : ∀ t, (U.functor D).map ι ≫ endPow (d _ h') t =
        endPow (d M h) t ≫ (U.functor D).map ι :=
      fun t => endPow_comm (hdlin.1 M _ h h' ι).symm t
    rw [e1, hGX, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Category.assoc, ← Category.assoc ((U.functor D).map ι), hpow, Category.assoc,
      Functor.map_comp, Functor.map_comp]
  choose β hβ using hall
  -- the coefficients are `𝒢`-linear endomorphisms of the identity
  have hβlin : ∀ t, ((fun M h => β M h t) : WtFamily D lam .one .one) ∈ LinFamily 𝒢 lam .one .one := by
    intro t
    refine ⟨fun M M' h h' f => ?_, fun G hG M h => ?_⟩
    · have := huniq M M' h (fun t => β M h t ≫ f) (fun t => f ≫ β M' h' t) (by
        simp only [Functor.map_comp, ← Category.assoc, ← Preadditive.sum_comp, ← hβ M h]
        rw [hψ.1 M M' h h' f, hβ M' h', Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Category.assoc, endPow_comm (hdlin.1 M M' h h' f).symm t, Category.assoc])
      exact congrFun this t
    · simp only [StrEquivEnd.ζW_one_hom_app]
      erw [Category.id_comp, Category.comp_id]
      have := huniq _ _ (G.map_wt lam M h) (fun t => G.G.map (β M h t))
        (fun t => β _ (G.map_wt lam M h) t)
        ((expansion_map G (hdlin.2 G hG) (hψ.2 G hG) M h (β M h) (hβ M h)).symm.trans
          (hβ _ _))
      exact congrFun this t
  -- conclusion
  refine diag_of_eq (diag_sum Finset.univ
    (fun (t : Fin b) M h => endPow (d M h) t ≫ (U.functor D).map (β M h t)) fun t => ?_)
    fun M h => (hβ M h).symm
  exact Diag.comp (diag_endPow hd t) (diag_rightUnitR (diag_rightUnitL
    (Diag.whiskerLeft U (Diag.central _ _ (hbase (hβlin t))))))

end Basis

end SecondAdjunction

end CatSW

/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.VmnObjects
public import CategoricalSchurWeyl.Soergel.KLLocal

/-!
# Merging and splitting blocks with `E_i^b` and `F_i^b` (paper, Lemma 6.7)

Fix a weak composition `ν`, a colour `i : Fin n`, and write `(ν_i, ν_{i+1}) = (a, b)`.  Put
`ν^{(r)} = ν + r α_i` (`iterAlpha ν i r`, `0 ≤ r ≤ b`) and `μ = ν^{(b)}`, so that
`(μ_i, μ_{i+1}) = (a + b, 0)` and `L(ν^{(r)}) ⊆ L(μ)` for all `r` (`L_iterAlpha_subset`).

## Words

* `letterBimod k m (e, i)`: `Ebimod k m i` if `e = true`, `Fbimod k m i` if `e = false`;
* `wordBimod k m W`, `W : List (Bool × Fin n)`: `wordBimod [] = 𝟙`, `wordBimod (x :: W) =
  letterBimod x ≫ wordBimod W` (the leftmost letter is applied last, as in the paper);
* `wordObj k m W M = wordBimod k m W ≫ M`; `wordBimodAppendIso`, `wordObjAppendIso`.

## Lemma 6.7

* `Echain ν i N r = K_r ≫ (K_{r-1} ≫ ⋯ ≫ (K_1 ≫ N))`, `K_r = Bim ν^{(r-1)} ν^{(r)}` (the paper's
  `E_i(ν^{(r-1)})`), and `Epow ν i b = Echain ν i (𝟙 _) b` (the paper's
  `K_b ⊗ ⋯ ⊗ K_1`, with a trailing identity 1-morphism);
* `Fchain μ i N' s`, `Fpow μ i b`: the same for `F_i`, going down from `μ` with `μ_{i+1} = 0`
  through `μ^{[s]} = μ - s α_i` (`iterSub μ i s`);
* **`Epow_iso`** (Lemma 6.7 (1)) and **`Fpow_iso`** (Lemma 6.7 (2)): `Epow ν i b` (resp.
  `Fpow μ i b`) is degree-`0` isomorphic to a direct sum of `b!` shifted copies of
  `stepBimod (L μ) (L ν)` (resp. `stepBimod (L ν) (L μ)`), i.e. of the ring `R^{L(ν)}` viewed as an
  `(R^{L(μ)}, R^{L(ν)})`-bimodule (resp. `(R^{L(ν)}, R^{L(μ)})`-bimodule).

## Global consequences (used for Lemma 6.8)

* `isGradedSummand_E_pow`: for `N : R^{L(ν)} ⟶ R`, `inflate μ (stepBimod (L μ) (L ν) ≫ N)` is, up to
  a grading shift, a graded direct summand of `E_i^b (inflate ν N)`
  (`wordObj (replicate b (true, i)) (inflate ν N)`);
* `isGradedSummand_F_pow`: for `μ` with `μ_{i+1} = 0`, `b ≤ μ_i`, `ν = μ - b α_i` and
  `N' : R^{L(μ)} ⟶ R`, `inflate ν (stepBimod (L ν) (L μ) ≫ N')` is, up to a grading shift, a
  graded direct summand of `F_i^b (inflate μ N')`;
* the all-degree retract versions `retract_E_pow`, `retract_F_pow`.

The proof of the summand statements: `K_r` is free as a right `R^{L(ν^{(r-1)})}`-module with a
basis `1, ξ, …` starting with `1`, and `R^{L(μ)}` acts on both sides of every `K_r` in the same way
(it is contained in all the rings `R^{L(ν^{(r)})}`); hence "coefficient of `1`" is a map of
`(R^{L(μ)}, -)`-bimodules splitting `y ↦ 1 ⊗ y` (`isGradedSummand_ringE`, `isGradedSummand_ringF`).
For the full decomposition, all coefficients are used: `R^{Jc} ≅ ⊕_{c<b} R^I{-2c}`
(`exists_ringDecompE`, `exists_ringDecompF`), iterated along the chains
(`isShiftedCopies_Echain`, `isShiftedCopies_Fchain`); the shifts are `-2(c_1 + ⋯ + c_b)`.
-/

@[expose] public section

open CategoryTheory Bicategory

namespace CatSW

namespace Vmn

universe u

open WeakComp GrBimod

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### Words in the `E_i` and `F_i` -/

section Words

variable (k m)

/-- The bimodule of a letter: `(true, i) ↦ E_i`, `(false, i) ↦ F_i`. -/
noncomputable def letterBimod (x : Bool × Fin n) : AA k n m ⟶ AA k n m :=
  cond x.1 (Ebimod k m x.2) (Fbimod k m x.2)

/-- The bimodule of a word: `wordBimod [] = 𝟙`, `wordBimod (x :: W) = letterBimod x ≫ wordBimod W`
(so the leftmost letter of `W` is applied last to `wordBimod W ≫ M`). -/
noncomputable def wordBimod : List (Bool × Fin n) → (AA k n m ⟶ AA k n m)
  | [] => 𝟙 _
  | x :: W => letterBimod k m x ≫ wordBimod W

/-- A word applied to an object: `W(M) = wordBimod W ≫ M`. -/
noncomputable def wordObj (W : List (Bool × Fin n)) (M : AA k n m ⟶ RR k m) : AA k n m ⟶ RR k m :=
  wordBimod k m W ≫ M

variable {k m}

@[simp] lemma wordBimod_nil : wordBimod k m ([] : List (Bool × Fin n)) = 𝟙 _ := rfl

@[simp] lemma wordBimod_cons (x : Bool × Fin n) (W : List (Bool × Fin n)) :
    wordBimod k m (x :: W) = letterBimod k m x ≫ wordBimod k m W := rfl

/-- `wordBimod (W ++ W') ≅ wordBimod W ≫ wordBimod W'` (degree `0`). -/
noncomputable def wordBimodAppendIso :
    ∀ (W W' : List (Bool × Fin n)), wordBimod k m (W ++ W') ≅ wordBimod k m W ≫ wordBimod k m W'
  | [], _ => (Bicategory.leftUnitor _).symm
  | x :: W, W' => Bicategory.whiskerLeftIso (letterBimod k m x) (wordBimodAppendIso W W') ≪≫
      (Bicategory.associator _ _ _).symm

lemma wordBimodAppendIso_hom_isHomogeneous :
    ∀ (W W' : List (Bool × Fin n)), (wordBimodAppendIso (k := k) (m := m) W W').hom.IsHomogeneous 0
  | [], _ => GrAlg.leftUnitor_inv_isHomogeneous _
  | x :: W, W' => by
    have := (GrAlg.whiskerLeft_isHomogeneous (letterBimod k m x)
      (wordBimodAppendIso_hom_isHomogeneous W W')).comp
      (GrAlg.associator_inv_isHomogeneous (letterBimod k m x) (wordBimod k m W) (wordBimod k m W'))
    simpa [wordBimodAppendIso] using this

/-- `(W ++ W')(M) ≅ W(W'(M))` (degree `0`). -/
noncomputable def wordObjAppendIso (W W' : List (Bool × Fin n)) (M : AA k n m ⟶ RR k m) :
    wordObj k m (W ++ W') M ≅ wordObj k m W (wordObj k m W' M) :=
  Bicategory.whiskerRightIso (wordBimodAppendIso W W') M ≪≫ Bicategory.associator _ _ _

lemma wordObjAppendIso_hom_isHomogeneous (W W' : List (Bool × Fin n)) (M : AA k n m ⟶ RR k m) :
    (wordObjAppendIso (k := k) W W' M).hom.IsHomogeneous 0 := by
  have := (GrAlg.whiskerRight_isHomogeneous (wordBimodAppendIso_hom_isHomogeneous W W') M).comp
    (GrAlg.associator_hom_isHomogeneous _ _ M)
  exact this

end Words

/-! ### Iterated moves `ν + r α_i` and `μ - s α_i` -/

section Iter

/-- `ν^{(r)} = ν + r α_i` (the paper's `ν^{(r)}`); the move stops once the `(i+1)`-st part is `0`,
so this is only meaningful for `r ≤ ν_{i+1}`. -/
def iterAlpha (ν : WeakComp n m) (i : Fin n) : ℕ → WeakComp n m
  | 0 => ν
  | r + 1 => if h : 0 < (iterAlpha ν i r).1 i.succ then addAlpha (iterAlpha ν i r) i h
      else iterAlpha ν i r

/-- `μ^{[s]} = μ - s α_i`; the move stops once the `i`-th part is `0`, so this is only meaningful
for `s ≤ μ_i`. -/
def iterSub (μ : WeakComp n m) (i : Fin n) : ℕ → WeakComp n m
  | 0 => μ
  | s + 1 => if h : 0 < (iterSub μ i s).1 i.castSucc then subAlpha (iterSub μ i s) i h
      else iterSub μ i s

@[simp] lemma iterAlpha_zero (ν : WeakComp n m) (i : Fin n) : iterAlpha ν i 0 = ν := rfl

@[simp] lemma iterSub_zero (μ : WeakComp n m) (i : Fin n) : iterSub μ i 0 = μ := rfl

/-- The parts of `ν + r α_i`. -/
lemma iterAlpha_apply (ν : WeakComp n m) (i : Fin n) {r : ℕ} (hr : r ≤ ν.1 i.succ)
    (l : Fin (n + 1)) :
    (iterAlpha ν i r).1 l =
      if l = i.castSucc then ν.1 l + r else if l = i.succ then ν.1 l - r else ν.1 l := by
  induction r generalizing l with
  | zero => simp
  | succ r ih =>
    have hpos : 0 < (iterAlpha ν i r).1 i.succ := by
      rw [ih (by omega)]; simp [(castSucc_ne_succ i).symm]; omega
    simp only [iterAlpha, hpos, ↓reduceDIte]
    rw [addAlpha_apply, ih (by omega)]
    have h1 : (l : ℕ) = i ↔ l = i.castSucc := by simp [Fin.ext_iff]
    have h2 : (l : ℕ) = i + 1 ↔ l = i.succ := by simp [Fin.ext_iff]
    by_cases hl1 : l = i.castSucc
    · subst hl1; simp; omega
    · by_cases hl2 : l = i.succ
      · subst hl2; simp [(castSucc_ne_succ i).symm]; omega
      · simp [hl1, hl2, h1, h2]

lemma iterAlpha_pos (ν : WeakComp n m) (i : Fin n) {r : ℕ} (hr : r < ν.1 i.succ) :
    0 < (iterAlpha ν i r).1 i.succ := by
  rw [iterAlpha_apply ν i hr.le]; simp [(castSucc_ne_succ i).symm]; omega

lemma iterAlpha_succ (ν : WeakComp n m) (i : Fin n) {r : ℕ} (hr : r < ν.1 i.succ) :
    iterAlpha ν i (r + 1) = addAlpha (iterAlpha ν i r) i (iterAlpha_pos ν i hr) := by
  simp only [iterAlpha, (iterAlpha_pos ν i hr), ↓reduceDIte]

/-- `(ν^{(r)}, ν^{(r+1)})` is a step of colour `i`. -/
lemma stepRel_iterAlpha (ν : WeakComp n m) (i : Fin n) {r : ℕ} (hr : r < ν.1 i.succ) :
    StepRel i (iterAlpha ν i r) (iterAlpha ν i (r + 1)) := by
  rw [iterAlpha_succ ν i hr]; exact StepRel.of_addAlpha _

/-- The parts of `μ - s α_i`. -/
lemma iterSub_apply (μ : WeakComp n m) (i : Fin n) {s : ℕ} (hs : s ≤ μ.1 i.castSucc)
    (l : Fin (n + 1)) :
    (iterSub μ i s).1 l =
      if l = i.succ then μ.1 l + s else if l = i.castSucc then μ.1 l - s else μ.1 l := by
  induction s generalizing l with
  | zero => simp
  | succ s ih =>
    have hpos : 0 < (iterSub μ i s).1 i.castSucc := by
      rw [ih (by omega)]; simp [castSucc_ne_succ i]; omega
    simp only [iterSub, hpos, ↓reduceDIte]
    rw [subAlpha_apply, ih (by omega)]
    have h1 : (l : ℕ) = i ↔ l = i.castSucc := by simp [Fin.ext_iff]
    have h2 : (l : ℕ) = i + 1 ↔ l = i.succ := by simp [Fin.ext_iff]
    by_cases hl2 : l = i.succ
    · subst hl2; simp; omega
    · by_cases hl1 : l = i.castSucc
      · subst hl1; simp [castSucc_ne_succ i]; omega
      · simp [hl1, hl2, h1, h2]

lemma iterSub_pos (μ : WeakComp n m) (i : Fin n) {s : ℕ} (hs : s < μ.1 i.castSucc) :
    0 < (iterSub μ i s).1 i.castSucc := by
  rw [iterSub_apply μ i hs.le]; simp [castSucc_ne_succ i]; omega

lemma iterSub_succ (μ : WeakComp n m) (i : Fin n) {s : ℕ} (hs : s < μ.1 i.castSucc) :
    iterSub μ i (s + 1) = subAlpha (iterSub μ i s) i (iterSub_pos μ i hs) := by
  simp only [iterSub, (iterSub_pos μ i hs), ↓reduceDIte]

/-- `(μ^{[s+1]}, μ^{[s]})` is a step of colour `i`. -/
lemma stepRel_iterSub (μ : WeakComp n m) (i : Fin n) {s : ℕ} (hs : s < μ.1 i.castSucc) :
    StepRel i (iterSub μ i (s + 1)) (iterSub μ i s) :=
  stepRel_iff_subAlpha.2 ⟨iterSub_pos μ i hs, iterSub_succ μ i hs⟩

@[simp] lemma iterAlpha_succ_self (ν : WeakComp n m) (i : Fin n) :
    (iterAlpha ν i (ν.1 i.succ)).1 i.succ = 0 := by
  rw [iterAlpha_apply ν i le_rfl]; simp [(castSucc_ne_succ i).symm]

@[simp] lemma iterAlpha_castSucc_self (ν : WeakComp n m) (i : Fin n) :
    (iterAlpha ν i (ν.1 i.succ)).1 i.castSucc = ν.1 i.castSucc + ν.1 i.succ := by
  rw [iterAlpha_apply ν i le_rfl]; simp

/-- `(ν + b α_i) - b α_i = ν` for `b = ν_{i+1}`. -/
lemma iterSub_iterAlpha (ν : WeakComp n m) (i : Fin n) :
    iterSub (iterAlpha ν i (ν.1 i.succ)) i (ν.1 i.succ) = ν := by
  apply Subtype.ext; funext l
  rw [iterSub_apply _ i (by simp), iterAlpha_apply ν i le_rfl]
  by_cases hl2 : l = i.succ
  · subst hl2; simp [(castSucc_ne_succ i).symm]
  · by_cases hl1 : l = i.castSucc
    · subst hl1; simp [castSucc_ne_succ i]
    · simp [hl1, hl2]

/-- Partial sums of `ν + r α_i`: only `k_{i+1}` moves, by `r`. -/
lemma partialSumNat_iterAlpha (ν : WeakComp n m) (i : Fin n) {r : ℕ} (hr : r ≤ ν.1 i.succ)
    (l : ℕ) :
    partialSumNat (iterAlpha ν i r) l = partialSumNat ν l + if l = (i : ℕ) + 1 then r else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterAlpha_succ ν i (by omega), partialSumNat_addAlpha, ih (by omega)]
    split_ifs <;> omega

/-- Partial sums of `μ - s α_i`: only `k_{i+1}` moves, by `-s`. -/
lemma partialSumNat_iterSub (μ : WeakComp n m) (i : Fin n) {s : ℕ} (hs : s ≤ μ.1 i.castSucc)
    (l : ℕ) :
    partialSumNat (iterSub μ i s) l + (if l = (i : ℕ) + 1 then s else 0) = partialSumNat μ l := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [iterSub_succ μ i (by omega), ← ih (by omega), ← partialSumNat_subAlpha _ i
      (iterSub_pos μ i (by omega)) l]
    split_ifs <;> omega

/-- `k_{i+2}(ν) = k_{i+1}(ν) + ν_{i+1}`. -/
lemma partialSumNat_succ_succ (ν : WeakComp n m) (i : Fin n) :
    partialSumNat ν ((i : ℕ) + 2) = partialSumNat ν ((i : ℕ) + 1) + ν.1 i.succ :=
  partialSumNat_succ_of_lt ν i.succ

/-- `L(ν^{(r)}) ⊆ L(ν^{(b)})`, `b = ν_{i+1}` (i.e. `R^{L(μ)} ⊆ R^{L(ν^{(r)})}`). -/
lemma L_iterAlpha_subset (ν : WeakComp n m) (i : Fin n) {r : ℕ} (hr : r ≤ ν.1 i.succ) :
    L (iterAlpha ν i r) ⊆ L (iterAlpha ν i (ν.1 i.succ)) := by
  intro j hj
  rw [mem_L_iff_nat] at hj ⊢
  intro l hl
  rw [partialSumNat_iterAlpha ν i le_rfl]
  have := hj l hl
  rw [partialSumNat_iterAlpha ν i hr] at this
  split_ifs at this ⊢ with h
  · have h2 := hj ((i : ℕ) + 2) (by omega)
    rw [partialSumNat_iterAlpha ν i hr, ite_eq_right (by omega), partialSumNat_succ_succ] at h2
    subst h; omega
  · exact this

/-- `L(μ^{[s]}) ⊆ L(μ)` when `μ_{i+1} = 0`. -/
lemma L_iterSub_subset (μ : WeakComp n m) (i : Fin n) (hμ : μ.1 i.succ = 0) {s : ℕ}
    (hs : s ≤ μ.1 i.castSucc) : L (iterSub μ i s) ⊆ L μ := by
  intro j hj
  rw [mem_L_iff_nat] at hj ⊢
  intro l hl
  have := hj l hl
  have e := partialSumNat_iterSub μ i hs l
  split_ifs at e with h
  · have h2 := hj ((i : ℕ) + 2) (by omega)
    have e2 := partialSumNat_iterSub μ i hs ((i : ℕ) + 2)
    rw [ite_eq_right (by omega), add_zero] at e2
    have e3 := partialSumNat_succ_succ μ i
    rw [hμ, add_zero] at e3
    subst h; omega
  · omega

end Iter


/-! ### The ring-level retraction: coefficient of `1` -/

section RingRetract

variable [IsDomain k] {I J Jc : Set (Fin (m - 1))} {q : Fin m} {b : ℕ}

/-- The coefficient of `1 = ξ^0` in the basis `1, ξ, …, ξ^{b-1}` of `R^{Jc}` over `R^I`
(when `Jc` singles out `q` from `I` and the `I`-block of `q` has `b > 0` elements). -/
noncomputable def coeffOneLin (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b)
    (hb0 : 0 < b) : Rinv k m Jc →ₗ[k] Rinv k m I where
  toFun x := Rinv.mk (coeffs I Jc q b (x : MvPolynomial (Fin m) k) ⟨0, hb0⟩) (coeffs_mem _ _)
  map_add' x y := Rinv.ext (by
    simp [coeffs_add hq hb (Rinv.coe_mem x) (Rinv.coe_mem y)])
  map_smul' c x := Rinv.ext (by
    simp [coeffs_smul hq hb c (Rinv.coe_mem x)])

lemma coe_coeffOneLin (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) (hb0 : 0 < b)
    (x : Rinv k m Jc) :
    (coeffOneLin hq hb hb0 x : MvPolynomial (Fin m) k) =
      coeffs I Jc q b (x : MvPolynomial (Fin m) k) ⟨0, hb0⟩ := rfl

lemma coeffOneLin_mul (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) (hb0 : 0 < b)
    {s : MvPolynomial (Fin m) k} (hs : s ∈ invariants k m I) (x y : Rinv k m Jc)
    (hy : (y : MvPolynomial (Fin m) k) = s * x) :
    (coeffOneLin hq hb hb0 y : MvPolynomial (Fin m) k) = s * coeffOneLin hq hb hb0 x := by
  simp [coe_coeffOneLin, hy, coeffs_mul_left hq hb hs (Rinv.coe_mem x)]

/-- `κ(s) = s` for `s ∈ R^I`. -/
lemma coeffOneLin_incl (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) (hb0 : 0 < b)
    (hcI : Jc ⊆ I) (x : Rinv k m I) : coeffOneLin hq hb hb0 (Rinv.incl hcI x) = x := by
  apply Rinv.ext
  have h := coeffs_mul_left (k := k) hq hb (Rinv.coe_mem x) (one_mem (invariants k m Jc))
  rw [mul_one, coeffs_one hq hb hb0] at h
  rw [coe_coeffOneLin, Rinv.coe_incl, h]
  simp

lemma coeffOneLin_mem_deg (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) (hb0 : 0 < b)
    {d : ℤ} {x : Rinv k m Jc} (hx : x ∈ (Rinv k m Jc).deg d) :
    coeffOneLin hq hb hb0 x ∈ (Rinv k m I).deg d := by
  have := coeffs_mem_polyDeg hq hb (Rinv.coe_mem x) (Rinv.mem_deg.1 hx) ⟨0, hb0⟩
  rw [Rinv.mem_deg, coe_coeffOneLin]
  simpa using this

variable (hcI : Jc ⊆ I) (hIJ : I ⊆ J)

/-- The inclusion `R^I → R^{Jc}` as a map of `(R^J, R^I)`-bimodules (degree `0`). -/
noncomputable def ringIncE :
    GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (GrAlg.Hom.id (Rinv k m I)) ⟶
      GrBimod.ofAlgHoms (Rinv.incl (k := k) (hcI.trans hIJ)) (Rinv.incl hcI) :=
  Hom.ofHomogeneous (M := GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (GrAlg.Hom.id (Rinv k m I)))
    (N := GrBimod.ofAlgHoms (Rinv.incl (k := k) (hcI.trans hIJ)) (Rinv.incl hcI))
    (Rinv.incl (k := k) hcI).toAlgHom.toLinearMap 0
    ⟨fun a x => map_mul (Rinv.incl (k := k) hcI).toAlgHom _ _,
      fun c x => map_mul (Rinv.incl (k := k) hcI).toAlgHom _ _⟩
    (fun d x hx => by rw [add_zero]; exact (Rinv.incl (k := k) hcI).map_mem hx)

/-- The coefficient of `1` as a map of `(R^J, R^I)`-bimodules `R^{Jc} → R^I` (degree `0`). -/
noncomputable def ringProjE (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b)
    (hb0 : 0 < b) :
    GrBimod.ofAlgHoms (Rinv.incl (k := k) (hcI.trans hIJ)) (Rinv.incl hcI) ⟶
      GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (GrAlg.Hom.id (Rinv k m I)) :=
  Hom.ofHomogeneous (M := GrBimod.ofAlgHoms (Rinv.incl (k := k) (hcI.trans hIJ)) (Rinv.incl hcI))
    (N := GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (GrAlg.Hom.id (Rinv k m I)))
    (coeffOneLin hq hb hb0) 0
    ⟨fun a x => Rinv.ext (by
        change (coeffOneLin hq hb hb0 (Rinv.incl (hcI.trans hIJ) a * (show Rinv k m Jc from x)) :
            MvPolynomial (Fin m) k) =
          ((Rinv.incl hIJ a * coeffOneLin hq hb hb0 x : Rinv k m I) : MvPolynomial (Fin m) k)
        rw [Rinv.coe_mul, Rinv.coe_incl]
        exact coeffOneLin_mul hq hb hb0 (invariants_antitone hIJ (Rinv.coe_mem a)) x _ rfl),
      fun c x => Rinv.ext (by
        change (coeffOneLin hq hb hb0 (Rinv.incl hcI c * (show Rinv k m Jc from x)) : MvPolynomial (Fin m) k) =
          ((c * coeffOneLin hq hb hb0 x : Rinv k m I) : MvPolynomial (Fin m) k)
        rw [Rinv.coe_mul]
        exact coeffOneLin_mul hq hb hb0 (Rinv.coe_mem c) x _ rfl)⟩
    (fun d x hx => by rw [add_zero]; exact coeffOneLin_mem_deg hq hb hb0 hx)

lemma ringIncE_ringProjE (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) (hb0 : 0 < b) :
    ringIncE (k := k) hcI hIJ ≫ ringProjE hcI hIJ hq hb hb0 = 𝟙 _ :=
  GrBimod.hom_ext_apply fun x => coeffOneLin_incl hq hb hb0 hcI x

/-- `R^I` is a graded direct summand of `R^{Jc}` as `(R^J, R^I)`-bimodules. -/
lemma isGradedSummand_ringE (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b)
    (hb0 : 0 < b) :
    IsGradedSummand (GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (GrAlg.Hom.id (Rinv k m I)))
      (GrBimod.ofAlgHoms (Rinv.incl (k := k) (hcI.trans hIJ)) (Rinv.incl hcI)) :=
  ⟨ringIncE hcI hIJ, ringProjE hcI hIJ hq hb hb0, Hom.ofHomogeneous_isHomogeneous _ _ _ _,
    Hom.ofHomogeneous_isHomogeneous _ _ _ _, ringIncE_ringProjE hcI hIJ hq hb hb0⟩

/-- `R^I` is a graded direct summand of `R^{Jc}` as `(R^I, R^J)`-bimodules. -/
lemma isGradedSummand_ringF (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b)
    (hb0 : 0 < b) :
    IsGradedSummand (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m I)) (Rinv.incl (k := k) hIJ))
      (GrBimod.ofAlgHoms (Rinv.incl (k := k) hcI) (Rinv.incl (k := k) (hcI.trans hIJ))) := by
  refine ⟨Hom.ofHomogeneous (M := GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m I))
      (Rinv.incl (k := k) hIJ))
      (N := GrBimod.ofAlgHoms (Rinv.incl (k := k) hcI) (Rinv.incl (k := k) (hcI.trans hIJ)))
      (Rinv.incl (k := k) hcI).toAlgHom.toLinearMap 0
      ⟨fun a x => map_mul (Rinv.incl (k := k) hcI).toAlgHom _ _,
        fun c x => map_mul (Rinv.incl (k := k) hcI).toAlgHom _ _⟩
      (fun d x hx => by rw [add_zero]; exact (Rinv.incl (k := k) hcI).map_mem hx),
    Hom.ofHomogeneous (M := GrBimod.ofAlgHoms (Rinv.incl (k := k) hcI)
      (Rinv.incl (k := k) (hcI.trans hIJ)))
      (N := GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m I)) (Rinv.incl (k := k) hIJ))
      (coeffOneLin hq hb hb0) 0
      ⟨fun a x => Rinv.ext (by
          change (coeffOneLin hq hb hb0 (Rinv.incl hcI a * (show Rinv k m Jc from x)) : MvPolynomial (Fin m) k) =
            ((a * coeffOneLin hq hb hb0 x : Rinv k m I) : MvPolynomial (Fin m) k)
          rw [Rinv.coe_mul]
          exact coeffOneLin_mul hq hb hb0 (Rinv.coe_mem a) x _ rfl),
        fun c x => Rinv.ext (by
          change (coeffOneLin hq hb hb0 (Rinv.incl (hcI.trans hIJ) c * (show Rinv k m Jc from x)) :
              MvPolynomial (Fin m) k) =
            ((Rinv.incl hIJ c * coeffOneLin hq hb hb0 x : Rinv k m I) : MvPolynomial (Fin m) k)
          rw [Rinv.coe_mul, Rinv.coe_incl]
          exact coeffOneLin_mul hq hb hb0 (invariants_antitone hIJ (Rinv.coe_mem c)) x _ rfl)⟩
      (fun d x hx => by rw [add_zero]; exact coeffOneLin_mem_deg hq hb hb0 hx),
    Hom.ofHomogeneous_isHomogeneous _ _ _ _, Hom.ofHomogeneous_isHomogeneous _ _ _ _,
    GrBimod.hom_ext_apply fun x => coeffOneLin_incl hq hb hb0 hcI x⟩

end RingRetract


/-! ### The ring-level decomposition: all coefficients -/

section RingDecomp

variable [IsDomain k] {I J Jc : Set (Fin (m - 1))} {q : Fin m} {b : ℕ}

/-- The coefficient of `ξ^c` in the basis `1, ξ, …, ξ^{b-1}` of `R^{Jc}` over `R^I`. -/
noncomputable def coeffLinR (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) (c : Fin b) :
    Rinv k m Jc →ₗ[k] Rinv k m I where
  toFun x := Rinv.mk (coeffs I Jc q b (x : MvPolynomial (Fin m) k) c) (coeffs_mem _ _)
  map_add' x y := Rinv.ext (by
    simp [coeffs_add hq hb (Rinv.coe_mem x) (Rinv.coe_mem y)])
  map_smul' a x := Rinv.ext (by
    simp [coeffs_smul hq hb a (Rinv.coe_mem x)])

lemma coe_coeffLinR (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) (c : Fin b)
    (x : Rinv k m Jc) :
    (coeffLinR hq hb c x : MvPolynomial (Fin m) k) =
      coeffs I Jc q b (x : MvPolynomial (Fin m) k) c := rfl

lemma coeffLinR_mul (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) (c : Fin b)
    {s : MvPolynomial (Fin m) k} (hs : s ∈ invariants k m I) (x y : Rinv k m Jc)
    (hy : (y : MvPolynomial (Fin m) k) = s * x) :
    (coeffLinR hq hb c y : MvPolynomial (Fin m) k) = s * coeffLinR hq hb c x := by
  simp [coe_coeffLinR, hy, coeffs_mul_left hq hb hs (Rinv.coe_mem x)]

/-- Multiplication by `ξ^c`, `R^I → R^{Jc}`. -/
noncomputable def mulXpowLin (hq : SinglesOut I Jc q) (hcI : Jc ⊆ I) (c : ℕ) :
    Rinv k m I →ₗ[k] Rinv k m Jc where
  toFun y := Rinv.mk ((y : MvPolynomial (Fin m) k) * MvPolynomial.X q ^ c)
    (mul_mem (invariants_antitone hcI (Rinv.coe_mem y)) (pow_mem (hq.X_mem k) c))
  map_add' x y := Rinv.ext (by simp [add_mul])
  map_smul' a x := Rinv.ext (by simp)

lemma coeffLinR_mulXpowLin (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b)
    (hcI : Jc ⊆ I) (c c' : Fin b) (y : Rinv k m I) :
    coeffLinR hq hb c (mulXpowLin hq hcI c' y) = if c' = c then y else 0 := by
  apply Rinv.ext
  have h := coeffs_mul_left (k := k) hq hb (Rinv.coe_mem y) (pow_mem (hq.X_mem k) (c' : ℕ))
  rw [coeffs_X_pow hq hb c'] at h
  rw [coe_coeffLinR]
  change coeffs I Jc q b ((y : MvPolynomial (Fin m) k) * MvPolynomial.X q ^ (c' : ℕ)) c = _
  rw [h]
  by_cases hc : c = c'
  · subst hc; simp
  · simp [hc, Ne.symm hc]

lemma sum_mulXpowLin_coeffLinR (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b)
    (hcI : Jc ⊆ I) (x : Rinv k m Jc) :
    ∑ c : Fin b, mulXpowLin hq hcI c (coeffLinR hq hb c x) = x := by
  apply Rinv.ext
  rw [Rinv.coe_sum]
  conv_rhs => rw [sum_coeffs hq hb (Rinv.coe_mem x)]
  exact Finset.sum_congr rfl fun c _ => rfl

lemma coeffLinR_mem_deg (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) (c : Fin b)
    {d : ℤ} {x : Rinv k m Jc} (hx : x ∈ (Rinv k m Jc).deg d) :
    coeffLinR hq hb c x ∈ (Rinv k m I).deg (d - 2 * (c : ℕ)) := by
  have := coeffs_mem_polyDeg hq hb (Rinv.coe_mem x) (Rinv.mem_deg.1 hx) c
  rw [Rinv.mem_deg, coe_coeffLinR]
  exact this

omit [IsDomain k] in
lemma mulXpowLin_mem_deg (hq : SinglesOut I Jc q) (hcI : Jc ⊆ I) (c : ℕ) {d : ℤ}
    {y : Rinv k m I} (hy : y ∈ (Rinv k m I).deg d) :
    mulXpowLin hq hcI c y ∈ (Rinv k m Jc).deg (d + 2 * c) := by
  rw [Rinv.mem_deg]
  have hX : (MvPolynomial.X q : MvPolynomial (Fin m) k).IsWeightedHomogeneous (twoWeight m) 2 :=
    X_mem_polyDeg q
  have := (Rinv.mem_deg.1 hy : (y : MvPolynomial (Fin m) k).IsWeightedHomogeneous
    (twoWeight m) d).mul (hX.pow c)
  have e : d + 2 * (c : ℤ) = d + c • (2 : ℤ) := by rw [nsmul_eq_mul]; ring
  rw [e]
  exact this

variable (hcI : Jc ⊆ I) (hIJ : I ⊆ J)

/-- **One-step decomposition (E-shape).**  `R^{Jc} ≅ ⊕_{c < b} R^I{-2c}` as `(R^J, R^I)`-bimodules
(degree `0`), via the basis `1, ξ, …, ξ^{b-1}`. -/
lemma exists_ringDecompE (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) :
    ∃ e : GrBimod.ofAlgHoms (Rinv.incl (k := k) (hcI.trans hIJ)) (Rinv.incl hcI) ≅
      GrBimod.directSum (fun c : Fin b =>
        (GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (GrAlg.Hom.id (Rinv k m I))).shift
          (-(2 * (c : ℕ) : ℤ))), e.hom.IsHomogeneous 0 := by
  let Y := GrBimod.ofAlgHoms (Rinv.incl (k := k) (hcI.trans hIJ)) (Rinv.incl hcI)
  let Xb := GrBimod.ofAlgHoms (Rinv.incl (k := k) hIJ) (GrAlg.Hom.id (Rinv k m I))
  let p : ∀ c : Fin b, Y ⟶ Xb.shift (-(2 * (c : ℕ) : ℤ)) := fun c =>
    Hom.ofHomogeneous (M := Y) (N := Xb.shift (-(2 * (c : ℕ) : ℤ))) (coeffLinR hq hb c) 0
      ⟨fun a x => Rinv.ext (by
          change (coeffLinR hq hb c (Rinv.incl (hcI.trans hIJ) a * (show Rinv k m Jc from x)) :
              MvPolynomial (Fin m) k) =
            ((Rinv.incl hIJ a * coeffLinR hq hb c x : Rinv k m I) : MvPolynomial (Fin m) k)
          rw [Rinv.coe_mul, Rinv.coe_incl]
          exact coeffLinR_mul hq hb c (invariants_antitone hIJ (Rinv.coe_mem a)) x _ rfl),
        fun a x => Rinv.ext (by
          change (coeffLinR hq hb c (Rinv.incl hcI a * (show Rinv k m Jc from x)) :
              MvPolynomial (Fin m) k) =
            ((a * coeffLinR hq hb c x : Rinv k m I) : MvPolynomial (Fin m) k)
          rw [Rinv.coe_mul]
          exact coeffLinR_mul hq hb c (Rinv.coe_mem a) x _ rfl)⟩
      (fun d x hx => by
        show coeffLinR hq hb c x ∈ (Rinv k m I).deg (d + 0 + -(2 * (c : ℕ) : ℤ))
        have := coeffLinR_mem_deg hq hb c hx
        rwa [add_zero, ← sub_eq_add_neg])
  let i : ∀ c : Fin b, Xb.shift (-(2 * (c : ℕ) : ℤ)) ⟶ Y := fun c =>
    Hom.ofHomogeneous (M := Xb.shift (-(2 * (c : ℕ) : ℤ))) (N := Y) (mulXpowLin hq hcI c) 0
      ⟨fun a y => Rinv.ext (by
          change ((Rinv.incl hIJ a * (show Rinv k m I from y) : Rinv k m I) :
              MvPolynomial (Fin m) k) * MvPolynomial.X q ^ (c : ℕ) =
            ((Rinv.incl (hcI.trans hIJ) a * mulXpowLin hq hcI c y : Rinv k m Jc) :
              MvPolynomial (Fin m) k)
          exact mul_assoc _ _ _),
        fun a y => Rinv.ext (by
          change (((a * (show Rinv k m I from y)) : Rinv k m I) : MvPolynomial (Fin m) k) *
              MvPolynomial.X q ^ (c : ℕ) =
            ((Rinv.incl hcI a * mulXpowLin hq hcI c y : Rinv k m Jc) : MvPolynomial (Fin m) k)
          exact mul_assoc _ _ _)⟩
      (fun d y hy => by
        have := mulXpowLin_mem_deg hq hcI (c : ℕ) (d := d + -(2 * (c : ℕ) : ℤ)) hy
        show mulXpowLin hq hcI c y ∈ (Rinv k m Jc).deg (d + 0)
        convert this using 2; ring)
  have hip : ∀ c c', i c ≫ p c' = if h : c = c' then eqToHom (congrArg
      (fun c : Fin b => Xb.shift (-(2 * (c : ℕ) : ℤ))) h) else 0 := by
    intro c c'
    split_ifs with h
    · subst h
      exact GrBimod.hom_ext_apply fun y => by
        exact (coeffLinR_mulXpowLin hq hb hcI c c y).trans (ite_eq_left rfl)
    · exact GrBimod.hom_ext_apply fun y => by
        exact (coeffLinR_mulXpowLin hq hb hcI c' c y).trans (ite_eq_right h)
  have htot : ∑ c, p c ≫ i c = 𝟙 Y := GrBimod.hom_ext_apply fun x => by
    rw [GrBimod.sum_toLin', LinearMap.sum_apply]
    exact sum_mulXpowLin_coeffLinR hq hb hcI x
  exact ⟨GrBimod.isoDirectSumOfTotal _ p i hip htot,
    GrBimod.isoDirectSumOfTotal_hom_isHomogeneous _ _ _ _ _ fun c =>
      Hom.ofHomogeneous_isHomogeneous _ _ _ _⟩

/-- **One-step decomposition (F-shape).**  `R^{Jc} ≅ ⊕_{c < b} R^I{-2c}` as `(R^I, R^J)`-bimodules
(degree `0`), via the basis `1, ξ, …, ξ^{b-1}`. -/
lemma exists_ringDecompF (hq : SinglesOut I Jc q) (hb : (blockOf I q).card = b) :
    ∃ e : GrBimod.ofAlgHoms (Rinv.incl (k := k) hcI) (Rinv.incl (k := k) (hcI.trans hIJ)) ≅
      GrBimod.directSum (fun c : Fin b =>
        (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m I)) (Rinv.incl (k := k) hIJ)).shift
          (-(2 * (c : ℕ) : ℤ))), e.hom.IsHomogeneous 0 := by
  let Y := GrBimod.ofAlgHoms (Rinv.incl (k := k) hcI) (Rinv.incl (k := k) (hcI.trans hIJ))
  let Xb := GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m I)) (Rinv.incl (k := k) hIJ)
  let p : ∀ c : Fin b, Y ⟶ Xb.shift (-(2 * (c : ℕ) : ℤ)) := fun c =>
    Hom.ofHomogeneous (M := Y) (N := Xb.shift (-(2 * (c : ℕ) : ℤ))) (coeffLinR hq hb c) 0
      ⟨fun a x => Rinv.ext (by
          change (coeffLinR hq hb c (Rinv.incl hcI a * (show Rinv k m Jc from x)) :
              MvPolynomial (Fin m) k) =
            ((a * coeffLinR hq hb c x : Rinv k m I) : MvPolynomial (Fin m) k)
          rw [Rinv.coe_mul]
          exact coeffLinR_mul hq hb c (Rinv.coe_mem a) x _ rfl),
        fun a x => Rinv.ext (by
          change (coeffLinR hq hb c (Rinv.incl (hcI.trans hIJ) a * (show Rinv k m Jc from x)) :
              MvPolynomial (Fin m) k) =
            ((Rinv.incl hIJ a * coeffLinR hq hb c x : Rinv k m I) : MvPolynomial (Fin m) k)
          rw [Rinv.coe_mul, Rinv.coe_incl]
          exact coeffLinR_mul hq hb c (invariants_antitone hIJ (Rinv.coe_mem a)) x _ rfl)⟩
      (fun d x hx => by
        show coeffLinR hq hb c x ∈ (Rinv k m I).deg (d + 0 + -(2 * (c : ℕ) : ℤ))
        have := coeffLinR_mem_deg hq hb c hx
        rwa [add_zero, ← sub_eq_add_neg])
  let i : ∀ c : Fin b, Xb.shift (-(2 * (c : ℕ) : ℤ)) ⟶ Y := fun c =>
    Hom.ofHomogeneous (M := Xb.shift (-(2 * (c : ℕ) : ℤ))) (N := Y) (mulXpowLin hq hcI c) 0
      ⟨fun a y => Rinv.ext (by
          change (((a * (show Rinv k m I from y)) : Rinv k m I) : MvPolynomial (Fin m) k) *
              MvPolynomial.X q ^ (c : ℕ) =
            ((Rinv.incl hcI a * mulXpowLin hq hcI c y : Rinv k m Jc) : MvPolynomial (Fin m) k)
          exact mul_assoc _ _ _),
        fun a y => Rinv.ext (by
          change ((Rinv.incl hIJ a * (show Rinv k m I from y) : Rinv k m I) :
              MvPolynomial (Fin m) k) * MvPolynomial.X q ^ (c : ℕ) =
            ((Rinv.incl (hcI.trans hIJ) a * mulXpowLin hq hcI c y : Rinv k m Jc) :
              MvPolynomial (Fin m) k)
          exact mul_assoc _ _ _)⟩
      (fun d y hy => by
        have := mulXpowLin_mem_deg hq hcI (c : ℕ) (d := d + -(2 * (c : ℕ) : ℤ)) hy
        show mulXpowLin hq hcI c y ∈ (Rinv k m Jc).deg (d + 0)
        convert this using 2; ring)
  have hip : ∀ c c', i c ≫ p c' = if h : c = c' then eqToHom (congrArg
      (fun c : Fin b => Xb.shift (-(2 * (c : ℕ) : ℤ))) h) else 0 := by
    intro c c'
    split_ifs with h
    · subst h
      exact GrBimod.hom_ext_apply fun y => by
        exact (coeffLinR_mulXpowLin hq hb hcI c c y).trans (ite_eq_left rfl)
    · exact GrBimod.hom_ext_apply fun y => by
        exact (coeffLinR_mulXpowLin hq hb hcI c' c y).trans (ite_eq_right h)
  have htot : ∑ c, p c ≫ i c = 𝟙 Y := GrBimod.hom_ext_apply fun x => by
    rw [GrBimod.sum_toLin', LinearMap.sum_apply]
    exact sum_mulXpowLin_coeffLinR hq hb hcI x
  exact ⟨GrBimod.isoDirectSumOfTotal _ p i hip htot,
    GrBimod.isoDirectSumOfTotal_hom_isHomogeneous _ _ _ _ _ fun c =>
      Hom.ofHomogeneous_isHomogeneous _ _ _ _⟩

end RingDecomp

/-! ### The composites of Lemma 6.7 -/

section Chains

variable (k)

/-- `Echain ν i N r = K_r ≫ (K_{r-1} ≫ ⋯ ≫ (K_1 ≫ N))` with `K_r = Bim ν^{(r-1)} ν^{(r)}` (the
paper's `E_i(ν^{(r-1)})`, the bimodule of the `r`-th application of `E_i`). -/
noncomputable def Echain {B : GrAlg k} (ν : WeakComp n m) (i : Fin n) (N : Rinv k m (L ν) ⟶ B) :
    (r : ℕ) → (Rinv k m (L (iterAlpha ν i r)) ⟶ B)
  | 0 => N
  | r + 1 => Bim k (iterAlpha ν i r) (iterAlpha ν i (r + 1)) ≫ Echain ν i N r

/-- `Fchain μ i N' s = G_s ≫ (G_{s-1} ≫ ⋯ ≫ (G_1 ≫ N'))` with `G_s = Bim μ^{[s-1]} μ^{[s]}` (the
paper's `F_i(μ^{[s-1]})`, the bimodule of the `s`-th application of `F_i`). -/
noncomputable def Fchain {B : GrAlg k} (μ : WeakComp n m) (i : Fin n) (N' : Rinv k m (L μ) ⟶ B) :
    (s : ℕ) → (Rinv k m (L (iterSub μ i s)) ⟶ B)
  | 0 => N'
  | s + 1 => Bim k (iterSub μ i s) (iterSub μ i (s + 1)) ≫ Fchain μ i N' s

/-- The bimodule of `E_i^b 1_ν` (without its overall grading shift): the paper's
`K_b ⊗_{A_{b-1}} ⋯ ⊗_{A_1} K_1` (with a trailing identity 1-morphism `𝟙 (R^{L(ν)})`). -/
noncomputable def Epow (ν : WeakComp n m) (i : Fin n) (b : ℕ) :
    Rinv k m (L (iterAlpha ν i b)) ⟶ Rinv k m (L ν) :=
  Echain k ν i (𝟙 _) b

/-- The bimodule of `F_i^b 1_μ` (without its overall grading shift), with a trailing identity. -/
noncomputable def Fpow (μ : WeakComp n m) (i : Fin n) (b : ℕ) :
    Rinv k m (L (iterSub μ i b)) ⟶ Rinv k m (L μ) :=
  Fchain k μ i (𝟙 _) b

variable {k}

@[simp] lemma Echain_zero {B : GrAlg k} (ν : WeakComp n m) (i : Fin n) (N : Rinv k m (L ν) ⟶ B) :
    Echain k ν i N 0 = N := rfl

lemma Echain_succ {B : GrAlg k} (ν : WeakComp n m) (i : Fin n) (N : Rinv k m (L ν) ⟶ B) (r : ℕ) :
    Echain k ν i N (r + 1) = Bim k (iterAlpha ν i r) (iterAlpha ν i (r + 1)) ≫ Echain k ν i N r :=
  rfl

@[simp] lemma Fchain_zero {B : GrAlg k} (μ : WeakComp n m) (i : Fin n) (N : Rinv k m (L μ) ⟶ B) :
    Fchain k μ i N 0 = N := rfl

lemma Fchain_succ {B : GrAlg k} (μ : WeakComp n m) (i : Fin n) (N : Rinv k m (L μ) ⟶ B) (s : ℕ) :
    Fchain k μ i N (s + 1) = Bim k (iterSub μ i s) (iterSub μ i (s + 1)) ≫ Fchain k μ i N s :=
  rfl

end Chains


/-! ### Local summands along the chains -/

section LocalChains

variable [IsDomain k] {B : GrAlg k}

/-- One `E`-step: for a step `(ρ, ρ')` of colour `i` and `L ρ, L ρ' ⊆ J`, the bimodule
`R^{L ρ} ⊗ X` (as an `(R^J, -)`-bimodule) is a graded direct summand of
`R^{L ρ'} ⊗ E_i(ρ) ⊗ X`. -/
lemma isGradedSummand_Estep {i : Fin n} {ρ ρ' : WeakComp n m} (hs : StepRel i ρ ρ')
    {J : Set (Fin (m - 1))} (hρ : L ρ ⊆ J) (hρ' : L ρ' ⊆ J) (X : Rinv k m (L ρ) ⟶ B) :
    IsGradedSummand
      (GrBimod.ofAlgHoms (Rinv.incl (k := k) hρ) (GrAlg.Hom.id (Rinv k m (L ρ))) ≫ X)
      (GrBimod.ofAlgHoms (Rinv.incl (k := k) hρ') (GrAlg.Hom.id (Rinv k m (L ρ'))) ≫
        (Bim k ρ ρ' ≫ X)) := by
  have hq : SinglesOut (L ρ) (L ρ' ∩ L ρ) (xi ρ i hs.pos) := by
    have := singlesOut_right ρ i hs.pos
    rw [Jplus, ← hs.eq_addAlpha, Set.inter_comm] at this
    exact this
  have h1 := (isGradedSummand_ringE (k := k) (Set.inter_subset_right : L ρ' ∩ L ρ ⊆ L ρ) hρ hq
    (card_right ρ i hs.pos) hs.pos).tensor (IsGradedSummand.refl X)
  let e₁ : GrBimod.ofAlgHoms (Rinv.incl (k := k) hρ') (GrAlg.Hom.id (Rinv k m (L ρ'))) ≫
      Bim k ρ ρ' ≅ GrBimod.ofAlgHoms (Rinv.incl (k := k) (Set.inter_subset_right.trans hρ))
        (Rinv.incl (k := k) (Set.inter_subset_right : L ρ' ∩ L ρ ⊆ L ρ)) :=
    GrBimod.tensorOfAlgHomsLeftIso (Rinv.incl hρ') (Bim k ρ ρ')
  have he₁ : e₁.hom.IsHomogeneous 0 := GrBimod.tensorOfAlgHomsLeftIso_hom_isHomogeneous _ _
  refine h1.iso_right (GrBimod.tensorIso e₁.symm (Iso.refl X) ≪≫ GrBimod.associatorIso _ _ X) ?_
  exact GrBimod.Iso.trans_hom_isHomogeneous₀
    (GrBimod.tensorIso_hom_isHomogeneous (GrBimod.Iso.symm_hom_isHomogeneous₀ he₁)
      (Hom.isHomogeneous_id _))
    (GrBimod.associatorIso_hom_isHomogeneous _ _ _)

/-- One `F`-step: for a step `(ρ, ρ')` of colour `i` and `L ρ, L ρ' ⊆ J`, the bimodule
`R^{L ρ} ⊗_{R^J} X` is a graded direct summand of `F_i(ρ') ⊗ R^{L ρ'} ⊗_{R^J} X`. -/
lemma isGradedSummand_Fstep {i : Fin n} {ρ ρ' : WeakComp n m} (hs : StepRel i ρ ρ')
    {J : Set (Fin (m - 1))} (hρ : L ρ ⊆ J) (hρ' : L ρ' ⊆ J) (X : Rinv k m J ⟶ B) :
    IsGradedSummand
      (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L ρ))) (Rinv.incl (k := k) hρ) ≫ X)
      (Bim k ρ' ρ ≫
        (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L ρ'))) (Rinv.incl (k := k) hρ') ≫ X)) := by
  have hq : SinglesOut (L ρ) (L ρ ∩ L ρ') (xi ρ i hs.pos) := by
    have := singlesOut_right ρ i hs.pos
    rw [Jplus, ← hs.eq_addAlpha] at this
    exact this
  have h1 := (isGradedSummand_ringF (k := k) (Set.inter_subset_left : L ρ ∩ L ρ' ⊆ L ρ) hρ hq
    (card_right ρ i hs.pos) hs.pos).tensor (IsGradedSummand.refl X)
  let e₁ : Bim k ρ' ρ ≫
      GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L ρ'))) (Rinv.incl (k := k) hρ') ≅
      GrBimod.ofAlgHoms (Rinv.incl (k := k) (Set.inter_subset_left : L ρ ∩ L ρ' ⊆ L ρ))
        (Rinv.incl (k := k) (Set.inter_subset_left.trans hρ)) :=
    GrBimod.tensorOfAlgHomsRightIso (Rinv.incl hρ') (Bim k ρ' ρ)
  have he₁ : e₁.hom.IsHomogeneous 0 := GrBimod.tensorOfAlgHomsRightIso_hom_isHomogeneous _ _
  refine h1.iso_right (GrBimod.tensorIso e₁.symm (Iso.refl X) ≪≫ GrBimod.associatorIso _ _ X) ?_
  exact GrBimod.Iso.trans_hom_isHomogeneous₀
    (GrBimod.tensorIso_hom_isHomogeneous (GrBimod.Iso.symm_hom_isHomogeneous₀ he₁)
      (Hom.isHomogeneous_id _))
    (GrBimod.associatorIso_hom_isHomogeneous _ _ _)

/-- Along the `E`-chain: `R^{L(ν)} ⊗ N` is a graded summand of `R^{L(ν^{(r)})} ⊗ Echain r`, as
`(R^{L(μ)}, -)`-bimodules. -/
lemma isGradedSummand_Echain (ν : WeakComp n m) (i : Fin n) (N : Rinv k m (L ν) ⟶ B) {r : ℕ}
    (hr : r ≤ ν.1 i.succ) :
    IsGradedSummand
      (GrBimod.ofAlgHoms (Rinv.incl (k := k) (L_iterAlpha_subset ν i (Nat.zero_le _)))
        (GrAlg.Hom.id (Rinv k m (L ν))) ≫ N)
      (GrBimod.ofAlgHoms (Rinv.incl (k := k) (L_iterAlpha_subset ν i hr))
        (GrAlg.Hom.id (Rinv k m (L (iterAlpha ν i r)))) ≫ Echain k ν i N r) := by
  induction r with
  | zero => exact IsGradedSummand.refl _
  | succ r ih =>
    exact (ih (by omega)).trans (isGradedSummand_Estep (stepRel_iterAlpha ν i (by omega))
      (L_iterAlpha_subset ν i (by omega)) (L_iterAlpha_subset ν i hr) (Echain k ν i N r))

/-- **Local merge summand.**  `stepBimod (L μ) (L ν) ≫ N` (`μ = ν + ν_{i+1} α_i`) is a graded
direct summand of `Echain ν i N ν_{i+1} = K_b ≫ ⋯ ≫ K_1 ≫ N`. -/
lemma isGradedSummand_Echain_top (ν : WeakComp n m) (i : Fin n) (N : Rinv k m (L ν) ⟶ B) :
    IsGradedSummand (stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) (L ν) ≫ N)
      (Echain k ν i N (ν.1 i.succ)) := by
  have H0 := L_iterAlpha_subset ν i (Nat.zero_le (ν.1 i.succ))
  have h := isGradedSummand_Echain (k := k) ν i N (le_refl (ν.1 i.succ))
  let e : stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) (L ν) ≅
      GrBimod.ofAlgHoms (Rinv.incl (k := k) H0) (GrAlg.Hom.id (Rinv k m (L ν))) :=
    inclBimodIso Set.inter_subset_left Set.inter_subset_right H0 (subset_refl _)
      (Set.inter_eq_right.2 H0)
  refine (h.iso_left (GrBimod.tensorIso e (Iso.refl N)).symm ?_).iso_right
    (GrBimod.leftUnitorIso (Echain k ν i N (ν.1 i.succ))) (GrBimod.leftUnitorIso_hom_isHomogeneous _)
  exact GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.tensorIso_hom_isHomogeneous
    (inclBimodIso_hom_isHomogeneous _ _ _ _ _) (Hom.isHomogeneous_id _))

/-- Along the `F`-chain: `R^{L(μ^{[s]})} ⊗_{R^{L μ}} N'` is a graded summand of `Fchain s`. -/
lemma isGradedSummand_Fchain (μ : WeakComp n m) (i : Fin n) (hμ : μ.1 i.succ = 0)
    (N' : Rinv k m (L μ) ⟶ B) {s : ℕ} (hs : s ≤ μ.1 i.castSucc) :
    IsGradedSummand
      (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L (iterSub μ i s))))
        (Rinv.incl (k := k) (L_iterSub_subset μ i hμ hs)) ≫ N')
      (Fchain k μ i N' s) := by
  induction s with
  | zero =>
    exact IsGradedSummand.of_iso (GrBimod.leftUnitorIso N')
      (GrBimod.leftUnitorIso_hom_isHomogeneous _)
  | succ s ih =>
    exact (isGradedSummand_Fstep (stepRel_iterSub μ i (by omega)) (L_iterSub_subset μ i hμ hs)
      (L_iterSub_subset μ i hμ (by omega)) N').trans
      ((IsGradedSummand.refl (Bim k (iterSub μ i s) (iterSub μ i (s + 1)))).tensor (ih (by omega)))

/-- **Local split summand.**  `stepBimod (L ν) (L μ) ≫ N'` (`ν = μ - b α_i`) is a graded direct
summand of `Fchain μ i N' b`. -/
lemma isGradedSummand_Fchain_top (μ : WeakComp n m) (i : Fin n) (hμ : μ.1 i.succ = 0)
    (N' : Rinv k m (L μ) ⟶ B) {b : ℕ} (hb : b ≤ μ.1 i.castSucc) :
    IsGradedSummand (stepBimod k m (L (iterSub μ i b)) (L μ) ≫ N') (Fchain k μ i N' b) := by
  have Hb := L_iterSub_subset μ i hμ hb
  have h := isGradedSummand_Fchain (k := k) μ i hμ N' hb
  let e : stepBimod k m (L (iterSub μ i b)) (L μ) ≅
      GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L (iterSub μ i b)))) (Rinv.incl (k := k) Hb) :=
    inclBimodIso Set.inter_subset_left Set.inter_subset_right (subset_refl _) Hb
      (Set.inter_eq_left.2 Hb)
  refine h.iso_left (GrBimod.tensorIso e (Iso.refl N')).symm ?_
  exact GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.tensorIso_hom_isHomogeneous
    (inclBimodIso_hom_isHomogeneous _ _ _ _ _) (Hom.isHomogeneous_id _))

end LocalChains


/-! ### Decompositions along the chains -/

section ChainDecomp

/-- "`X` is a direct sum of `N` shifted copies of `R`" (degree-`0` iso). -/
def IsShiftedCopies {A B : GrAlg k} (X R : GrBimod A B) (N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (t : ι → ℤ), Fintype.card ι = N ∧
    ∃ e : X ≅ GrBimod.directSum (fun c : ι => R.shift (t c)), e.hom.IsHomogeneous 0

lemma IsShiftedCopies.refl {A B : GrAlg k} (R : GrBimod A B) : IsShiftedCopies R R 1 := by
  have h1 := GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.shiftZeroIso_hom_isHomogeneous R)
  have h2 : (GrBimod.directSumUniqueIso (fun _ : Unit => R.shift 0)).inv.IsHomogeneous 0 :=
    GrBimod.directSumι_isHomogeneous _ _
  have h3 := h1.comp₀ h2
  exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, rfl,
    (GrBimod.shiftZeroIso R).symm ≪≫ (GrBimod.directSumUniqueIso (fun _ : Unit => R.shift 0)).symm,
    h3⟩

lemma IsShiftedCopies.of_iso {A B : GrAlg k} {X X' R : GrBimod A B} {N : ℕ}
    (h : IsShiftedCopies X R N) (e : X' ≅ X) (he : e.hom.IsHomogeneous 0) :
    IsShiftedCopies X' R N := by
  obtain ⟨ι, _, _, t, hc, f, hf⟩ := h
  exact ⟨ι, inferInstance, inferInstance, t, hc, e ≪≫ f,
    GrBimod.Iso.trans_hom_isHomogeneous₀ he hf⟩

lemma IsShiftedCopies.of_iso_right {A B : GrAlg k} {X R R' : GrBimod A B} {N : ℕ}
    (h : IsShiftedCopies X R N) (e : R ≅ R') (he : e.hom.IsHomogeneous 0) :
    IsShiftedCopies X R' N := by
  obtain ⟨ι, _, _, t, hc, f, hf⟩ := h
  exact ⟨ι, inferInstance, inferInstance, t, hc,
    f ≪≫ GrBimod.directSumIso (fun c => GrBimod.shiftIsoMap e (t c)),
    GrBimod.Iso.trans_hom_isHomogeneous₀ hf (GrBimod.directSumIso_hom_isHomogeneous _
      fun c => GrBimod.shiftIsoMap_hom_isHomogeneous he _)⟩

/-- Transitivity: a sum of `b` shifts of a sum of `N` shifts of `R` is a sum of `b * N` shifts. -/
lemma IsShiftedCopies.trans_sum {A B : GrAlg k} {X Y R : GrBimod A B} {N : ℕ} {β : Type}
    [Fintype β] [DecidableEq β] (hY : IsShiftedCopies Y R N) (s : β → ℤ)
    (e : X ≅ GrBimod.directSum (fun c : β => Y.shift (s c))) (he : e.hom.IsHomogeneous 0) :
    IsShiftedCopies X R (Fintype.card β * N) := by
  obtain ⟨ι, _, _, t, hc, f, hf⟩ := hY
  refine ⟨β × ι, inferInstance, inferInstance, fun q => s q.1 + t q.2,
    by rw [Fintype.card_prod, hc], ?_⟩
  let e₁ := GrBimod.directSumIso (fun c : β => GrBimod.shiftIsoMap f (s c))
  have h₁ : e₁.hom.IsHomogeneous 0 := GrBimod.directSumIso_hom_isHomogeneous _
    fun c => GrBimod.shiftIsoMap_hom_isHomogeneous hf _
  let e₂ := GrBimod.directSumIso (fun c : β =>
    GrBimod.shiftDirectSumIso (fun j : ι => R.shift (t j)) (s c))
  have h₂ : e₂.hom.IsHomogeneous 0 := GrBimod.directSumIso_hom_isHomogeneous _
    fun c => GrBimod.shiftDirectSumIso_hom_isHomogeneous _ _
  let e₃ := GrBimod.directSumIso (fun c : β => GrBimod.directSumIso (fun j : ι =>
    GrBimod.shiftAddIso R (s c) (t j)))
  have h₃ : e₃.hom.IsHomogeneous 0 := GrBimod.directSumIso_hom_isHomogeneous _
    fun c => GrBimod.directSumIso_hom_isHomogeneous _
      fun j => GrBimod.shiftAddIso_hom_isHomogeneous _ _ _
  let e₄ := GrBimod.directSumProdIso (fun (c : β) (j : ι) => R.shift (s c + t j))
  have h₄ : e₄.hom.IsHomogeneous 0 := GrBimod.directSumProdIso_hom_isHomogeneous _
  exact ⟨e ≪≫ e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄, he.comp₀ (h₁.comp₀ (h₂.comp₀ (h₃.comp₀ h₄)))⟩

variable [IsDomain k] {B : GrAlg k}

/-- One `E`-step of the decomposition: `R^{L ρ'} ⊗ E_i(ρ) ⊗ X ≅ ⊕_{c < ρ_{i+1}}
(R^{L ρ} ⊗ X){-2c}` as `(R^J, -)`-bimodules. -/
lemma exists_Estep_decomp {i : Fin n} {ρ ρ' : WeakComp n m} (hs : StepRel i ρ ρ')
    {J : Set (Fin (m - 1))} (hρ : L ρ ⊆ J) (hρ' : L ρ' ⊆ J) (X : Rinv k m (L ρ) ⟶ B) :
    ∃ e : GrBimod.ofAlgHoms (Rinv.incl (k := k) hρ') (GrAlg.Hom.id (Rinv k m (L ρ'))) ≫
        (Bim k ρ ρ' ≫ X) ≅ GrBimod.directSum (fun c : Fin (ρ.1 i.succ) =>
          (GrBimod.ofAlgHoms (Rinv.incl (k := k) hρ) (GrAlg.Hom.id (Rinv k m (L ρ))) ≫ X).shift
            (-(2 * (c : ℕ) : ℤ))), e.hom.IsHomogeneous 0 := by
  have hq : SinglesOut (L ρ) (L ρ' ∩ L ρ) (xi ρ i hs.pos) := by
    have := singlesOut_right ρ i hs.pos
    rw [Jplus, ← hs.eq_addAlpha, Set.inter_comm] at this
    exact this
  obtain ⟨d, hd⟩ := exists_ringDecompE (k := k) (Set.inter_subset_right : L ρ' ∩ L ρ ⊆ L ρ) hρ
    hq (card_right ρ i hs.pos)
  let e₁ : GrBimod.ofAlgHoms (Rinv.incl (k := k) hρ') (GrAlg.Hom.id (Rinv k m (L ρ'))) ≫
      Bim k ρ ρ' ≅ GrBimod.ofAlgHoms (Rinv.incl (k := k) (Set.inter_subset_right.trans hρ))
        (Rinv.incl (k := k) (Set.inter_subset_right : L ρ' ∩ L ρ ⊆ L ρ)) :=
    GrBimod.tensorOfAlgHomsLeftIso (Rinv.incl hρ') (Bim k ρ ρ')
  have he₁ : e₁.hom.IsHomogeneous 0 := GrBimod.tensorOfAlgHomsLeftIso_hom_isHomogeneous _ _
  let f₁ := (GrBimod.associatorIso
    (GrBimod.ofAlgHoms (Rinv.incl (k := k) hρ') (GrAlg.Hom.id (Rinv k m (L ρ')))) (Bim k ρ ρ') X).symm
  have hf₁ : f₁.hom.IsHomogeneous 0 :=
    GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.associatorIso_hom_isHomogeneous _ _ _)
  let f₂ := GrBimod.tensorIso (e₁ ≪≫ d) (Iso.refl X)
  have hf₂ : f₂.hom.IsHomogeneous 0 := GrBimod.tensorIso_hom_isHomogeneous
    (e := e₁ ≪≫ d) (e' := Iso.refl X) (he₁.comp₀ hd) (Hom.isHomogeneous_id _)
  let f₃ := GrBimod.tensorDirectSumLeftIso (fun c : Fin (ρ.1 i.succ) =>
    (GrBimod.ofAlgHoms (Rinv.incl (k := k) hρ) (GrAlg.Hom.id (Rinv k m (L ρ)))).shift
      (-(2 * (c : ℕ) : ℤ))) X
  have hf₃ : f₃.hom.IsHomogeneous 0 := GrBimod.tensorDirectSumLeftIso_hom_isHomogeneous _ _
  let f₄ := GrBimod.directSumIso (fun c : Fin (ρ.1 i.succ) => GrBimod.tensorShiftLeftIso
    (GrBimod.ofAlgHoms (Rinv.incl (k := k) hρ) (GrAlg.Hom.id (Rinv k m (L ρ)))) X
      (-(2 * (c : ℕ) : ℤ)))
  have hf₄ : f₄.hom.IsHomogeneous 0 := GrBimod.directSumIso_hom_isHomogeneous _
    fun c => GrBimod.tensorShiftLeftIso_hom_isHomogeneous _ _ _
  exact ⟨f₁ ≪≫ f₂ ≪≫ f₃ ≪≫ f₄, hf₁.comp₀ (hf₂.comp₀ (hf₃.comp₀ hf₄))⟩

/-- One `F`-step of the decomposition: `F_i(ρ') ⊗ R^{L ρ'} ⊗_{R^J} X ≅
⊕_{c < ρ_{i+1}} (R^{L ρ} ⊗_{R^J} X){-2c}`. -/
lemma exists_Fstep_decomp {i : Fin n} {ρ ρ' : WeakComp n m} (hs : StepRel i ρ ρ')
    {J : Set (Fin (m - 1))} (hρ : L ρ ⊆ J) (hρ' : L ρ' ⊆ J) (X : Rinv k m J ⟶ B) :
    ∃ e : Bim k ρ' ρ ≫
        (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L ρ'))) (Rinv.incl (k := k) hρ') ≫ X) ≅
      GrBimod.directSum (fun c : Fin (ρ.1 i.succ) =>
          (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L ρ))) (Rinv.incl (k := k) hρ) ≫ X).shift
            (-(2 * (c : ℕ) : ℤ))), e.hom.IsHomogeneous 0 := by
  have hq : SinglesOut (L ρ) (L ρ ∩ L ρ') (xi ρ i hs.pos) := by
    have := singlesOut_right ρ i hs.pos
    rw [Jplus, ← hs.eq_addAlpha] at this
    exact this
  obtain ⟨d, hd⟩ := exists_ringDecompF (k := k) (Set.inter_subset_left : L ρ ∩ L ρ' ⊆ L ρ) hρ
    hq (card_right ρ i hs.pos)
  let e₁ : Bim k ρ' ρ ≫
      GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L ρ'))) (Rinv.incl (k := k) hρ') ≅
      GrBimod.ofAlgHoms (Rinv.incl (k := k) (Set.inter_subset_left : L ρ ∩ L ρ' ⊆ L ρ))
        (Rinv.incl (k := k) (Set.inter_subset_left.trans hρ)) :=
    GrBimod.tensorOfAlgHomsRightIso (Rinv.incl hρ') (Bim k ρ' ρ)
  have he₁ : e₁.hom.IsHomogeneous 0 := GrBimod.tensorOfAlgHomsRightIso_hom_isHomogeneous _ _
  let f₁ := (GrBimod.associatorIso (Bim k ρ' ρ)
    (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L ρ'))) (Rinv.incl (k := k) hρ')) X).symm
  have hf₁ : f₁.hom.IsHomogeneous 0 :=
    GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.associatorIso_hom_isHomogeneous _ _ _)
  let f₂ := GrBimod.tensorIso (e₁ ≪≫ d) (Iso.refl X)
  have hf₂ : f₂.hom.IsHomogeneous 0 := GrBimod.tensorIso_hom_isHomogeneous
    (e := e₁ ≪≫ d) (e' := Iso.refl X) (he₁.comp₀ hd) (Hom.isHomogeneous_id _)
  let f₃ := GrBimod.tensorDirectSumLeftIso (fun c : Fin (ρ.1 i.succ) =>
    (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L ρ))) (Rinv.incl (k := k) hρ)).shift
      (-(2 * (c : ℕ) : ℤ))) X
  have hf₃ : f₃.hom.IsHomogeneous 0 := GrBimod.tensorDirectSumLeftIso_hom_isHomogeneous _ _
  let f₄ := GrBimod.directSumIso (fun c : Fin (ρ.1 i.succ) => GrBimod.tensorShiftLeftIso
    (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L ρ))) (Rinv.incl (k := k) hρ)) X
      (-(2 * (c : ℕ) : ℤ)))
  have hf₄ : f₄.hom.IsHomogeneous 0 := GrBimod.directSumIso_hom_isHomogeneous _
    fun c => GrBimod.tensorShiftLeftIso_hom_isHomogeneous _ _ _
  exact ⟨f₁ ≪≫ f₂ ≪≫ f₃ ≪≫ f₄, hf₁.comp₀ (hf₂.comp₀ (hf₃.comp₀ hf₄))⟩

omit [IsDomain k] in
lemma IsShiftedCopies.congr_card {A B : GrAlg k} {X R : GrBimod A B} {N N' : ℕ}
    (h : IsShiftedCopies X R N) (hN : N = N') : IsShiftedCopies X R N' := hN ▸ h

/-- Along the `E`-chain: `R^{L(ν^{(r)})} ⊗ Echain r` is a sum of `b (b-1) ⋯ (b-r+1)` shifted
copies of `R^{L(ν)} ⊗ N`, as `(R^{L(μ)}, -)`-bimodules. -/
lemma isShiftedCopies_Echain (ν : WeakComp n m) (i : Fin n) (N : Rinv k m (L ν) ⟶ B) {r : ℕ}
    (hr : r ≤ ν.1 i.succ) :
    IsShiftedCopies
      (GrBimod.ofAlgHoms (Rinv.incl (k := k) (L_iterAlpha_subset ν i hr))
        (GrAlg.Hom.id (Rinv k m (L (iterAlpha ν i r)))) ≫ Echain k ν i N r)
      (GrBimod.ofAlgHoms (Rinv.incl (k := k) (L_iterAlpha_subset ν i (Nat.zero_le _)))
        (GrAlg.Hom.id (Rinv k m (L ν))) ≫ N) ((ν.1 i.succ).descFactorial r) := by
  induction r with
  | zero => exact IsShiftedCopies.refl _
  | succ r ih =>
    have hs := stepRel_iterAlpha ν i (r := r) (by omega)
    obtain ⟨e, he⟩ := exists_Estep_decomp (k := k) hs (L_iterAlpha_subset ν i (by omega))
      (L_iterAlpha_subset ν i hr) (Echain k ν i N r)
    refine (IsShiftedCopies.trans_sum (ih (by omega)) _ e he).congr_card ?_
    rw [Fintype.card_fin, Nat.descFactorial_succ, iterAlpha_apply ν i (by omega)]
    simp [(castSucc_ne_succ i).symm]

/-- Along the `F`-chain: `Fchain s` is a sum of `s!` shifted copies of
`R^{L(μ^{[s]})} ⊗_{R^{L μ}} N'`. -/
lemma isShiftedCopies_Fchain (μ : WeakComp n m) (i : Fin n) (hμ : μ.1 i.succ = 0)
    (N' : Rinv k m (L μ) ⟶ B) {s : ℕ} (hs : s ≤ μ.1 i.castSucc) :
    IsShiftedCopies (Fchain k μ i N' s)
      (GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L (iterSub μ i s))))
        (Rinv.incl (k := k) (L_iterSub_subset μ i hμ hs)) ≫ N') s.factorial := by
  induction s with
  | zero =>
    exact (IsShiftedCopies.refl N').of_iso_right (GrBimod.leftUnitorIso N').symm
      (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.leftUnitorIso_hom_isHomogeneous _))
  | succ s ih =>
    have hst := stepRel_iterSub μ i (s := s) (by omega)
    obtain ⟨d, hd⟩ := exists_Fstep_decomp (k := k) hst (L_iterSub_subset μ i hμ hs)
      (L_iterSub_subset μ i hμ (by omega)) N'
    have hY := (IsShiftedCopies.trans_sum (IsShiftedCopies.refl _) _ d hd)
    obtain ⟨ι, _, _, t, hc, f, hf⟩ := ih (by omega)
    let G := Bim k (iterSub μ i s) (iterSub μ i (s + 1))
    let Ind := GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L (iterSub μ i s))))
      (Rinv.incl (k := k) (L_iterSub_subset μ i hμ (s := s) (by omega))) ≫ N'
    let e₁ := GrBimod.tensorIso (Iso.refl G) f
    have h₁ : e₁.hom.IsHomogeneous 0 := GrBimod.tensorIso_hom_isHomogeneous (e := Iso.refl G)
      (e' := f) (Hom.isHomogeneous_id _) hf
    let e₂ := GrBimod.tensorDirectSumRightIso G (fun j : ι => Ind.shift (t j))
    have h₂ : e₂.hom.IsHomogeneous 0 := GrBimod.tensorDirectSumRightIso_hom_isHomogeneous _ _
    let e₃ := GrBimod.directSumIso (fun j : ι => GrBimod.tensorShiftRightIso G Ind (t j))
    have h₃ : e₃.hom.IsHomogeneous 0 := GrBimod.directSumIso_hom_isHomogeneous _
      fun j => GrBimod.tensorShiftRightIso_hom_isHomogeneous _ _ _
    have h₄ := h₁.comp₀ (h₂.comp₀ h₃)
    refine (IsShiftedCopies.trans_sum hY t (e₁ ≪≫ e₂ ≪≫ e₃) h₄).congr_card ?_
    rw [hc, Fintype.card_fin, iterSub_apply μ i (by omega), Nat.factorial_succ]
    simp [hμ]
    ring

end ChainDecomp

/-! ### Lemma 6.7 -/

section Lemma67

variable [IsDomain k]

/-- **Lemma 6.7 (1)** (`lem:merge-split`).  Let `(ν_i, ν_{i+1}) = (a, b)` and `μ = ν + b α_i`.
The bimodule of `E_i^b 1_ν` is (degree-`0`) isomorphic to a direct sum of `b!` shifted copies of
`R^{L(ν)}` viewed as an `(R^{L(μ)}, R^{L(ν)})`-bimodule (`stepBimod (L μ) (L ν)`). -/
theorem Epow_iso (ν : WeakComp n m) (i : Fin n) (b : ℕ) (hb : ν.1 i.succ = b) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (t : ι → ℤ), Fintype.card ι = b.factorial ∧
      ∃ e : Epow k ν i b ≅ GrBimod.directSum
          (fun c : ι => (stepBimod k m (L (iterAlpha ν i b)) (L ν)).shift (t c)),
        e.hom.IsHomogeneous 0 := by
  subst hb
  have H0 := L_iterAlpha_subset ν i (Nat.zero_le (ν.1 i.succ))
  have h := isShiftedCopies_Echain (k := k) ν i (𝟙 (Rinv k m (L ν))) (le_refl _)
  have h1 := h.of_iso (GrBimod.leftUnitorIso (Epow k ν i (ν.1 i.succ))).symm
    (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.leftUnitorIso_hom_isHomogeneous _))
  let e : stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) (L ν) ≅
      GrBimod.ofAlgHoms (Rinv.incl (k := k) H0) (GrAlg.Hom.id (Rinv k m (L ν))) :=
    inclBimodIso Set.inter_subset_left Set.inter_subset_right H0 (subset_refl _)
      (Set.inter_eq_right.2 H0)
  have h2 := h1.of_iso_right (GrBimod.rightUnitorIso _ ≪≫ e.symm)
    (GrBimod.Iso.trans_hom_isHomogeneous₀ (GrBimod.rightUnitorIso_hom_isHomogeneous _)
      (GrBimod.Iso.symm_hom_isHomogeneous₀ (inclBimodIso_hom_isHomogeneous _ _ _ _ _)))
  obtain ⟨ι, _, _, t, hc, f, hf⟩ := h2
  exact ⟨ι, inferInstance, inferInstance, t, by rw [hc, Nat.descFactorial_self], f, hf⟩

/-- **Lemma 6.7 (2)** (`lem:merge-split`).  Let `(μ_i, μ_{i+1}) = (a + b, 0)` and
`ν = μ - b α_i`.  The bimodule of `F_i^b 1_μ` is (degree-`0`) isomorphic to a direct sum of `b!`
shifted copies of `R^{L(ν)}` viewed as an `(R^{L(ν)}, R^{L(μ)})`-bimodule
(`stepBimod (L ν) (L μ)`). -/
theorem Fpow_iso (μ : WeakComp n m) (i : Fin n) (hμ : μ.1 i.succ = 0) (b : ℕ)
    (hb : b ≤ μ.1 i.castSucc) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (t : ι → ℤ), Fintype.card ι = b.factorial ∧
      ∃ e : Fpow k μ i b ≅ GrBimod.directSum
          (fun c : ι => (stepBimod k m (L (iterSub μ i b)) (L μ)).shift (t c)),
        e.hom.IsHomogeneous 0 := by
  have Hb := L_iterSub_subset μ i hμ hb
  have h := isShiftedCopies_Fchain (k := k) μ i hμ (𝟙 (Rinv k m (L μ))) hb
  let e : stepBimod k m (L (iterSub μ i b)) (L μ) ≅
      GrBimod.ofAlgHoms (GrAlg.Hom.id (Rinv k m (L (iterSub μ i b)))) (Rinv.incl (k := k) Hb) :=
    inclBimodIso Set.inter_subset_left Set.inter_subset_right (subset_refl _) Hb
      (Set.inter_eq_left.2 Hb)
  have h2 := h.of_iso_right (GrBimod.rightUnitorIso _ ≪≫ e.symm)
    (GrBimod.Iso.trans_hom_isHomogeneous₀ (GrBimod.rightUnitorIso_hom_isHomogeneous _)
      (GrBimod.Iso.symm_hom_isHomogeneous₀ (inclBimodIso_hom_isHomogeneous _ _ _ _ _)))
  exact h2

end Lemma67

/-! ### Global consequences -/

section Global

/-- `E_i` applied to an object concentrated in weight `ρ`: for a step `(ρ, ρ')` of colour `i`,
`E_i (inflate ρ X) ≅ inflate ρ' ((E_i(ρ) ≫ X){ρ_{i+1} - 1})` (degree `0`). -/
lemma exists_EInflateIso {i : Fin n} {ρ ρ' : WeakComp n m} (hs : StepRel i ρ ρ')
    (X : Rinv k m (L ρ) ⟶ RR k m) :
    ∃ e : Ebimod k m i ≫ GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ X ≅
      GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ'
        ((GrBimod.tensor (Bim k ρ ρ') X).shift ((ρ.1 i.succ : ℤ) - 1)),
      e.hom.IsHomogeneous 0 := by
  have hw : wtZ k m (ofComp ρ')
      (Ebimod k m i ≫ GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ X) := by
    have := (wtZ_inflate (k := k) X).E i
    rwa [← stepRel_iff_ofComp.1 hs] at this
  refine ⟨wtZ.isoInflate hw ≪≫ inflateMapIso (EpieceIso hs _ ≪≫
      GrBimod.tensorIso (Iso.refl _)
        (pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := ρ) X) ≪≫
      GrBimod.tensorShiftLeftIso _ _ _), ?_⟩
  refine GrBimod.Iso.trans_hom_isHomogeneous₀ (wtZ.isoInflate_hom_isHomogeneous hw) ?_
  refine inflateMap_isHomogeneous ?_
  have h1 := EpieceIso_hom_isHomogeneous hs
    (GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ X)
  have h2 := pieceInflateIso_hom_isHomogeneous (A := fun ν : WeakComp n m => Rinv k m (L ν))
    (i := ρ) X
  have h3 := GrBimod.tensorShiftLeftIso_hom_isHomogeneous (Bim k ρ ρ') X ((ρ.1 i.succ : ℤ) - 1)
  have h2' := GrBimod.tensorIso_hom_isHomogeneous
    (e := Iso.refl (GrBimod.shift (Bim k ρ ρ') ((ρ.1 i.succ : ℤ) - 1)))
    (e' := pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := ρ) X)
    (Hom.isHomogeneous_id _) h2
  exact h1.comp₀ (h2'.comp₀ h3)

/-- `F_i` applied to an object concentrated in weight `ρ'`: for a step `(ρ, ρ')` of colour `i`,
`F_i (inflate ρ' X) ≅ inflate ρ ((F_i(ρ') ≫ X){ρ'_i - 1})` (degree `0`). -/
lemma exists_FInflateIso {i : Fin n} {ρ ρ' : WeakComp n m} (hs : StepRel i ρ ρ')
    (X : Rinv k m (L ρ') ⟶ RR k m) :
    ∃ e : Fbimod k m i ≫ GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ' X ≅
      GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ
        ((GrBimod.tensor (Bim k ρ' ρ) X).shift ((ρ'.1 i.castSucc : ℤ) - 1)),
      e.hom.IsHomogeneous 0 := by
  have hw : wtZ k m (ofComp ρ)
      (Fbimod k m i ≫ GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ' X) := by
    have := (wtZ_inflate (k := k) X).F i
    rwa [stepRel_iff_ofComp.1 hs, add_sub_cancel_right] at this
  refine ⟨wtZ.isoInflate hw ≪≫ inflateMapIso (FpieceIso hs _ ≪≫
      GrBimod.tensorIso (Iso.refl _)
        (pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := ρ') X) ≪≫
      GrBimod.tensorShiftLeftIso _ _ _), ?_⟩
  refine GrBimod.Iso.trans_hom_isHomogeneous₀ (wtZ.isoInflate_hom_isHomogeneous hw) ?_
  refine inflateMap_isHomogeneous ?_
  have h1 := FpieceIso_hom_isHomogeneous hs
    (GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ' X)
  have h2 := pieceInflateIso_hom_isHomogeneous (A := fun ν : WeakComp n m => Rinv k m (L ν))
    (i := ρ') X
  have h3 := GrBimod.tensorShiftLeftIso_hom_isHomogeneous (Bim k ρ' ρ) X
    ((ρ'.1 i.castSucc : ℤ) - 1)
  have h2' := GrBimod.tensorIso_hom_isHomogeneous
    (e := Iso.refl (GrBimod.shift (Bim k ρ' ρ) ((ρ'.1 i.castSucc : ℤ) - 1)))
    (e' := pieceInflateIso (A := fun ν : WeakComp n m => Rinv k m (L ν)) (i := ρ') X)
    (Hom.isHomogeneous_id _) h2
  exact h1.comp₀ (h2'.comp₀ h3)

/-- `W(M) = M` for the empty word, up to a shift by `0` (degree `0`). -/
noncomputable def wordObjNilIso (M : AA k n m ⟶ RR k m) :
    wordObj k m [] M ≅ M.shift 0 :=
  GrBimod.leftUnitorIso M ≪≫ (GrBimod.shiftZeroIso M).symm

lemma wordObjNilIso_hom_isHomogeneous (M : AA k n m ⟶ RR k m) :
    (wordObjNilIso M).hom.IsHomogeneous 0 :=
  GrBimod.Iso.trans_hom_isHomogeneous₀ (GrBimod.leftUnitorIso_hom_isHomogeneous _)
    (GrBimod.Iso.symm_hom_isHomogeneous₀ (GrBimod.shiftZeroIso_hom_isHomogeneous _))

/-- `(x :: W)(M) ≅ x(W(M))`, and a shift can be moved out (degree `0`). -/
noncomputable def wordObjConsShiftIso (x : Bool × Fin n) (W : List (Bool × Fin n))
    {M Y : AA k n m ⟶ RR k m} (t : ℤ) (e : wordObj k m W M ≅ Y.shift t) :
    wordObj k m (x :: W) M ≅ (GrBimod.tensor (letterBimod k m x) Y).shift t :=
  GrBimod.associatorIso _ _ M ≪≫ GrBimod.tensorIso (Iso.refl _) e ≪≫
    GrBimod.tensorShiftRightIso _ _ _

lemma wordObjConsShiftIso_hom_isHomogeneous (x : Bool × Fin n) (W : List (Bool × Fin n))
    {M Y : AA k n m ⟶ RR k m} (t : ℤ) (e : wordObj k m W M ≅ Y.shift t)
    (he : e.hom.IsHomogeneous 0) : (wordObjConsShiftIso x W t e).hom.IsHomogeneous 0 :=
  GrBimod.Iso.trans_hom_isHomogeneous₀ (GrBimod.associatorIso_hom_isHomogeneous _ _ _)
    (GrBimod.Iso.trans_hom_isHomogeneous₀
      (GrBimod.tensorIso_hom_isHomogeneous (Hom.isHomogeneous_id _) he)
      (GrBimod.tensorShiftRightIso_hom_isHomogeneous _ _ _))

/-- `(inflate ρ (Z{s})){t} ≅ (inflate ρ Z){t + s}` (degree `0`). -/
noncomputable def inflateShiftShiftIso {ρ : WeakComp n m} (Z : Rinv k m (L ρ) ⟶ RR k m)
    (s t : ℤ) :
    (GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ (Z.shift s)).shift t ≅
      (GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ Z).shift (t + s) :=
  GrBimod.shiftAddIso (GrBimod.inflate (fun ν : WeakComp n m => Rinv k m (L ν)) ρ Z) t s

lemma inflateShiftShiftIso_hom_isHomogeneous {ρ : WeakComp n m} (Z : Rinv k m (L ρ) ⟶ RR k m)
    (s t : ℤ) : (inflateShiftShiftIso Z s t).hom.IsHomogeneous 0 :=
  GrBimod.shiftAddIso_hom_isHomogeneous _ _ _

/-- `E_i^r (inflate ν N) ≅ (inflate ν^{(r)} (Echain ν i N r)){t}` for some `t` (degree `0`). -/
lemma wordObj_E_iso (ν : WeakComp n m) (i : Fin n) (N : Rinv k m (L ν) ⟶ RR k m) {r : ℕ}
    (hr : r ≤ ν.1 i.succ) :
    ∃ (t : ℤ) (e : wordObj k m (List.replicate r (true, i))
        (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) ν N) ≅
      (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) (iterAlpha ν i r)
        (Echain k ν i N r)).shift t), e.hom.IsHomogeneous 0 := by
  induction r with
  | zero => exact ⟨0, wordObjNilIso _, wordObjNilIso_hom_isHomogeneous _⟩
  | succ r ih =>
    obtain ⟨t, e, he⟩ := ih (by omega)
    have hs := stepRel_iterAlpha ν i (r := r) (by omega)
    obtain ⟨f, hf⟩ := exists_EInflateIso (k := k) hs (Echain k ν i N r)
    let e₁ := wordObjConsShiftIso (true, i) _ t e
    let e₂ := GrBimod.shiftIsoMap f t
    let e₃ := inflateShiftShiftIso (Echain k ν i N (r + 1)) ((iterAlpha ν i r).1 i.succ - 1) t
    exact ⟨_, e₁ ≪≫ e₂ ≪≫ e₃, GrBimod.Iso.trans_hom_isHomogeneous₀
      (wordObjConsShiftIso_hom_isHomogeneous _ _ _ e he)
      (GrBimod.Iso.trans_hom_isHomogeneous₀
        (GrBimod.shiftIsoMap_hom_isHomogeneous hf t)
        (inflateShiftShiftIso_hom_isHomogeneous _ _ _))⟩

/-- `F_i^s (inflate μ N') ≅ (inflate μ^{[s]} (Fchain μ i N' s)){t}` for some `t` (degree `0`). -/
lemma wordObj_F_iso (μ : WeakComp n m) (i : Fin n) (N' : Rinv k m (L μ) ⟶ RR k m) {s : ℕ}
    (hs : s ≤ μ.1 i.castSucc) :
    ∃ (t : ℤ) (e : wordObj k m (List.replicate s (false, i))
        (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ N') ≅
      (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) (iterSub μ i s)
        (Fchain k μ i N' s)).shift t), e.hom.IsHomogeneous 0 := by
  induction s with
  | zero => exact ⟨0, wordObjNilIso _, wordObjNilIso_hom_isHomogeneous _⟩
  | succ s ih =>
    obtain ⟨t, e, he⟩ := ih (by omega)
    have hst := stepRel_iterSub μ i (s := s) (by omega)
    obtain ⟨f, hf⟩ := exists_FInflateIso (k := k) hst (Fchain k μ i N' s)
    let e₁ := wordObjConsShiftIso (false, i) _ t e
    let e₂ := GrBimod.shiftIsoMap f t
    let e₃ := inflateShiftShiftIso (Fchain k μ i N' (s + 1)) ((iterSub μ i s).1 i.castSucc - 1) t
    exact ⟨_, e₁ ≪≫ e₂ ≪≫ e₃, GrBimod.Iso.trans_hom_isHomogeneous₀
      (wordObjConsShiftIso_hom_isHomogeneous _ _ _ e he)
      (GrBimod.Iso.trans_hom_isHomogeneous₀
        (GrBimod.shiftIsoMap_hom_isHomogeneous hf t)
        (inflateShiftShiftIso_hom_isHomogeneous _ _ _))⟩

variable [IsDomain k]

/-- **Lemma 6.7, global form (merge).**  Let `b = ν_{i+1}` and `μ = ν + b α_i`.  For every
`N : R^{L(ν)} ⟶ R`, a grading shift of `inflate μ (stepBimod (L μ) (L ν) ≫ N)` is a graded direct
summand of `E_i^b (inflate ν N)`. -/
theorem isGradedSummand_E_pow (ν : WeakComp n m) (i : Fin n) (N : Rinv k m (L ν) ⟶ RR k m) :
    ∃ t : ℤ, IsGradedSummand
      ((GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) (iterAlpha ν i (ν.1 i.succ))
        (stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) (L ν) ≫ N)).shift t)
      (wordObj k m (List.replicate (ν.1 i.succ) (true, i))
        (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) ν N)) := by
  obtain ⟨t, e, he⟩ := wordObj_E_iso (k := k) ν i N (le_refl _)
  exact ⟨t, ((isGradedSummand_Echain_top ν i N).restrict _ _ |>.shift t).iso_right e.symm
    (GrBimod.Iso.symm_hom_isHomogeneous₀ he)⟩

/-- **Lemma 6.7, global form (split).**  Let `μ_{i+1} = 0`, `b ≤ μ_i` and `ν = μ - b α_i`.  For
every `N' : R^{L(μ)} ⟶ R`, a grading shift of `inflate ν (stepBimod (L ν) (L μ) ≫ N')` is a graded
direct summand of `F_i^b (inflate μ N')`. -/
theorem isGradedSummand_F_pow (μ : WeakComp n m) (i : Fin n) (hμ : μ.1 i.succ = 0) (b : ℕ)
    (hb : b ≤ μ.1 i.castSucc) (N' : Rinv k m (L μ) ⟶ RR k m) :
    ∃ t : ℤ, IsGradedSummand
      ((GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) (iterSub μ i b)
        (stepBimod k m (L (iterSub μ i b)) (L μ) ≫ N')).shift t)
      (wordObj k m (List.replicate b (false, i))
        (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ N')) := by
  obtain ⟨t, e, he⟩ := wordObj_F_iso (k := k) μ i N' hb
  exact ⟨t, ((isGradedSummand_Fchain_top μ i hμ N' hb).restrict _ _ |>.shift t).iso_right e.symm
    (GrBimod.Iso.symm_hom_isHomogeneous₀ he)⟩

omit [IsDomain k] in
/-- A graded summand of a shift is a retract in the category with morphisms of all degrees. -/
lemma exists_retract_of_isGradedSummand_shift {A B : GrAlg k} {X Y : GrBimod A B} {t : ℤ}
    (h : IsGradedSummand (X.shift t) Y) : ∃ (inc : X ⟶ Y) (pr : Y ⟶ X), inc ≫ pr = 𝟙 X := by
  obtain ⟨i, p, -, -, hip⟩ := h
  refine ⟨(X.shiftIso t).inv ≫ i, p ≫ (X.shiftIso t).hom, ?_⟩
  simp [reassoc_of% hip]

/-- **Lemma 6.7, global form (merge), all degrees.** `inflate μ (stepBimod (L μ) (L ν) ≫ N)` is a
retract of `E_i^b (inflate ν N)` (`b = ν_{i+1}`, `μ = ν + b α_i`). -/
theorem retract_E_pow (ν : WeakComp n m) (i : Fin n) (N : Rinv k m (L ν) ⟶ RR k m) :
    ∃ (inc : GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) (iterAlpha ν i (ν.1 i.succ))
        (stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) (L ν) ≫ N) ⟶
        wordObj k m (List.replicate (ν.1 i.succ) (true, i))
          (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) ν N))
      (pr : wordObj k m (List.replicate (ν.1 i.succ) (true, i))
          (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) ν N) ⟶
        GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) (iterAlpha ν i (ν.1 i.succ))
          (stepBimod k m (L (iterAlpha ν i (ν.1 i.succ))) (L ν) ≫ N)), inc ≫ pr = 𝟙 _ := by
  obtain ⟨t, h⟩ := isGradedSummand_E_pow (k := k) ν i N
  exact exists_retract_of_isGradedSummand_shift h

/-- **Lemma 6.7, global form (split), all degrees.** `inflate ν (stepBimod (L ν) (L μ) ≫ N')` is
a retract of `F_i^b (inflate μ N')` (`μ_{i+1} = 0`, `b ≤ μ_i`, `ν = μ - b α_i`). -/
theorem retract_F_pow (μ : WeakComp n m) (i : Fin n) (hμ : μ.1 i.succ = 0) (b : ℕ)
    (hb : b ≤ μ.1 i.castSucc) (N' : Rinv k m (L μ) ⟶ RR k m) :
    ∃ (inc : GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) (iterSub μ i b)
        (stepBimod k m (L (iterSub μ i b)) (L μ) ≫ N') ⟶
        wordObj k m (List.replicate b (false, i))
          (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ N'))
      (pr : wordObj k m (List.replicate b (false, i))
          (GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) μ N') ⟶
        GrBimod.inflate (fun ρ : WeakComp n m => Rinv k m (L ρ)) (iterSub μ i b)
          (stepBimod k m (L (iterSub μ i b)) (L μ) ≫ N')), inc ≫ pr = 𝟙 _ := by
  obtain ⟨t, h⟩ := isGradedSummand_F_pow (k := k) μ i hμ b hb N'
  exact exists_retract_of_isGradedSummand_shift h

end Global

end Vmn

end CatSW

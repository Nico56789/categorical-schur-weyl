/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.KLLocal

/-!
# The local crossings of the Khovanov–Lauda 2-representation (paper, §5.2): tools

Colours `i j : Fin n`, weak compositions `μ`, `μj = μ + α_j`, `μi = μ + α_i`,
`μij = μ + α_i + α_j`, with steps
`s1 : StepRel j μ μj`, `s2 : StepRel i μj μij`, `s3 : StepRel i μ μi`, `s4 : StepRel j μi μij`.
The crossing `𝕍(τ_ij 1_μ)` is a 2-morphism from
`S = Bim k μj μij ≫ Bim k μ μj` (paper: `E_i(μ+α_j) ⊗ E_j(μ)`) to
`T = Bim k μi μij ≫ Bim k μ μi` (paper: `E_j(μ+α_i) ⊗ E_i(μ)`).

This file contains the tools common to the four cases:

* `CatSW.KLCross.multHom` : the multiplication map `R^{K₁} ⊗_{R^J} R^{K₂} → R^C`
  (`x ⊗ y ↦ x y`), a degree-`0` bimodule map, with criteria for injectivity
  (`multHom_injective`) and surjectivity (`multHom_surjective`);
* `CatSW.KLCross.factor` : given bimodule maps `f : S → C`, `g : T → C` and `θ : T → T` with
  `f(S) ⊆ g(T)` and `θ (ker g) = 0`, the bimodule map `Ψ : S → T`, `Ψ s = θ t` for any `t` with
  `g t = f s`;
* `CatSW.KLCross.hom_ext_basis` : a 2-morphism out of `S` is determined by its values on the
  right `R^{L(μ)}`-basis `ξ_i^a ⊗ ξ_j^b` (`a < (μ+α_j)_{i+1}`, `b < μ_{j+1}`);
* the combinatorics of the four weights (`StepRel.psum`, `L_subset`, `Cset`, …) and the
  multiplication maps `multS`, `multT` into the common ring `R^C`,
  `C = (L μij ∩ L μi) ∩ (L μi ∩ L μ)`;
* the case `|i - j| > 1` and `j = i + 1` (`crossFar`, `crossUp`).

The cases `i = j` and `j = i - 1` are in `KLCrossingDiag.lean` and `KLCrossingDown.lean`.
-/

@[expose] public section

open MvPolynomial CategoryTheory Bicategory

namespace CatSW

universe u

open WeakComp

/-! ### Singling out and intersections -/

section SinglesOutInter

variable {m : ℕ}

/-- Singling out commutes with intersecting both sides with a further set `K`. -/
lemma SinglesOut.inter_right {J J₁ : Set (Fin (m - 1))} {q : Fin m} (h : SinglesOut J J₁ q)
    (K : Set (Fin (m - 1))) : SinglesOut (J ∩ K) (J₁ ∩ K) q := by
  intro a c
  rw [SameBlock.inter_iff, SameBlock.inter_iff, h a c]
  tauto

/-- If the `J`-block of `q` is not cut by `K`, then it is also the `J ∩ K`-block of `q`. -/
lemma blockOf_inter_of_imp {J K : Set (Fin (m - 1))} {q : Fin m}
    (h : ∀ c, SameBlock J q c → SameBlock K q c) : blockOf (J ∩ K) q = blockOf J q := by
  ext c
  simp only [mem_blockOf, SameBlock.inter_iff]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h c h'⟩⟩

end SinglesOutInter

/-! ### Vieta's formula, reflected -/

section VietaRev

variable {k : Type u} [CommRing k] {m : ℕ}

/-- `∏_{y ∈ T} (t - X y) = ∑_{r ≤ |T|} (-1)^{|T| - r} e_{|T|-r}(T) t^r`. -/
lemma prod_sub_X_eq_sum_rev (T : Finset (Fin m)) (t : MvPolynomial (Fin m) k) :
    ∏ y ∈ T, (t - X y) =
      ∑ r ∈ Finset.range (T.card + 1), (-1) ^ (T.card - r) * esymmOn T (T.card - r) * t ^ r := by
  rw [prod_sub_X_eq_sum_esymmOn, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [show T.card + 1 - 1 - r = T.card - r by omega, show T.card - (T.card - r) = r by omega]

end VietaRev

namespace KLCross

/-! ### Multiplication maps -/

section Mult

variable {k : Type u} [CommRing k] {m : ℕ}
  {JA JB JC K₁ K₂ C : Set (Fin (m - 1))}
  {h₁ : K₁ ⊆ JA} {h₂ : K₁ ⊆ JB} {h₃ : K₂ ⊆ JB} {h₄ : K₂ ⊆ JC}

open ringBimod GrBimod

variable (h₁ h₂ h₃ h₄)
variable (hA : C ⊆ JA) (hC : C ⊆ JC) (hC₁ : C ⊆ K₁) (hC₂ : C ⊆ K₂)

/-- The bilinear map `(x, y) ↦ x y`. -/
noncomputable def multBilin :
    ringBimod k h₁ h₂ →ₗ[k] ringBimod k h₃ h₄ →ₗ[k] ringBimod k hA hC :=
  LinearMap.mk₂ k
    (fun x y => mk hA hC (val x * val y)
      (mul_mem (invariants_antitone hC₁ (val_mem x)) (invariants_antitone hC₂ (val_mem y))))
    (fun x x' y => ext (by simp [add_mul]))
    (fun c x y => ext (by simp))
    (fun x y y' => ext (by simp [mul_add]))
    (fun c x y => ext (by simp))

/-- The multiplication `R^{K₁} ⊗_{R^{JB}} R^{K₂} → R^C`, as a `k`-linear map. -/
noncomputable def multLin :
    tensor (ringBimod k h₁ h₂) (ringBimod k h₃ h₄) →ₗ[k] ringBimod k hA hC :=
  lift (multBilin h₁ h₂ h₃ h₄ hA hC hC₁ hC₂) fun b x y => ext (by
    simp only [multBilin, LinearMap.mk₂_apply, val_mk, val_ract, val_lact, mul_assoc])

@[simp] lemma val_multLin_tmul (x : ringBimod k h₁ h₂) (y : ringBimod k h₃ h₄) :
    val (multLin h₁ h₂ h₃ h₄ hA hC hC₁ hC₂ (tmul x y)) = val x * val y := rfl

lemma multLin_isBimodMap :
    IsBimodMap (tensor (ringBimod k h₁ h₂) (ringBimod k h₃ h₄)) (ringBimod k hA hC)
      (multLin h₁ h₂ h₃ h₄ hA hC hC₁ hC₂) := by
  constructor
  · intro a t
    induction t using tensor_induction with
    | tmul x y => exact ext (by simp [mul_assoc])
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', ← map_add, ← map_add]
    | zero => rw [map_zero, map_zero, map_zero]
  · intro b t
    induction t using tensor_induction with
    | tmul x y => exact ext (by simp [mul_assoc])
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', ← map_add, ← map_add]
    | zero => rw [map_zero, map_zero, map_zero]

lemma multLin_isHomogeneous :
    IsHomogeneousOfDegree (tensor (ringBimod k h₁ h₂) (ringBimod k h₃ h₄)) (ringBimod k hA hC)
      (multLin h₁ h₂ h₃ h₄ hA hC hC₁ hC₂) 0 := by
  refine isHomogeneousOfDegree_of_tmul _ _ fun d e x y hx hy => ?_
  rw [add_zero, ringBimod.mem_deg, val_multLin_tmul]
  exact IsWeightedHomogeneous.mul (ringBimod.mem_deg.1 hx) (ringBimod.mem_deg.1 hy)

include hC₁ hC₂ in
/-- **The multiplication map** `R^{K₁} ⊗_{R^{JB}} R^{K₂} → R^C`, `x ⊗ y ↦ x y`, a bimodule map of
degree `0`. -/
noncomputable def multHom :
    ringBimod k h₁ h₂ ≫ ringBimod k h₃ h₄ ⟶ ringBimod k hA hC :=
  Hom.ofHomogeneous (multLin h₁ h₂ h₃ h₄ hA hC hC₁ hC₂) 0
    (multLin_isBimodMap h₁ h₂ h₃ h₄ hA hC hC₁ hC₂)
    (multLin_isHomogeneous h₁ h₂ h₃ h₄ hA hC hC₁ hC₂)

lemma multHom_isHomogeneous : (multHom h₁ h₂ h₃ h₄ hA hC hC₁ hC₂ (k := k)).IsHomogeneous 0 :=
  multLin_isHomogeneous h₁ h₂ h₃ h₄ hA hC hC₁ hC₂

@[simp] lemma val_multHom_tmul (x : ringBimod k h₁ h₂) (y : ringBimod k h₃ h₄) :
    val ((multHom h₁ h₂ h₃ h₄ hA hC hC₁ hC₂).toLin (tmul x y)) = val x * val y := rfl

variable [IsDomain k]

/-- **Injectivity of the multiplication map**: if the right basis `1, ξ, …, ξ^{b-1}` of `R^{K₁}`
over `R^{JB}` stays independent over `R^{K₂}` (the `K₂`-block of `ξ` has `b` elements too). -/
theorem multHom_injective {q : Fin m} {b : ℕ} (hq : SinglesOut JB K₁ q)
    (hb : (blockOf JB q).card = b) (hb' : (blockOf K₂ q).card = b) :
    Function.Injective (multHom h₁ h₂ h₃ h₄ hA hC hC₁ hC₂ (k := k)).toLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  rw [tensor_eq_sum hq hb (ringBimod k h₃ h₄) t] at ht ⊢
  have h0 := congrArg val ht
  simp only [map_sum, val_sum, val_multHom_tmul, val_zpow, val_zero] at h0
  have hz := sum_eq_zero_of_mem_invariants hb'
    (fun r => val (coeffLin hq hb (ringBimod k h₃ h₄) r t)) (fun r => val_mem _)
    (by rw [← h0]; exact Finset.sum_congr rfl fun r _ => mul_comm _ _)
  refine Finset.sum_eq_zero fun r _ => ?_
  have : coeffLin hq hb (ringBimod k h₃ h₄) r t = 0 := ext (by rw [hz r, val_zero])
  rw [this, tmul_zero_right]

/-- **Surjectivity of the multiplication map**: if `C` singles out `q` from `K₂` and `ξ = X q`
lies in `R^{K₁}`. -/
theorem multHom_surjective {q : Fin m} (hq : SinglesOut K₂ C q)
    (hX : (X q : MvPolynomial (Fin m) k) ∈ invariants k m K₁) :
    Function.Surjective (multHom h₁ h₂ h₃ h₄ hA hC hC₁ hC₂ (k := k)).toLin := by
  intro c
  obtain ⟨a, ha, hc⟩ := hq.exists_sum (k := k) rfl (val c) (val_mem c)
  refine ⟨∑ r : Fin (blockOf K₂ q).card, tmul (ringBimod.mk h₁ h₂ (X q ^ (r : ℕ)) (pow_mem hX _))
    (ringBimod.mk h₃ h₄ (a r) (ha r)), ?_⟩
  apply ringBimod.ext
  simp only [map_sum, val_sum, val_multHom_tmul, val_mk]
  rw [hc]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

end Mult

/-! ### Factoring through a multiplication map -/

section Factor

variable {k : Type u} [CommRing k] {A B : GrAlg k} {S T Cm : GrBimod A B}
  (f : S ⟶ Cm) (g : T ⟶ Cm) (θ : T ⟶ T)
  (hsurj : ∀ s, ∃ t, g.toLin t = f.toLin s) (hker : ∀ t, g.toLin t = 0 → θ.toLin t = 0)

/-- The underlying function of `factor`: `s ↦ θ t` for a chosen `t` with `g t = f s`. -/
noncomputable def factorFun (s : S) : T := θ.toLin (Classical.choose (hsurj s))

include hker in
lemma factorFun_eq {s : S} {t : T} (h : g.toLin t = f.toLin s) :
    factorFun f g θ hsurj s = θ.toLin t := by
  unfold factorFun
  have := hker (Classical.choose (hsurj s) - t)
    (by rw [map_sub, Classical.choose_spec (hsurj s), h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

/-- `factorFun` as a `k`-linear map. -/
noncomputable def factorLin : S →ₗ[k] T where
  toFun := factorFun f g θ hsurj
  map_add' s s' := by
    rw [factorFun_eq f g θ hsurj hker (t := Classical.choose (hsurj s) +
      Classical.choose (hsurj s')) (by rw [map_add, Classical.choose_spec (hsurj s),
        Classical.choose_spec (hsurj s'), map_add]), map_add]
    rfl
  map_smul' c s := by
    rw [factorFun_eq f g θ hsurj hker (t := c • Classical.choose (hsurj s))
      (by rw [map_smul, Classical.choose_spec (hsurj s), map_smul]), map_smul]
    rfl

lemma factorLin_eq {s : S} {t : T} (h : g.toLin t = f.toLin s) :
    factorLin f g θ hsurj hker s = θ.toLin t :=
  factorFun_eq f g θ hsurj hker h

lemma factorLin_isBimodMap : GrBimod.IsBimodMap S T (factorLin f g θ hsurj hker) := by
  constructor
  · intro a s
    obtain ⟨t, ht⟩ := hsurj s
    rw [factorLin_eq f g θ hsurj hker (t := T.lact a t)
      (by rw [GrBimod.Hom.map_lact g, ht, ← GrBimod.Hom.map_lact f]),
      factorLin_eq f g θ hsurj hker ht, GrBimod.Hom.map_lact θ]
  · intro b s
    obtain ⟨t, ht⟩ := hsurj s
    rw [factorLin_eq f g θ hsurj hker (t := T.ract b t)
      (by rw [GrBimod.Hom.map_ract g, ht, ← GrBimod.Hom.map_ract f]),
      factorLin_eq f g θ hsurj hker ht, GrBimod.Hom.map_ract θ]

variable {d e : ℤ} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous 0) (hθ : θ.IsHomogeneous e)

include hf hg hθ in
lemma factorLin_isHomogeneous :
    GrBimod.IsHomogeneousOfDegree S T (factorLin f g θ hsurj hker) (d + e) := by
  intro i s hs
  obtain ⟨t, ht⟩ := hsurj s
  have h1 : g.toLin (T.proj (i + d) t) = f.toLin s := by
    rw [← hg.proj_map (i + d) t, add_zero, ht]
    exact GrBimod.proj_of_mem_same (hf i s hs)
  rw [factorLin_eq f g θ hsurj hker h1, ← add_assoc]
  exact hθ _ _ (GrBimod.proj_mem _ _ _)

/-- **Factorization**: the bimodule map `Ψ : S → T` with `Ψ s = θ t` whenever `g t = f s`,
homogeneous of degree `d + e`. -/
noncomputable def factor : S ⟶ T :=
  GrBimod.Hom.ofHomogeneous (factorLin f g θ hsurj hker) (d + e) (factorLin_isBimodMap ..)
    (factorLin_isHomogeneous f g θ hsurj hker hf hg hθ)

lemma factor_isHomogeneous : (factor f g θ hsurj hker hf hg hθ).IsHomogeneous (d + e) :=
  factorLin_isHomogeneous f g θ hsurj hker hf hg hθ

lemma factor_apply {s : S} {t : T} (h : g.toLin t = f.toLin s) :
    (factor f g θ hsurj hker hf hg hθ).toLin s = θ.toLin t :=
  factorLin_eq f g θ hsurj hker h

end Factor

end KLCross

/-! ### The four weights -/

section Weights

variable {n m : ℕ}

namespace StepRel

variable {i : Fin n} {μ ν : WeakComp n m}

/-- `k_l(μ + α_i) = k_l(μ) + [l = i + 1]`. -/
lemma psum (hs : StepRel i μ ν) (l : ℕ) :
    partialSumNat ν l = partialSumNat μ l + if l = (i : ℕ) + 1 then 1 else 0 := by
  rw [hs.eq_addAlpha]; exact partialSumNat_addAlpha μ i hs.pos l

lemma q_val (hs : StepRel i μ ν) : (hs.q : ℕ) = partialSumNat μ ((i : ℕ) + 1) := rfl

lemma part_eq (hs : StepRel i μ ν) (l : Fin (n + 1)) (h1 : (l : ℕ) ≠ i) (h2 : (l : ℕ) ≠ i + 1) :
    ν.1 l = μ.1 l :=
  hs.2.2 l (fun h => h1 (by rw [h]; simp)) (fun h => h2 (by rw [h]; simp))

end StepRel

/-- The `(i+1)`-st block of `μ` is the interval `[k_i, k_i + μ_{i+1})`. -/
lemma sameBlock_succ_iff (μ : WeakComp n m) (i : Fin n) (h : 0 < μ.1 i.succ) {a c : Fin m}
    (ha : partialSumNat μ ((i : ℕ) + 1) ≤ a) (ha' : (a : ℕ) < partialSumNat μ ((i : ℕ) + 1) + μ.1 i.succ) :
    SameBlock (L μ) a c ↔
      partialSumNat μ ((i : ℕ) + 1) ≤ c ∧ (c : ℕ) < partialSumNat μ ((i : ℕ) + 1) + μ.1 i.succ := by
  rw [(isBlock_succ μ i h).sameBlock_iff (by rw [Fin.le_iff_val_le_val]; exact ha)
    (by rw [Fin.le_iff_val_le_val]; simp only [blockEnd, cut]; omega)]
  simp only [Fin.le_iff_val_le_val, xi, blockEnd, cut]
  omega

/-- The `i`-th block of `ν = μ + α_i` is the interval `[k_{i-1}(μ), k_i(μ)]`. -/
lemma StepRel.sameBlock_nu_iff {i : Fin n} {μ ν : WeakComp n m} (hs : StepRel i μ ν) {a c : Fin m}
    (ha : partialSumNat μ i ≤ a) (ha' : (a : ℕ) ≤ partialSumNat μ ((i : ℕ) + 1)) :
    SameBlock (L ν) a c ↔ partialSumNat μ i ≤ c ∧ (c : ℕ) ≤ partialSumNat μ ((i : ℕ) + 1) := by
  rw [hs.eq_addAlpha]
  rw [(isBlock_addAlpha μ i hs.pos).sameBlock_iff (by rw [Fin.le_iff_val_le_val]; exact ha)
    (by rw [Fin.le_iff_val_le_val]; exact ha')]
  simp only [Fin.le_iff_val_le_val, xi, blockStart, cut]

variable {i j : Fin n} {μ μi μj μij : WeakComp n m}

/-- For `i ≠ j`: `L(μ+α_i+α_j) ∩ L(μ) ⊆ L(μ+α_j)`. -/
lemma L_subset (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (hij : i ≠ j) :
    L μij ∩ L μ ⊆ L μj := by
  rintro s ⟨h1, h2⟩
  rw [mem_L_iff_nat] at h1 h2 ⊢
  intro l hl heq
  have e1 := h1 l hl
  have e2 := h2 l hl
  rw [s1.psum] at heq
  rw [s2.psum, s1.psum] at e1
  have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  split_ifs at heq e1 <;> omega

/-- For `i ≠ j`, the distinguished variable of `E_i(μ + α_j)` is that of `E_i(μ)`. -/
lemma q_eq_of_ne (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (s3 : StepRel i μ μi)
    (hij : i ≠ j) : s2.q = s3.q := by
  apply Fin.ext
  rw [s2.q_val, s3.q_val, s1.psum]
  have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  split_ifs <;> omega

/-- The common ring `C = L(μij) ∩ L(μi) ∩ L(μ)` (in which both distinguished variables are
singled out). -/
def Cset (μ μi μij : WeakComp n m) : Set (Fin (m - 1)) := (L μij ∩ L μi) ∩ (L μi ∩ L μ)

lemma Cset_subset_left : Cset μ μi μij ⊆ L μij := fun _ h => h.1.1

lemma Cset_subset_right : Cset μ μi μij ⊆ L μ := fun _ h => h.2.2

lemma Cset_eq : (L μij ∩ L μi) ∩ L μ = Cset μ μi μij := by
  ext x; simp only [Cset, Set.mem_inter_iff]; tauto

end Weights

namespace KLCross

open ringBimod GrBimod KLLocal

variable (k : Type u) [CommRing k] {n m : ℕ} {i j : Fin n} {μ μi μj μij : WeakComp n m}

/-- The ring `R^C`, `C = L(μij) ∩ L(μi) ∩ L(μ)`, as an `(R^{L(μij)}, R^{L(μ)})`-bimodule. -/
noncomputable abbrev CBim (μ μi μij : WeakComp n m) : Rinv k m (L μij) ⟶ Rinv k m (L μ) :=
  ringBimod k (Cset_subset_left : Cset μ μi μij ⊆ L μij) Cset_subset_right

variable {k}

/-- The multiplication `T = E_j(μ+α_i) ⊗ E_i(μ) → R^C`, `x ⊗ y ↦ x y`. -/
noncomputable def multT (μ μi μij : WeakComp n m) :
    Bim k μi μij ≫ Bim k μ μi ⟶ CBim k μ μi μij :=
  multHom _ _ _ _ _ _ (Set.inter_subset_left : Cset μ μi μij ⊆ L μij ∩ L μi) Set.inter_subset_right

lemma multT_isHomogeneous : (multT (k := k) μ μi μij).IsHomogeneous 0 :=
  multHom_isHomogeneous _ _ _ _ _ _ _ _

@[simp] lemma val_multT_tmul (x : Bim k μi μij) (y : Bim k μ μi) :
    val ((multT μ μi μij).toLin (tmul x y)) = val x * val y := rfl

/-- The multiplication `S = E_i(μ+α_j) ⊗ E_j(μ) → R^C`, `x ⊗ y ↦ x y` (for `i ≠ j`). -/
noncomputable def multS (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (hij : i ≠ j) (μi) :
    Bim k μj μij ≫ Bim k μ μj ⟶ CBim k μ μi μij :=
  multHom _ _ _ _ _ _
    (fun _ hx => ⟨hx.1.1, L_subset s1 s2 hij ⟨hx.1.1, hx.2.2⟩⟩ : Cset μ μi μij ⊆ L μij ∩ L μj)
    (fun _ hx => ⟨L_subset s1 s2 hij ⟨hx.1.1, hx.2.2⟩, hx.2.2⟩)

lemma multS_isHomogeneous (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (hij : i ≠ j) :
    (multS (k := k) s1 s2 hij μi).IsHomogeneous 0 :=
  multHom_isHomogeneous _ _ _ _ _ _ _ _

@[simp] lemma val_multS_tmul (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (hij : i ≠ j)
    (x : Bim k μj μij) (y : Bim k μ μj) :
    val ((multS s1 s2 hij μi).toLin (tmul x y)) = val x * val y := rfl

variable [IsDomain k]

/-- `multT` is surjective. -/
theorem multT_surjective (s4 : StepRel j μi μij) :
    Function.Surjective (multT (k := k) μ μi μij).toLin := by
  have hq := s4.singlesOut_mu.inter_right (L μ)
  rw [Cset_eq] at hq
  exact multHom_surjective _ _ _ _ _ _ _ _ hq s4.X_mem_E

/-- `multT` is injective when the `L(μ+α_i)`-block of the distinguished variable of
`E_j(μ+α_i)` is not cut by `L(μ)`. -/
theorem multT_injective (s4 : StepRel j μi μij)
    (h : ∀ c, SameBlock (L μi) s4.q c → SameBlock (L μ) s4.q c) :
    Function.Injective (multT (k := k) μ μi μij).toLin :=
  multHom_injective _ _ _ _ _ _ _ _ s4.singlesOut_mu s4.card_Yb
    (by rw [blockOf_inter_of_imp h]; exact s4.card_Yb)

omit [IsDomain k] in
lemma zE_eq_zpow {i : Fin n} {μ ν : WeakComp n m} (hs : StepRel i μ ν) (r : ℕ) :
    zE (k := k) hs r = zpow _ _ hs.singlesOut_mu r := rfl

/-- **Uniqueness**: a 2-morphism out of `S = E_i(μ+α_j) ⊗ E_j(μ)` is determined by its values on
the right `R^{L(μ)}`-basis `ξ_i^a ⊗ ξ_j^b`, `a < (μ+α_j)_{i+1}`, `b < μ_{j+1}`. -/
theorem hom_ext_basis (s1 : StepRel j μ μj) (s2 : StepRel i μj μij)
    {Y : Rinv k m (L μij) ⟶ Rinv k m (L μ)} (φ ψ : Bim k μj μij ≫ Bim k μ μj ⟶ Y)
    (h : ∀ (a : Fin (μj.1 i.succ)) (b : Fin (μ.1 j.succ)),
      φ.toLin (tmul (zE s2 a) (zE s1 b)) = ψ.toLin (tmul (zE s2 a) (zE s1 b))) : φ = ψ := by
  apply GrAlg.hom₂_ext_comp
  intro x y
  obtain ⟨y', hy'⟩ := E_tensor_exists s2 (Bim k μ μj) (tmul x y)
  have hy : tmul x y = ∑ a : Fin (μj.1 i.succ), ∑ b : Fin (μ.1 j.succ),
      (Bim k μj μij ≫ Bim k μ μj).ract (coeffR (μ.1 j.succ) s1.q (y' a) b)
        (tmul (zE s2 a) (zE s1 b)) := by
    rw [hy']
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [eq_sum_coeffR s1.singlesOut_mu s1.card_Yb (y' a)]
    rw [tmul_sum_right]
    rfl
  rw [hy]
  simp only [map_sum, GrBimod.Hom.map_ract, h]

/-! ### The commuting cases `|i - j| > 1` and `j = i + 1` -/

section Comm

variable (s1 : StepRel j μ μj) (s2 : StepRel i μj μij) (s3 : StepRel i μ μi)
  (s4 : StepRel j μi μij)

omit [IsDomain k] in
include s1 s3 in
/-- For `i ≠ j`, `j + 1 ≠ i`: the block of `ξ_j` in `L(μ+α_i)` is not cut by `L(μ)`. -/
lemma sameBlock_comm (hij : i ≠ j) (hji : (j : ℕ) + 1 ≠ i) (c : Fin m) :
    SameBlock (L μi) s4.q c → SameBlock (L μ) s4.q c := by
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have e1 : partialSumNat μi ((j : ℕ) + 1) = partialSumNat μ ((j : ℕ) + 1) := by
    rw [s3.psum]; split_ifs <;> omega
  have e2 : μi.1 j.succ = μ.1 j.succ := s3.part_eq _ (by simp; omega) (by simp; omega)
  have hq : (s4.q : ℕ) = partialSumNat μ ((j : ℕ) + 1) := by rw [s4.q_val, e1]
  have hp := s4.pos
  rw [sameBlock_succ_iff μi j s4.pos (by rw [s4.q_val]) (by rw [s4.q_val]; omega),
    sameBlock_succ_iff μ j s1.pos (by omega) (by omega), e1, e2]
  exact id

omit [IsDomain k] in
include s3 in
lemma q4_eq_q1 (hij : i ≠ j) : s4.q = s1.q := by
  apply Fin.ext
  rw [s4.q_val, s1.q_val, s3.psum]
  have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  split_ifs <;> omega

/-- The crossing `c · (mult_T)⁻¹ ∘ mult_S : S → T` for `i ≠ j`, `j ≠ i - 1` (`c : k`). -/
noncomputable def crossComm (hij : i ≠ j) (hji : (j : ℕ) + 1 ≠ i) (c : k) :
    Bim k μj μij ≫ Bim k μ μj ⟶ Bim k μi μij ≫ Bim k μ μi :=
  factor (multS s1 s2 hij μi) (multT μ μi μij) (c • 𝟙 _)
    (fun _ => multT_surjective s4 _)
    (fun t ht => by
      rw [(multT_injective s4 (sameBlock_comm s1 s3 s4 hij hji)) (ht.trans (map_zero _).symm)]
      exact map_zero _)
    (multS_isHomogeneous s1 s2 hij) multT_isHomogeneous
    ((GrBimod.Hom.isHomogeneous_id _).smul c)

lemma crossComm_isHomogeneous (hij : i ≠ j) (hji : (j : ℕ) + 1 ≠ i) (c : k) :
    (crossComm s1 s2 s3 s4 hij hji c).IsHomogeneous 0 := by
  rw [show (0 : ℤ) = 0 + 0 from rfl]
  exact factor_isHomogeneous _ _ _ _ _ _ _ _

theorem crossComm_tmul (hij : i ≠ j) (hji : (j : ℕ) + 1 ≠ i) (c : k) (a b : ℕ) :
    (crossComm s1 s2 s3 s4 hij hji c).toLin (tmul (zE s2 a) (zE s1 b)) =
      c • tmul (zE s4 b) (zE s3 a) := by
  rw [crossComm, factor_apply (t := tmul (zE s4 b) (zE s3 a))]
  · rfl
  · apply ringBimod.ext
    rw [val_multT_tmul, val_multS_tmul]
    simp only [zE, val_mk, q4_eq_q1 s1 s3 s4 hij, q_eq_of_ne s1 s2 s3 hij]
    rw [mul_comm]

/-- **The crossing for `|i - j| > 1`**: `𝕍(τ_ij 1_μ) : E_i(μ+α_j) ⊗ E_j(μ) → E_j(μ+α_i) ⊗ E_i(μ)`,
`(mult_T)⁻¹ ∘ mult_S`, homogeneous of degree `0` (unshifted bimodules; the paper's grading shifts
also give degree `0 = -a_ij`). -/
noncomputable def crossFar (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    Bim k μj μij ≫ Bim k μ μj ⟶ Bim k μi μij ≫ Bim k μ μi :=
  crossComm s1 s2 s3 s4 (fun h => by subst h; omega) (by omega) 1

lemma crossFar_isHomogeneous (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    (crossFar (k := k) s1 s2 s3 s4 hfar).IsHomogeneous 0 :=
  crossComm_isHomogeneous _ _ _ _ _ _ _

/-- **The paper's formula for `|i - j| > 1`**: `ξ_i^a ⊗ ξ_j^b ↦ ξ_j^b ⊗ ξ_i^a` (all `a, b`). -/
theorem crossFar_tmul (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (a b : ℕ) :
    (crossFar (k := k) s1 s2 s3 s4 hfar).toLin (tmul (zE s2 a) (zE s1 b)) = tmul (zE s4 b) (zE s3 a) := by
  rw [crossFar, crossComm_tmul, one_smul]

/-- `crossFar` is the unique 2-morphism with the paper's values on the basis. -/
theorem crossFar_unique (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)
    (φ : Bim k μj μij ≫ Bim k μ μj ⟶ Bim k μi μij ≫ Bim k μ μi)
    (h : ∀ (a : Fin (μj.1 i.succ)) (b : Fin (μ.1 j.succ)),
      φ.toLin (tmul (zE s2 a) (zE s1 b)) = tmul (zE s4 b) (zE s3 a)) :
    φ = crossFar s1 s2 s3 s4 hfar :=
  hom_ext_basis s1 s2 _ _ fun a b => by rw [h, crossFar_tmul]

/-- **The crossing for `j = i + 1`**: `𝕍(τ_{i,i+1} 1_μ) = -(mult_T)⁻¹ ∘ mult_S`, homogeneous of
degree `0` for the unshifted bimodules (degree `1 = -a_{i,i+1}` with the paper's shifts
`{μ_{i+1}-1}`, since the shift of the source exceeds that of the target by `1`). -/
noncomputable def crossUp (hup : (j : ℕ) = i + 1) :
    Bim k μj μij ≫ Bim k μ μj ⟶ Bim k μi μij ≫ Bim k μ μi :=
  crossComm s1 s2 s3 s4 (fun h => by subst h; omega) (by omega) (-1)

lemma crossUp_isHomogeneous (hup : (j : ℕ) = i + 1) :
    (crossUp (k := k) s1 s2 s3 s4 hup).IsHomogeneous 0 :=
  crossComm_isHomogeneous _ _ _ _ _ _ _

/-- **The paper's formula for `j = i + 1`**: `ξ_i^a ⊗ ξ_{i+1}^b ↦ -ξ_{i+1}^b ⊗ ξ_i^a`
(all `a, b`). -/
theorem crossUp_tmul (hup : (j : ℕ) = i + 1) (a b : ℕ) :
    (crossUp (k := k) s1 s2 s3 s4 hup).toLin (tmul (zE s2 a) (zE s1 b)) = -tmul (zE s4 b) (zE s3 a) := by
  rw [crossUp, crossComm_tmul, neg_one_smul]

/-- `crossUp` is the unique 2-morphism with the paper's values on the basis. -/
theorem crossUp_unique (hup : (j : ℕ) = i + 1)
    (φ : Bim k μj μij ≫ Bim k μ μj ⟶ Bim k μi μij ≫ Bim k μ μi)
    (h : ∀ (a : Fin (μj.1 i.succ)) (b : Fin (μ.1 j.succ)),
      φ.toLin (tmul (zE s2 a) (zE s1 b)) = -tmul (zE s4 b) (zE s3 a)) :
    φ = crossUp s1 s2 s3 s4 hup :=
  hom_ext_basis s1 s2 _ _ fun a b => by rw [h, crossUp_tmul]

end Comm

end KLCross

end CatSW

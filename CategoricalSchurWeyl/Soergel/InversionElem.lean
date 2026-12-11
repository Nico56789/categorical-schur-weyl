/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Soergel.InversionLocal

/-!
# The local mixed crossing on elements

Elementwise formulas for `sigmaLoc`, `capP`, `cupP` and the dots, used to compute the mixed
crossings on the right bases.
-/

@[expose] public section

open CategoryTheory Bicategory MvPolynomial

namespace CatSW

universe u

namespace Vmn

open WeakComp KLLocal

/-- A homogeneous morphism of graded bimodules which is bijective is an isomorphism. -/
lemma isIso_of_bijective_hom {k : Type u} [CommRing k] {A B : GrAlg k} {M N : GrBimod A B}
    (f : M ⟶ N) {d : ℤ} (hd : f.IsHomogeneous d) (hb : Function.Bijective f.toLin) : IsIso f := by
  let e := GrBimod.isoOfLinearEquiv (LinearEquiv.ofBijective f.toLin hb) f.isBimodMap d hd
  have : e.hom = f := GrBimod.hom_ext rfl
  rw [← this]
  infer_instance

section Generic

variable {k : Type u} [CommRing k] {Aρ Aν Aμ Aμ' C : GrAlg k}
  {F' : Aρ ⟶ Aμ'} {Eiρ : Aμ' ⟶ Aρ} {Ejν : Aρ ⟶ Aν} {Fiμ : Aν ⟶ Aμ} {Ejμ : Aμ' ⟶ Aμ}
  {Eiν : Aμ ⟶ Aν}

/-- The part of `genSigma` after the cup. -/
noncomputable def genPsi (cross : Eiρ ≫ Ejν ⟶ Ejμ ≫ Eiν) (cap : Eiν ≫ Fiμ ⟶ 𝟙 Aμ)
    (P : Aμ ⟶ C) : Eiρ ≫ (Ejν ≫ (Fiμ ≫ P)) ⟶ Ejμ ≫ P :=
  (α_ _ _ _).inv ≫ cross ▷ (Fiμ ≫ P) ≫ (α_ _ _ _).hom ≫
    Ejμ ◁ ((α_ _ _ _).inv ≫ cap ▷ P ≫ (λ_ P).hom)

/-- `genSigma` on elements, given an expansion of the cup. -/
lemma genSigma_apply (cup : 𝟙 Aρ ⟶ F' ≫ Eiρ) (cross : Eiρ ≫ Ejν ⟶ Ejμ ≫ Eiν)
    (cap : Eiν ≫ Fiμ ⟶ 𝟙 Aμ) (P : Aμ ⟶ C) {ι : Type*} (s : Finset ι) (c : ι → k)
    (a : ι → F'.carrier) (b : ι → Eiρ.carrier)
    (hcup : cup.toLin (1 : Aρ) = ∑ f ∈ s, c f • GrBimod.tmul (M := F') (N := Eiρ) (a f) (b f))
    (w : (Ejν ≫ (Fiμ ≫ P)).carrier) :
    (genSigma cup cross cap P).toLin w = ∑ f ∈ s, c f • GrBimod.tmul (M := F') (N := Ejμ ≫ P)
      (a f) ((genPsi cross cap P).toLin (GrBimod.tmul (M := Eiρ) (N := Ejν ≫ (Fiμ ≫ P))
        (b f) w)) := by
  rw [genSigma_eq]
  simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.leftUnitor_inv_toLin,
    GrAlg.whiskerRight_toLin_tmul, hcup, GrBimod.tmul_sum_left, GrBimod.tmul_smul_left, map_sum,
    map_smul, GrAlg.associator_hom_toLin_tmul, GrAlg.whiskerLeft_toLin_tmul]
  rfl

end Generic

/-! ### Symmetric functions -/

section Sym

variable {k : Type u} [CommRing k] {m : ℕ}

/-- `e_t(X) = ∑_{l ≤ t} (-1)^l e_{t-l}(X ∪ {q}) q^l` for `q ∉ X`. -/
lemma esymmOn_erase_eq {q : Fin m} {X : Finset (Fin m)} (hq : q ∉ X) (t : ℕ) :
    (esymmOn X t : MvPolynomial (Fin m) k) =
      ∑ l ∈ Finset.range (t + 1), (-1) ^ l * esymmOn (insert q X) (t - l) * MvPolynomial.X q ^ l := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := esymmOn_insert (k := k) hq t
    rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul, pow_zero, mul_one]
    have e1 : (esymmOn X (t + 1) : MvPolynomial (Fin m) k) =
        esymmOn (insert q X) (t + 1) - MvPolynomial.X q * esymmOn X t := by rw [h]; ring
    rw [e1, ih, Finset.mul_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [show t + 1 - (l + 1) = t - l by omega]
    ring

end Sym

/-! ### The local maps on elements -/

section Elem

open GrBimod

variable {k : Type u} [CommRing k] {n m : ℕ} {C : GrAlg k}

section Step

variable {i : Fin n} {μ ν : WeakComp n m} (hs : CatSW.StepRel i μ ν)

/-- `ξ^p` as an element of the shifted bimodule `E_i(μ){…}`. -/
noncomputable def zEs (p : ℕ) : (Ep k i μ ν).carrier := zE hs p

/-- `ξ^p` as an element of the shifted bimodule `F_i(ν){…}`. -/
noncomputable def zFs (p : ℕ) : (Fp k i μ ν).carrier := zF hs p

/-- `e_t(X)` as an element of the shifted bimodule `E_i(μ){…}`. -/
noncomputable def eXEs (t : ℕ) : (Ep k i μ ν).carrier := eXE hs t

/-- `e_t(X) = ∑_{l ≤ t} (-1)^l e_{t-l}(Z) ξ^l` in `E_i(μ)`, with `e(Z) ∈ R^{L(ν)}` acting on the
left. -/
lemma eXE_eq (t : ℕ) : eXE (k := k) hs t = ∑ l ∈ Finset.range (t + 1), ((-1 : k) ^ l) •
    (CatSW.Bim k μ ν).lact (Rinv.mk (esymmOn hs.Zb (t - l)) (hs.esymmOn_Zb_mem _)) (zE hs l) := by
  apply ringBimod.ext
  simp only [eXE, ringBimod.val_mk, ringBimod.val_sum, ringBimod.val_smul, ringBimod.val_lact,
    Rinv.coe_mk, zE]
  rw [esymmOn_erase_eq hs.q_notMem_Xb t, hs.insert_Xb]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_eq_C_mul, map_pow, map_neg, map_one]; ring

lemma eXEs_eq (t : ℕ) : eXEs (k := k) hs t = ∑ l ∈ Finset.range (t + 1), ((-1 : k) ^ l) •
    (Ep k i μ ν).lact (Rinv.mk (esymmOn hs.Zb (t - l)) (hs.esymmOn_Zb_mem _)) (zEs hs l) :=
  eXE_eq hs t

variable [IsDomain k]

/-- The shifted cup on `1`: `∑_f (-1)^{a-f} ξ^f ⊗ e_{a-f}(X)`. -/
lemma cupShift_one : (cupShift hs).toLin (1 : Rinv k m (L μ)) =
    ∑ f ∈ Finset.range (μ.1 i.castSucc + 1), ((-1 : k) ^ (μ.1 i.castSucc - f)) •
      tmul (M := Fp k i μ ν) (N := Ep k i μ ν) (zFs hs f) (eXEs hs (μ.1 i.castSucc - f)) := by
  have h2 : (cupShift hs).toLin (1 : Rinv k m (L μ)) =
      ((GrBimod.shiftIso (CatSW.Bim k ν μ) _).inv ▷ CatSW.Bim k μ ν ≫
        Fp k i μ ν ◁ (GrBimod.shiftIso (CatSW.Bim k μ ν) _).inv).toLin
        ((cupLocal hs).toLin (1 : Rinv k m (L μ))) := rfl
  rw [h2, cupLocal_one, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul]
  rfl

/-- The shifted cap on `ξ^p ⊗ ξ^q ⊗ y`. -/
lemma capP_zE_zF (P : Rinv k m (L ν) ⟶ C) (p q : ℕ) (y : P.carrier) :
    (capP hs P).toLin (tmul (M := Ep k i μ ν) (N := Fp k i μ ν ≫ P) (zEs hs p)
      (tmul (M := Fp k i μ ν) (N := P) (zFs hs q) y)) =
      P.lact ((capLocal hs).toLin (tmul (M := CatSW.Bim k μ ν) (N := CatSW.Bim k ν μ)
        (zE hs p) (zF hs q))) y := rfl

lemma capLocal_zE_zF_of_lt {p q : ℕ} (h : p + q < μ.1 i.castSucc) :
    (capLocal hs).toLin (tmul (M := CatSW.Bim k μ ν) (N := CatSW.Bim k ν μ) (zE hs p) (zF hs q)) =
      (0 : Rinv k m (L ν)) := by
  apply Rinv.ext (J := L ν)
  rw [capLocal_zE_zF, ite_eq_right (by omega)]
  rfl

lemma capLocal_zE_zF_of_eq {p q : ℕ} (h : p + q = μ.1 i.castSucc) :
    (capLocal hs).toLin (tmul (M := CatSW.Bim k μ ν) (N := CatSW.Bim k ν μ) (zE hs p) (zF hs q)) =
      (1 : Rinv k m (L ν)) := by
  apply Rinv.ext (J := L ν)
  rw [capLocal_zE_zF, ite_eq_left (by omega), h, Nat.sub_self, hsymmOn_zero]
  rfl

lemma capP_of_lt (P : Rinv k m (L ν) ⟶ C) {p q : ℕ} (h : p + q < μ.1 i.castSucc) (y : P.carrier) :
    (capP hs P).toLin (tmul (M := Ep k i μ ν) (N := Fp k i μ ν ≫ P) (zEs hs p)
      (tmul (M := Fp k i μ ν) (N := P) (zFs hs q) y)) = 0 := by
  rw [capP_zE_zF, capLocal_zE_zF_of_lt hs h, map_zero]; rfl

lemma capP_of_eq (P : Rinv k m (L ν) ⟶ C) {p q : ℕ} (h : p + q = μ.1 i.castSucc) (y : P.carrier) :
    (capP hs P).toLin (tmul (M := Ep k i μ ν) (N := Fp k i μ ν ≫ P) (zEs hs p)
      (tmul (M := Fp k i μ ν) (N := P) (zFs hs q) y)) = y := by
  rw [capP_zE_zF, capLocal_zE_zF_of_eq hs h, map_one]; rfl

/-- The dot on `ξ^p`. -/
lemma dotShift_zEs (p : ℕ) : (dotShift hs).toLin (zEs hs p) = zEs (k := k) hs (p + 1) :=
  ringBimod.ext (by
    show ringBimod.val ((dotE hs).toLin (zE hs p)) = ringBimod.val (zE (k := k) hs (p + 1))
    rw [val_dotE]; simp [zE, pow_succ, mul_comm])

/-- The downward dot on `ξ^p`. -/
lemma fdot_zFs (p : ℕ) : (fdot hs).toLin (zFs hs p) = zFs (k := k) hs (p + 1) :=
  ringBimod.ext (by
    show ringBimod.val ((dotF hs).toLin (zF hs p)) = ringBimod.val (zF (k := k) hs (p + 1))
    rw [val_dotF]; simp [zF, pow_succ, mul_comm])

lemma dotShift_whiskerRight_tmul {D : GrAlg k} (N : Rinv k m (L μ) ⟶ D) (p : ℕ) (z : N.carrier) :
    (dotShift hs ▷ N).toLin (tmul (M := Ep k i μ ν) (N := N) (zEs hs p) z) =
      tmul (M := Ep k i μ ν) (N := N) (zEs hs (p + 1)) z := by
  rw [GrAlg.whiskerRight_toLin_tmul, dotShift_zEs]

lemma fdot_whiskerRight_tmul {D : GrAlg k} (N : Rinv k m (L ν) ⟶ D) (p : ℕ) (z : N.carrier) :
    (fdot hs ▷ N).toLin (tmul (M := Fp k i μ ν) (N := N) (zFs hs p) z) =
      tmul (M := Fp k i μ ν) (N := N) (zFs hs (p + 1)) z := by
  rw [GrAlg.whiskerRight_toLin_tmul, fdot_zFs]

end Step

section Coords

variable [IsDomain k]

/-- Extension by zero of a function on `Fin N`. -/
noncomputable def extN {X : Type*} [Zero X] {N : ℕ} (y : Fin N → X) : ℕ → X :=
  fun p => if h : p < N then y ⟨p, h⟩ else 0

omit [CommRing k] [IsDomain k] in
lemma sum_fin_extN {X : Type*} [AddCommMonoid X] [Zero X] {Z : Type*} [AddCommMonoid Z] {N : ℕ}
    (y : Fin N → X) (g : ℕ → X → Z) :
    ∑ r : Fin N, g r (y r) = ∑ p ∈ Finset.range N, g p (extN y p) := by
  rw [← Fin.sum_univ_eq_sum_range (fun p => g p (extN y p)) N]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [extN, r.isLt]

variable {i j : Fin n} {A B D : WeakComp n m} {E' : GrAlg k}

/-- **Right basis of `E ⊗ (F ⊗ P)`** (existence): `ξ^p ⊗ ξ^q ⊗ y_{pq}`, `p < A_{j+1}`,
`q < A_i + 1`. -/
theorem EF_coords (hE : CatSW.StepRel j A B) (hF : CatSW.StepRel i A D)
    (P : Rinv k m (L D) ⟶ E') (t : (Ep k j A B ≫ (Fp k i A D ≫ P)).carrier) :
    ∃ y : ℕ → ℕ → P.carrier, t = ∑ p ∈ Finset.range (A.1 j.succ),
      ∑ q ∈ Finset.range (A.1 i.castSucc + 1), tmul (M := Ep k j A B) (N := Fp k i A D ≫ P)
        (zEs hE p) (tmul (M := Fp k i A D) (N := P) (zFs hF q) (y p q)) := by
  obtain ⟨y1, h1⟩ := E_tensor_exists hE (Fp k i A D ≫ P) t
  replace h1 : t = ∑ r : Fin (A.1 j.succ), tmul (M := Ep k j A B) (N := Fp k i A D ≫ P)
      (zEs hE r) (y1 r) := h1
  choose y2 h2 using fun r => F_tensor_exists hF P (y1 r)
  replace h2 : ∀ r, y1 r = ∑ q : Fin (A.1 i.castSucc + 1), tmul (M := Fp k i A D) (N := P)
      (zFs hF q) (y2 r q) := h2
  refine ⟨fun p q => extN (fun r => extN (y2 r) q) p, ?_⟩
  refine h1.trans ?_
  rw [sum_fin_extN y1 (fun p z => tmul (M := Ep k j A B) (N := Fp k i A D ≫ P) (zEs hE p) z)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  have e : extN y1 p = y1 ⟨p, hp⟩ := by simp [extN, hp]
  rw [e, h2 ⟨p, hp⟩, GrBimod.tmul_sum_right]
  rw [sum_fin_extN (y2 ⟨p, hp⟩) (fun q z => tmul (M := Ep k j A B) (N := Fp k i A D ≫ P)
    (zEs hE p) (tmul (M := Fp k i A D) (N := P) (zFs hF q) z))]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [extN, hp]

end Coords

section Sig

variable [IsDomain k] {i j : Fin n} {ν ρ μ μ' : WeakComp n m}
  (s1 : CatSW.StepRel j ν ρ) (s2 : CatSW.StepRel i ρ μ') (s3 : CatSW.StepRel i ν μ)
  (s4 : CatSW.StepRel j μ μ') (P : Rinv k m (L μ) ⟶ C)

/-- The part of the mixed crossing after the cup. -/
noncomputable abbrev psiLoc : Ep k i ρ μ' ≫ (Ep k j ν ρ ≫ (Fp k i ν μ ≫ P)) ⟶ Ep k j μ μ' ≫ P :=
  genPsi (crossShift s1 s2 s3 s4) (capShift s3) P

lemma sigmaLoc_apply (w : (Ep k j ν ρ ≫ (Fp k i ν μ ≫ P)).carrier) :
    (sigmaLoc s1 s2 s3 s4 P).toLin w =
      ∑ f ∈ Finset.range (ρ.1 i.castSucc + 1), ((-1 : k) ^ (ρ.1 i.castSucc - f)) •
        tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 f)
          ((psiLoc s1 s2 s3 s4 P).toLin (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ ≫ (Fp k i ν μ ≫ P))
            (eXEs s2 (ρ.1 i.castSucc - f)) w)) :=
  genSigma_apply _ _ _ P _ _ _ _ (cupShift_one s2) w

lemma psiLoc_lact (c : Rinv k m (L μ')) (e : Ep k i ρ μ')
    (w : (Ep k j ν ρ ≫ (Fp k i ν μ ≫ P)).carrier) :
    (psiLoc s1 s2 s3 s4 P).toLin (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ ≫ (Fp k i ν μ ≫ P))
      ((Ep k i ρ μ').lact c e) w) =
      (Ep k j μ μ' ≫ P).lact c ((psiLoc s1 s2 s3 s4 P).toLin (tmul e w)) := by
  rw [← GrBimod.Hom.map_lact]
  rfl

lemma psiLoc_tmul (e : Ep k i ρ μ') (x : Ep k j ν ρ) (z : (Fp k i ν μ ≫ P).carrier) :
    (psiLoc s1 s2 s3 s4 P).toLin (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ ≫ (Fp k i ν μ ≫ P)) e
      (tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P) x z)) =
      ((α_ _ _ _).hom ≫ Ep k j μ μ' ◁ capP s3 P).toLin
        (tmul ((crossShift s1 s2 s3 s4).toLin (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ) e x)) z) :=
  rfl

lemma assoc_capP_tmul (A : Ep k j μ μ') (B : Ep k i ν μ) (z : (Fp k i ν μ ≫ P).carrier) :
    ((α_ _ _ _).hom ≫ Ep k j μ μ' ◁ capP s3 P).toLin
      (tmul (M := Ep k j μ μ' ≫ Ep k i ν μ) (N := Fp k i ν μ ≫ P)
        (tmul (M := Ep k j μ μ') (N := Ep k i ν μ) A B) z) =
      tmul (M := Ep k j μ μ') (N := P) A ((capP s3 P).toLin (tmul B z)) := rfl

lemma cross_zEs_far (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (a b : ℕ) :
    (crossShift s1 s2 s3 s4).toLin (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ) (zEs s2 a) (zEs s1 b)) =
      tmul (M := Ep k j μ μ') (N := Ep k i ν μ) (zEs s4 b) (zEs s3 a) := by
  rw [crossShift_toLin, crossLocal_far _ _ _ _ hfar]
  exact KLCross.crossFar_tmul s1 s2 s3 s4 hfar a b

lemma cross_zEs_up (hup : (j : ℕ) = i + 1) (a b : ℕ) :
    (crossShift s1 s2 s3 s4).toLin (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ) (zEs s2 a) (zEs s1 b)) =
      -tmul (M := Ep k j μ μ') (N := Ep k i ν μ) (zEs s4 b) (zEs s3 a) := by
  rw [crossShift_toLin, crossLocal_up _ _ _ _ hup]
  exact KLCross.crossUp_tmul s1 s2 s3 s4 hup a b

lemma cross_zEs_down (hdown : (i : ℕ) = j + 1) (a b : ℕ) :
    (crossShift s1 s2 s3 s4).toLin (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ) (zEs s2 a) (zEs s1 b)) =
      tmul (M := Ep k j μ μ') (N := Ep k i ν μ) (zEs s4 b) (zEs s3 (a + 1)) -
        tmul (M := Ep k j μ μ') (N := Ep k i ν μ) (zEs s4 (b + 1)) (zEs s3 a) := by
  rw [crossShift_toLin, crossLocal_down _ _ _ _ hdown]
  exact KLCross.crossDown_tmul s1 s2 s3 s4 hdown a b

/-- If `ψ(ξ^l ⊗ w) = 0` for `l < a` and `ψ(ξ^a ⊗ w) = v` (`a = ρ_i`), then `σ w = 1 ⊗ v`. -/
lemma sigmaLoc_eq_of_psi (w : (Ep k j ν ρ ≫ (Fp k i ν μ ≫ P)).carrier)
    (v : (Ep k j μ μ' ≫ P).carrier)
    (h0 : ∀ l < ρ.1 i.castSucc, (psiLoc s1 s2 s3 s4 P).toLin
      (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ ≫ (Fp k i ν μ ≫ P)) (zEs s2 l) w) = 0)
    (ha : (psiLoc s1 s2 s3 s4 P).toLin
      (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ ≫ (Fp k i ν μ ≫ P)) (zEs s2 (ρ.1 i.castSucc)) w) = v) :
    (sigmaLoc s1 s2 s3 s4 P).toLin w = tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 0) v := by
  set a := ρ.1 i.castSucc with hadef
  have hψ : ∀ t, (psiLoc s1 s2 s3 s4 P).toLin
      (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ ≫ (Fp k i ν μ ≫ P)) (eXEs s2 t) w) =
      ∑ l ∈ Finset.range (t + 1), ((-1 : k) ^ l) • (Ep k j μ μ' ≫ P).lact
        (Rinv.mk (esymmOn s2.Zb (t - l)) (s2.esymmOn_Zb_mem _))
        ((psiLoc s1 s2 s3 s4 P).toLin (tmul (M := Ep k i ρ μ') (N := Ep k j ν ρ ≫ (Fp k i ν μ ≫ P))
          (zEs s2 l) w)) := by
    intro t
    rw [eXEs_eq, GrBimod.tmul_sum_left, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [GrBimod.tmul_smul_left, map_smul]
    exact congrArg _ (psiLoc_lact s1 s2 s3 s4 P _ _ w)
  rw [sigmaLoc_apply, Finset.sum_eq_single 0]
  · rw [hψ, Nat.sub_zero, Finset.sum_eq_single a, ha, Nat.sub_self, ← hadef]
    · have h1 : Rinv.mk (esymmOn s2.Zb 0) (s2.esymmOn_Zb_mem 0) = (1 : Rinv k m (L μ')) :=
        Rinv.ext (by simp)
      rw [h1, map_one, one_apply_eq_self, GrBimod.tmul_smul_right, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    · intro l hl hla
      rw [Finset.mem_range] at hl
      rw [h0 l (by omega), map_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self a)) h
  · intro f hf hf0
    rw [Finset.mem_range] at hf
    rw [hψ, Finset.sum_eq_zero, tmul_zero_right, smul_zero]
    intro l hl
    rw [Finset.mem_range] at hl
    rw [h0 l (by omega), map_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos a)) h

omit [IsDomain k] in
lemma rho_i_of_far (s1 : CatSW.StepRel j ν ρ) (hij : i ≠ j) (hji : (i : ℕ) ≠ j + 1) : ρ.1 i.castSucc = ν.1 i.castSucc :=
  s1.2.2 _ (fun h => hij (Fin.castSucc_injective _ h))
    (fun h => hji (by have := congrArg Fin.val h; simpa using this))

/-- The mixed crossing on `1 ⊗ 1 ⊗ y`, case `|i - j| > 1`. -/
theorem sigmaLoc_base_far (hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (y : P.carrier) :
    (sigmaLoc s1 s2 s3 s4 P).toLin (tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P) (zEs s1 0)
      (tmul (M := Fp k i ν μ) (N := P) (zFs s3 0) y)) =
      tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 0)
        (tmul (M := Ep k j μ μ') (N := P) (zEs s4 0) y) := by
  have ha : ρ.1 i.castSucc = ν.1 i.castSucc :=
    rho_i_of_far s1 (fun h => by subst h; omega) (by omega)
  apply sigmaLoc_eq_of_psi
  · intro l hl
    rw [psiLoc_tmul, cross_zEs_far s1 s2 s3 s4 hfar, assoc_capP_tmul,
      capP_of_lt s3 P (by omega), GrBimod.tmul_zero_right]
  · rw [psiLoc_tmul, cross_zEs_far s1 s2 s3 s4 hfar, assoc_capP_tmul,
      capP_of_eq s3 P (by omega)]

/-- The mixed crossing on `1 ⊗ 1 ⊗ y`, case `j = i + 1`. -/
theorem sigmaLoc_base_up (hup : (j : ℕ) = i + 1) (y : P.carrier) :
    (sigmaLoc s1 s2 s3 s4 P).toLin (tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P) (zEs s1 0)
      (tmul (M := Fp k i ν μ) (N := P) (zFs s3 0) y)) =
      -tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 0)
        (tmul (M := Ep k j μ μ') (N := P) (zEs s4 0) y) := by
  have ha : ρ.1 i.castSucc = ν.1 i.castSucc :=
    rho_i_of_far s1 (fun h => by subst h; omega) (by omega)
  rw [← GrBimod.tmul_neg_right]
  apply sigmaLoc_eq_of_psi
  · intro l hl
    rw [psiLoc_tmul, cross_zEs_up s1 s2 s3 s4 hup, GrBimod.tmul_neg_left, map_neg,
      assoc_capP_tmul, capP_of_lt s3 P (by omega), GrBimod.tmul_zero_right, neg_zero]
  · rw [psiLoc_tmul, cross_zEs_up s1 s2 s3 s4 hup, GrBimod.tmul_neg_left, map_neg,
      assoc_capP_tmul, capP_of_eq s3 P (by omega)]

/-- The mixed crossing on `1 ⊗ 1 ⊗ y`, case `j = i - 1`. -/
theorem sigmaLoc_base_down (hdown : (i : ℕ) = j + 1) (y : P.carrier) :
    (sigmaLoc s1 s2 s3 s4 P).toLin (tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P) (zEs s1 0)
      (tmul (M := Fp k i ν μ) (N := P) (zFs s3 0) y)) =
      tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 0)
        (tmul (M := Ep k j μ μ') (N := P) (zEs s4 0) y) := by
  have hji : j.succ = i.castSucc := Fin.ext (by simp [hdown])
  have ha : ν.1 i.castSucc = ρ.1 i.castSucc + 1 := by rw [← hji]; exact s1.2.1
  apply sigmaLoc_eq_of_psi
  · intro l hl
    rw [psiLoc_tmul, cross_zEs_down s1 s2 s3 s4 hdown, GrBimod.tmul_sub_left, map_sub,
      assoc_capP_tmul, assoc_capP_tmul, capP_of_lt s3 P (by omega), capP_of_lt s3 P (by omega),
      GrBimod.tmul_zero_right, GrBimod.tmul_zero_right, sub_zero]
  · rw [psiLoc_tmul, cross_zEs_down s1 s2 s3 s4 hdown, GrBimod.tmul_sub_left, map_sub,
      assoc_capP_tmul, assoc_capP_tmul, capP_of_eq s3 P (by omega), capP_of_lt s3 P (by omega),
      GrBimod.tmul_zero_right, sub_zero]

variable {s1 s2 s3 s4 P} in
/-- The mixed crossing `σ_ij`, `i ≠ j`, on the basis: from its value on `1 ⊗ 1 ⊗ y`. -/
theorem sigmaLoc_basis (hij : i ≠ j) (c : k)
    (hbase : ∀ y : P.carrier, (sigmaLoc s1 s2 s3 s4 P).toLin
      (tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P) (zEs s1 0)
        (tmul (M := Fp k i ν μ) (N := P) (zFs s3 0) y)) =
      c • tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 0)
        (tmul (M := Ep k j μ μ') (N := P) (zEs s4 0) y)) (p q : ℕ) (y : P.carrier) :
    (sigmaLoc s1 s2 s3 s4 P).toLin (tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P) (zEs s1 p)
      (tmul (M := Fp k i ν μ) (N := P) (zFs s3 q) y)) =
      c • tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 q)
        (tmul (M := Ep k j μ μ') (N := P) (zEs s4 p) y) := by
  have hq : ∀ q, (sigmaLoc s1 s2 s3 s4 P).toLin (tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P)
      (zEs s1 0) (tmul (M := Fp k i ν μ) (N := P) (zFs s3 q) y)) =
      c • tmul (M := Fp k i ρ μ') (N := Ep k j μ μ' ≫ P) (zFs s2 q)
        (tmul (M := Ep k j μ μ') (N := P) (zEs s4 0) y) := by
    intro q
    induction q with
    | zero => exact hbase y
    | succ q ih =>
      have h := congrArg (fun φ => φ.toLin (tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P)
        (zEs s1 0) (tmul (M := Fp k i ν μ) (N := P) (zFs s3 q) y)))
        (sigmaLoc_dot_right s1 s2 s3 s4 P hij)
      simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, GrAlg.whiskerLeft_toLin_tmul,
        fdot_whiskerRight_tmul] at h
      rw [h, ih, map_smul, fdot_whiskerRight_tmul]
  induction p with
  | zero => exact hq q
  | succ p ih =>
    have h := congrArg (fun φ => φ.toLin (tmul (M := Ep k j ν ρ) (N := Fp k i ν μ ≫ P)
      (zEs s1 p) (tmul (M := Fp k i ν μ) (N := P) (zFs s3 q) y)))
      (sigmaLoc_dot_left s1 s2 s3 s4 P hij)
    simp only [GrAlg.comp₂_toLin, LinearMap.comp_apply, dotShift_whiskerRight_tmul] at h
    rw [h, ih, map_smul, GrAlg.whiskerLeft_toLin_tmul, dotShift_whiskerRight_tmul]

end Sig

section SigDiag

variable [IsDomain k] {i : Fin n} {ν μ π : WeakComp n m}
  (t1 : CatSW.StepRel i ν μ) (t2 : CatSW.StepRel i μ π) (P : Rinv k m (L μ) ⟶ C)

lemma cross_zEs_diag (a b : ℕ) :
    (crossShift t1 t2 t1 t2).toLin (tmul (M := Ep k i μ π) (N := Ep k i ν μ) (zEs t2 a) (zEs t1 b)) =
      ∑ f ∈ Finset.range a, tmul (M := Ep k i μ π) (N := Ep k i ν μ) (zEs t2 (a + b - 1 - f))
          (zEs t1 f) -
        ∑ g ∈ Finset.range b, tmul (M := Ep k i μ π) (N := Ep k i ν μ) (zEs t2 (a + b - 1 - g))
          (zEs t1 g) := by
  rw [crossShift_toLin, crossLocal_diag]
  exact KLCross.crossDiag_tmul t1 t2 a b

/-- The mixed crossing `σ_ii` on `1 ⊗ 1 ⊗ y`. -/
theorem sigmaD_base (y : P.carrier) :
    (sigmaD t1 t2 P).toLin (tmul (M := Ep k i ν μ) (N := Fp k i ν μ ≫ P) (zEs t1 0)
      (tmul (M := Fp k i ν μ) (N := P) (zFs t1 0) y)) =
      tmul (M := Fp k i μ π) (N := Ep k i μ π ≫ P) (zFs t2 0)
        (tmul (M := Ep k i μ π) (N := P) (zEs t2 0) y) := by
  have ha : μ.1 i.castSucc = ν.1 i.castSucc + 1 := t1.1
  have hψ : ∀ l, (psiLoc t1 t2 t1 t2 P).toLin (tmul (zEs t2 l)
      (tmul (M := Ep k i ν μ) (N := Fp k i ν μ ≫ P) (zEs t1 0)
        (tmul (M := Fp k i ν μ) (N := P) (zFs t1 0) y))) =
      ∑ f ∈ Finset.range l, tmul (M := Ep k i μ π) (N := P) (zEs t2 (l - 1 - f))
        ((capP t1 P).toLin (tmul (zEs t1 f) (tmul (M := Fp k i ν μ) (N := P) (zFs t1 0) y))) := by
    intro l
    rw [psiLoc_tmul, cross_zEs_diag, Finset.range_zero, Finset.sum_empty, sub_zero,
      GrBimod.tmul_sum_left, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [assoc_capP_tmul, add_zero]
  apply sigmaLoc_eq_of_psi
  · intro l hl
    rw [hψ]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [Finset.mem_range] at hf
    rw [capP_of_lt t1 P (by omega), GrBimod.tmul_zero_right]
  · rw [hψ, Finset.sum_eq_single (ν.1 i.castSucc)]
    · rw [capP_of_eq t1 P (by omega), show μ.1 i.castSucc - 1 - ν.1 i.castSucc = 0 by omega]
    · intro f hf hfne
      rw [Finset.mem_range] at hf
      rw [capP_of_lt t1 P (by omega), GrBimod.tmul_zero_right]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end SigDiag

end Elem

end Vmn

end CatSW

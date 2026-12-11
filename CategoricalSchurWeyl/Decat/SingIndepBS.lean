/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.Decat.SingIndepInv
public import CategoricalSchurWeyl.Soergel.ClassicalSoergel

/-!
# Eigen-functionals on Bott–Samelson bimodules

Auxiliary material for `Decat/SingIndep.lean`.  Let `BS(l) = R ⊗_{R^{s_1}} R ⊗ ⋯ ⊗_{R^{s_r}} R`
(`classicalBSList k m l`, `l = s_1 ⋯ s_r`), `Q = Frac(R)`, `ι : R → Q`.  For a functional
`g : BS(l) → Q` with `g(x b) = g(x) ι(b)` and `g(a' x) = c g(x)` (`a' ∈ R`, `c ∈ Q`):

* **vanishing** (`eig_classicalBS_root`): if `g ≠ 0` then `c = ι(σ(a'))` for some
  `σ ∈ subProds l`, where `subProds l` is the set of `s_{i_p} ⋯ s_{i_1}` for the subwords
  `s_{i_1} ⋯ s_{i_p}` of `l` (`mem_subProds`).  Proof by induction on `l`, using that `a'` is a
  root of `(T - a')(T - s(a'))`, whose coefficients `a' + s(a')`, `a' s(a')` lie in `R^s`.
* **existence** (`exists_eig_classicalBS`): there is such a `ψ ≠ 0` for the full word, with
  `c = ι(twist l (a'))`, `twist l = s_r ⋯ s_1`, namely
  `ψ(r_0 ⊗ r_1 ⊗ ⋯ ⊗ r_r) = ∏_i (s_r ⋯ s_{i+1})(r_i)`.

Both are then transported to the restriction `res_J BS(l) = R^{J ∩ ∅} ⊗_R BS(l) ∈ ^J𝓑^∅`
(`eig_res_root`, `exists_eig_res`).  Everything works over any field `k` (no division by `2`).
-/

@[expose] public section

namespace CatSW

open CategoryTheory MvPolynomial GrBimod

universe u

namespace Vmn

variable {k : Type u} [Field k] {m : ℕ}

/-! ### Permutations attached to words -/

/-- `subProds l`: the products `s_{i_p} ⋯ s_{i_1}` over the subwords `s_{i_1} ⋯ s_{i_p}` of `l`
(products in reverse order). -/
def subProds : List (Fin (m - 1)) → Set (Equiv.Perm (Fin m))
  | [] => {1}
  | s :: l => subProds l ∪ (fun σ => σ * simpleSwap m s) '' subProds l

/-- `twist l = s_r ⋯ s_1` for `l = s_1 ⋯ s_r`. -/
def twist : List (Fin (m - 1)) → Equiv.Perm (Fin m)
  | [] => 1
  | s :: l => twist l * simpleSwap m s

lemma twist_eq (l : List (Fin (m - 1))) : twist l = ((l.map (simpleSwap m)).prod)⁻¹ := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [twist, ih, mul_inv_rev, simpleSwap, Equiv.swap_inv]

/-- The elements of `subProds l` are inverses of products of subwords of `l`. -/
lemma mem_subProds {l : List (Fin (m - 1))} {σ : Equiv.Perm (Fin m)} (h : σ ∈ subProds l) :
    ∃ l' : List (Fin (m - 1)), l'.Sublist l ∧ σ⁻¹ = (l'.map (simpleSwap m)).prod := by
  induction l generalizing σ with
  | nil =>
    rw [subProds, Set.mem_singleton_iff] at h
    exact ⟨[], List.Sublist.slnil, by simp [h]⟩
  | cons s l ih =>
    rcases h with h | ⟨τ, hτ, rfl⟩
    · obtain ⟨l', hl', e⟩ := ih h
      exact ⟨l', hl'.cons s, e⟩
    · obtain ⟨l', hl', e⟩ := ih hτ
      exact ⟨s :: l', hl'.cons_cons s, by simp [mul_inv_rev, e, simpleSwap, Equiv.swap_inv]⟩

/-! ### Algebra -/

variable (k m) in
/-- `r ↦ ι(σ(r)) : R → Q`. -/
noncomputable def ισ (σ : Equiv.Perm (Fin m)) : RR k m →ₐ[k] QF k m :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Fin m) k) (QF k m)).comp
    ((rename σ).comp (Rinv.val k m ∅))

lemma ισ_apply (σ : Equiv.Perm (Fin m)) (r : RR k m) :
    ισ k m σ r = algebraMap (MvPolynomial (Fin m) k) (QF k m) (rename σ (r : MvPolynomial _ k)) :=
  rfl

lemma ισ_one (r : RR k m) : ισ k m 1 r = ιQ k m r := by
  rw [ισ_apply, ιQ_apply, Equiv.Perm.coe_one, rename_id_apply]

lemma mem_invariants_empty (f : MvPolynomial (Fin m) k) : f ∈ invariants k m ∅ :=
  fun _ h => absurd h (Set.notMem_empty _)

/-- `σ(r) ∈ R`. -/
noncomputable def renRR (σ : Equiv.Perm (Fin m)) (r : RR k m) : RR k m :=
  Rinv.mk (rename σ (r : MvPolynomial (Fin m) k)) (mem_invariants_empty _)

@[simp] lemma coe_renRR (σ : Equiv.Perm (Fin m)) (r : RR k m) :
    ((renRR σ r : RR k m) : MvPolynomial (Fin m) k) = rename σ (r : MvPolynomial _ k) := rfl

/-- `a + s(a) ∈ R^s`. -/
noncomputable def symSum (s : Fin (m - 1)) (a : RR k m) : Rinv k m {s} :=
  Rinv.mk ((a : MvPolynomial (Fin m) k) + rename (simpleSwap m s) a) (by
    intro j hj
    rw [Set.mem_singleton_iff] at hj
    subst hj
    rw [map_add, rename_rename, ← Equiv.Perm.coe_mul, simpleSwap, Equiv.swap_mul_self,
      Equiv.Perm.coe_one, rename_id_apply, add_comm])

/-- `a s(a) ∈ R^s`. -/
noncomputable def symProd (s : Fin (m - 1)) (a : RR k m) : Rinv k m {s} :=
  Rinv.mk ((a : MvPolynomial (Fin m) k) * rename (simpleSwap m s) a) (by
    intro j hj
    rw [Set.mem_singleton_iff] at hj
    subst hj
    rw [map_mul, rename_rename, ← Equiv.Perm.coe_mul, simpleSwap, Equiv.swap_mul_self,
      Equiv.Perm.coe_one, rename_id_apply, mul_comm])

lemma incl_symSum (s : Fin (m - 1)) (a : RR k m) :
    Rinv.incl (Set.empty_subset {s}) (symSum s a) = a + renRR (simpleSwap m s) a := rfl

lemma incl_symProd (s : Fin (m - 1)) (a : RR k m) :
    Rinv.incl (Set.empty_subset {s}) (symProd s a) = a * renRR (simpleSwap m s) a := rfl

lemma renRR_renRR (σ τ : Equiv.Perm (Fin m)) (r : RR k m) :
    renRR σ (renRR τ r) = renRR (σ * τ) r := by
  ext1
  simp [rename_rename]

/-! ### Vanishing -/

/-- In the regular bimodule `R`: a nonzero eigen-functional for `a'` has eigenvalue `ι(a')`. -/
lemma eig_regular_root (a' : RR k m) (c : QF k m) (g : RR k m →ₗ[k] QF k m)
    (hr : ∀ b x, g (b * x) = g x * ιQ k m b) (hl : ∀ x, g (a' * x) = c * g x) (hne : g ≠ 0) :
    c = ιQ k m a' := by
  have h1 : g 1 ≠ 0 := by
    intro h
    apply hne
    ext x
    have := hr x 1
    rw [mul_one, h, zero_mul] at this
    exact this
  have := hl 1
  rw [hr a' 1, mul_comm] at this
  exact (mul_right_cancel₀ h1 this).symm

/-- **Vanishing**: nonzero eigen-functionals on `BS(l)` have eigenvalue `ι(σ(a'))`,
`σ ∈ subProds l`. -/
theorem eig_classicalBS_root (l : List (Fin (m - 1))) (a' : RR k m) (c : QF k m)
    (g : (classicalBSList k m l : GrBimod (RR k m) (RR k m)) →ₗ[k] QF k m)
    (hg : g ∈ eigDual (ιQ k m) (classicalBSList k m l : GrBimod (RR k m) (RR k m)) a' c)
    (hne : g ≠ 0) : ∃ σ ∈ subProds l, c = ισ k m σ a' := by
  induction l generalizing a' c with
  | nil =>
    refine ⟨1, rfl, ?_⟩
    rw [ισ_one]
    exact eig_regular_root a' c g (fun b x => hg.1 b x) (fun x => hg.2 x) hne
  | cons s l ih =>
    let P : GrBimod (RR k m) (Rinv k m {s}) :=
      ofAlgHoms (GrAlg.Hom.id (RR k m)) (Rinv.incl (Set.empty_subset {s}))
    let B : GrBimod (RR k m) (RR k m) := classicalBSList k m l
    let N : GrBimod (Rinv k m {s}) (RR k m) :=
      restrict (Rinv.incl (Set.empty_subset {s})) (GrAlg.Hom.id (RR k m)) B
    let f : tensor P N →ₗ[k] QF k m := g
    have hf1 : ∀ (b : RR k m) (x : tensor P N), f ((tensor P N).ract b x) = f x * ιQ k m b :=
      hg.1
    have hf2 : ∀ x : tensor P N, f ((tensor P N).lact a' x) = c * f x := hg.2
    -- (F1) eigen-relation on pure tensors
    have F1 : ∀ (x : RR k m) (n : B), f (tmul (M := P) (N := N) (a' * x) n) =
        c * f (tmul (M := P) (N := N) x n) := fun x n => hf2 (tmul x n)
    -- (F2) balancing over `R^s`
    have F2 : ∀ (x : RR k m) (u : Rinv k m {s}) (n : B),
        f (tmul (M := P) (N := N) (x * Rinv.incl (Set.empty_subset {s}) u) n) =
          f (tmul (M := P) (N := N) x (B.lact (Rinv.incl (Set.empty_subset {s}) u) n)) := by
      intro x u n
      have := tmul_ract (M := P) (N := N) u x n
      rw [ofAlgHoms_ract_apply, restrict_lact_apply] at this
      rw [this]
    -- a pure tensor on which `f` does not vanish
    obtain ⟨r, n₀, hrn⟩ : ∃ (r : RR k m) (n : B), f (tmul (M := P) (N := N) r n) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hne
      have : f = 0 := tensor_ext fun x n => by simpa using hcon x n
      exact this
    set sa := renRR (simpleSwap m s) a' with hsa
    let gr : B →ₗ[k] QF k m := f ∘ₗ tmulₗ P N r
    have gr_apply : ∀ n, gr n = f (tmul (M := P) (N := N) r n) := fun _ => rfl
    have gr_ne : gr ≠ 0 := fun h => hrn (by rw [← gr_apply, h]; rfl)
    have gr_r : ∀ (b : RR k m) (n : B), gr (B.ract b n) = gr n * ιQ k m b := by
      intro b n
      rw [gr_apply, gr_apply, ← hf1]
      rfl
    -- the two relations coming from `a' + s a'` and `a' s a'`
    have R1 : ∀ n, gr (B.lact a' n) + gr (B.lact sa n) =
        c * gr n + f (tmul (M := P) (N := N) (r * sa) n) := by
      intro n
      have := F2 r (symSum s a') n
      rw [incl_symSum, ← hsa, map_add, LinearMap.add_apply, mul_add] at this
      erw [tmul_add_left, tmul_add_right] at this
      rw [map_add, map_add, mul_comm r a', F1] at this
      rw [gr_apply, gr_apply, gr_apply, ← this]
    have R2 : ∀ n, gr (B.lact sa (B.lact a' n)) = c * f (tmul (M := P) (N := N) (r * sa) n) := by
      intro n
      have := F2 r (symProd s a') n
      rw [incl_symProd, ← hsa, mul_comm a' sa, map_mul, mul_apply_eq_comp,
        show r * (sa * a') = a' * (r * sa) by ring, F1] at this
      rw [gr_apply, ← this]
    let h : B →ₗ[k] QF k m := gr ∘ₗ B.lact sa - c • gr
    have h_apply : ∀ n, h n = gr (B.lact sa n) - c * gr n := fun _ => rfl
    by_cases hh : h = 0
    · -- `gr` is an eigen-functional for `s a'`
      have hmem : gr ∈ eigDual (ιQ k m) B sa c := ⟨gr_r, fun n => by
        have := congrArg (fun φ : B →ₗ[k] QF k m => φ n) hh
        simp only [h_apply, LinearMap.zero_apply, sub_eq_zero] at this
        exact this⟩
      obtain ⟨σ, hσ, hc⟩ := ih sa c gr hmem gr_ne
      refine ⟨σ * simpleSwap m s, Or.inr ⟨σ, hσ, rfl⟩, ?_⟩
      rw [hc, ισ_apply, ισ_apply, hsa, coe_renRR, rename_rename, Equiv.Perm.coe_mul]
    · -- `h` is an eigen-functional for `a'`
      have hmem : h ∈ eigDual (ιQ k m) B a' c := by
        refine ⟨fun b n => ?_, fun n => ?_⟩
        · rw [h_apply, h_apply, B.lact_ract, gr_r, gr_r, sub_mul, mul_assoc]
        · rw [h_apply, h_apply, R2]
          have := R1 n
          have e2 : gr (B.lact a' n) = c * gr n + f (tmul (M := P) (N := N) (r * sa) n) -
              gr (B.lact sa n) := by rw [← this]; ring
          rw [e2]
          ring
      obtain ⟨σ, hσ, hc⟩ := ih a' c h hmem hh
      exact ⟨σ, Or.inl hσ, hc⟩

/-! ### Existence -/

lemma ισ_of_mem {s : Fin (m - 1)} (τ : Equiv.Perm (Fin m)) (u : Rinv k m {s}) :
    ισ k m (τ * simpleSwap m s) (Rinv.incl (Set.empty_subset {s}) u) =
      ισ k m τ (Rinv.incl (Set.empty_subset {s}) u) := by
  rw [ισ_apply, ισ_apply, Equiv.Perm.coe_mul, ← rename_rename]
  congr 2
  exact Rinv.coe_mem u s (Set.mem_singleton s)

/-- **Existence**: the functional `ψ(r_0 ⊗ ⋯ ⊗ r_r) = ∏_i (s_r ⋯ s_{i+1})(r_i)` on `BS(l)`. -/
theorem exists_eig_classicalBS (l : List (Fin (m - 1))) :
    ∃ (ψ : (classicalBSList k m l : GrBimod (RR k m) (RR k m)) →ₗ[k] QF k m)
      (e : (classicalBSList k m l : GrBimod (RR k m) (RR k m))),
      (∀ b x, ψ ((classicalBSList k m l : GrBimod (RR k m) (RR k m)).ract b x) =
        ψ x * ιQ k m b) ∧
      (∀ a' x, ψ ((classicalBSList k m l : GrBimod (RR k m) (RR k m)).lact a' x) =
        ισ k m (twist l) a' * ψ x) ∧ ψ e = 1 := by
  induction l with
  | nil =>
    refine ⟨(ιQ k m).toLinearMap, (1 : RR k m), fun b (x : RR k m) => ?_,
      fun a' (x : RR k m) => ?_, ?_⟩
    · show ιQ k m (b * x) = ιQ k m x * ιQ k m b
      rw [map_mul, mul_comm]
    · show ιQ k m (a' * x) = ισ k m 1 a' * ιQ k m x
      rw [map_mul, ισ_one]
    · show ιQ k m 1 = 1
      exact map_one _
  | cons s l ih =>
    obtain ⟨ψ, e, h1, h2, h3⟩ := ih
    let P : GrBimod (RR k m) (Rinv k m {s}) :=
      ofAlgHoms (GrAlg.Hom.id (RR k m)) (Rinv.incl (Set.empty_subset {s}))
    let B : GrBimod (RR k m) (RR k m) := classicalBSList k m l
    let N : GrBimod (Rinv k m {s}) (RR k m) :=
      restrict (Rinv.incl (Set.empty_subset {s})) (GrAlg.Hom.id (RR k m)) B
    let σ := twist l * simpleSwap m s
    have h1' : ∀ b x, ψ (B.ract b x) = ψ x * ιQ k m b := h1
    have h2' : ∀ a' x, ψ (B.lact a' x) = ισ k m (twist l) a' * ψ x := h2
    let Frr : RR k m →ₗ[k] B →ₗ[k] QF k m := LinearMap.mk₂ k
      (fun (x : RR k m) (n : B) => ισ k m σ x * ψ n)
      (fun x y n => by simp only [map_add, add_mul])
      (fun c x n => by simp only [map_smul, smul_mul_assoc])
      (fun x n n' => by simp only [map_add, mul_add])
      (fun c x n => by simp only [map_smul, mul_smul_comm])
    let F : P →ₗ[k] N →ₗ[k] QF k m := Frr
    have hF : ∀ (b : Rinv k m {s}) (x : P) (n : N), F (P.ract b x) n = F x (N.lact b n) := by
      intro b x n
      obtain ⟨x, rfl⟩ : ∃ x' : RR k m, x' = x := ⟨x, rfl⟩
      obtain ⟨n, rfl⟩ : ∃ n' : B, n' = n := ⟨n, rfl⟩
      show ισ k m σ (Rinv.incl (Set.empty_subset {s}) b * x) * ψ n =
        ισ k m σ x * ψ (B.lact (Rinv.incl (Set.empty_subset {s}) b) n)
      rw [h2', map_mul, ισ_of_mem]
      ring
    let ψ' : tensor P N →ₗ[k] QF k m := lift F hF
    have hr : ∀ (b : RR k m) (y : tensor P N), ψ' ((tensor P N).ract b y) = ψ' y * ιQ k m b := by
      intro b y
      induction y using tensor_induction with
      | tmul x n =>
        obtain ⟨x, rfl⟩ : ∃ x' : RR k m, x' = x := ⟨x, rfl⟩
        have e1 : ψ' ((tensor P N).ract b (tmul (M := P) (N := N) x n)) =
            ισ k m σ x * ψ (B.ract b n) := rfl
        have e2 : ψ' (tmul (M := P) (N := N) x n) = ισ k m σ x * ψ n := rfl
        rw [e1, e2, h1' b n, mul_assoc]
      | add x y hx hy => simp only [map_add, hx, hy, add_mul]
      | zero => simp
    have hl : ∀ (a' : RR k m) (y : tensor P N),
        ψ' ((tensor P N).lact a' y) = ισ k m σ a' * ψ' y := by
      intro a' y
      induction y using tensor_induction with
      | tmul x n =>
        obtain ⟨x, rfl⟩ : ∃ x' : RR k m, x' = x := ⟨x, rfl⟩
        have e1 : ψ' ((tensor P N).lact a' (tmul (M := P) (N := N) x n)) =
            ισ k m σ (a' * x) * ψ n := rfl
        have e2 : ψ' (tmul (M := P) (N := N) x n) = ισ k m σ x * ψ n := rfl
        rw [e1, e2, map_mul, mul_assoc]
      | add x y hx hy => simp only [map_add, hx, hy, mul_add]
      | zero => simp
    have he : ψ' (tmul (M := P) (N := N) (1 : RR k m) e) = 1 := by
      have e2 : ψ' (tmul (M := P) (N := N) (1 : RR k m) e) = ισ k m σ 1 * ψ e := rfl
      rw [e2, map_one, one_mul, h3]
    exact ⟨ψ', tmul (M := P) (N := N) (1 : RR k m) e, hr, hl, he⟩

/-! ### Restriction to `R^J` -/

variable {J : Set (Fin (m - 1))}

lemma step_ract_one (a : Rinv k m J) :
    (stepBimod k m J ∅).ract (Rinv.incl (Set.empty_subset J) a) (1 : Rinv k m (J ∩ ∅)) =
      (stepBimod k m J ∅).lact a (1 : Rinv k m (J ∩ ∅)) := by
  show (Rinv.incl Set.inter_subset_right (Rinv.incl (Set.empty_subset J) a) * 1 :
    Rinv k m (J ∩ ∅)) = Rinv.incl Set.inter_subset_left a * 1
  exact Rinv.ext (by simp)

lemma step_ract_one' (x : Rinv k m (J ∩ ∅)) :
    (stepBimod k m J ∅).ract (Rinv.incl (Set.empty_subset (J ∩ ∅)) x)
      (1 : Rinv k m (J ∩ ∅)) = x := by
  show (Rinv.incl Set.inter_subset_right (Rinv.incl (Set.empty_subset (J ∩ ∅)) x) * 1 :
    Rinv k m (J ∩ ∅)) = x
  exact Rinv.ext (by simp)

/-- **Vanishing** on `res_J BS(l) = R^{J ∩ ∅} ⊗_R BS(l)`. -/
theorem eig_res_root (l : List (Fin (m - 1))) (a : Rinv k m J) (c : QF k m)
    (f : (stepBimod k m J ∅ ≫ classicalBSList k m l : GrBimod (Rinv k m J) (RR k m)) →ₗ[k]
      QF k m)
    (hf : f ∈ eigDual (ιQ k m)
      (stepBimod k m J ∅ ≫ classicalBSList k m l : GrBimod (Rinv k m J) (RR k m)) a c)
    (hne : f ≠ 0) : ∃ σ ∈ subProds l, c = ισ k m σ (Rinv.incl (Set.empty_subset J) a) := by
  let B : GrBimod (RR k m) (RR k m) := classicalBSList k m l
  let f' : tensor (stepBimod k m J ∅) B →ₗ[k] QF k m := f
  have hf1 : ∀ (b : RR k m) (x : tensor (stepBimod k m J ∅) B),
      f' ((tensor (stepBimod k m J ∅) B).ract b x) = f' x * ιQ k m b := hf.1
  have hf2 : ∀ x : tensor (stepBimod k m J ∅) B,
      f' ((tensor (stepBimod k m J ∅) B).lact a x) = c * f' x := hf.2
  let g : B →ₗ[k] QF k m := f' ∘ₗ tmulₗ (stepBimod k m J ∅) B (1 : Rinv k m (J ∩ ∅))
  have g_apply : ∀ n, g n =
      f' (tmul (M := stepBimod k m J ∅) (N := B) (1 : Rinv k m (J ∩ ∅)) n) := fun _ => rfl
  refine eig_classicalBS_root l _ c g ⟨fun b n => ?_, fun n => ?_⟩ ?_
  · rw [g_apply, g_apply, ← hf1]
    rfl
  · have e1 : tmul (M := stepBimod k m J ∅) (N := B) (1 : Rinv k m (J ∩ ∅))
        (B.lact (Rinv.incl (Set.empty_subset J) a) n) =
        (tensor (stepBimod k m J ∅) B).lact a
          (tmul (M := stepBimod k m J ∅) (N := B) (1 : Rinv k m (J ∩ ∅)) n) := by
      have := tmul_ract (M := stepBimod k m J ∅) (N := B) (Rinv.incl (Set.empty_subset J) a)
        (1 : Rinv k m (J ∩ ∅)) n
      rw [step_ract_one] at this
      exact this.symm
    rw [g_apply, g_apply, e1, hf2]
  · intro hg
    apply hne
    have : f' = 0 := tensor_ext fun x n => by
      have e : tmul (M := stepBimod k m J ∅) (N := B) x n =
          tmul (M := stepBimod k m J ∅) (N := B) (1 : Rinv k m (J ∩ ∅))
            (B.lact (Rinv.incl (Set.empty_subset (J ∩ ∅)) x) n) := by
        have := tmul_ract (M := stepBimod k m J ∅) (N := B)
          (Rinv.incl (Set.empty_subset (J ∩ ∅)) x) (1 : Rinv k m (J ∩ ∅)) n
        rw [step_ract_one' x] at this
        exact this
      rw [e, ← g_apply, hg]
      rfl
    exact this

/-- **Existence** on `res_J BS(l)`: a nonzero eigen-functional with eigenvalue
`ι(twist l (a))`. -/
theorem exists_eig_res (l : List (Fin (m - 1))) (a : Rinv k m J) :
    ∃ f ∈ eigDual (ιQ k m)
      (stepBimod k m J ∅ ≫ classicalBSList k m l : GrBimod (Rinv k m J) (RR k m)) a
      (ισ k m (twist l) (Rinv.incl (Set.empty_subset J) a)), f ≠ 0 := by
  obtain ⟨ψ, e, h1, h2, h3⟩ := exists_eig_classicalBS (k := k) l
  let B : GrBimod (RR k m) (RR k m) := classicalBSList k m l
  let toRR := Rinv.incl (k := k) (Set.empty_subset (J ∩ ∅))
  have h1' : ∀ b x, ψ (B.ract b x) = ψ x * ιQ k m b := h1
  have h2' : ∀ a' x, ψ (B.lact a' x) = ισ k m (twist l) a' * ψ x := h2
  have h3' : ψ (e : B) = 1 := h3
  let Frr : Rinv k m (J ∩ ∅) →ₗ[k] B →ₗ[k] QF k m := LinearMap.mk₂ k
    (fun (x : Rinv k m (J ∩ ∅)) (n : B) => ψ (B.lact (toRR x) n))
    (fun x y n => by simp only [map_add, LinearMap.add_apply])
    (fun c x n => by simp only [map_smul, LinearMap.smul_apply])
    (fun x n n' => by simp only [map_add])
    (fun c x n => by simp only [map_smul])
  let F : stepBimod k m J ∅ →ₗ[k] B →ₗ[k] QF k m := Frr
  have hF : ∀ (b : RR k m) (x : stepBimod k m J ∅) (n : B),
      F ((stepBimod k m J ∅).ract b x) n = F x (B.lact b n) := by
    intro b x n
    obtain ⟨x, rfl⟩ : ∃ x' : Rinv k m (J ∩ ∅), x' = x := ⟨x, rfl⟩
    show ψ (B.lact (toRR (Rinv.incl Set.inter_subset_right b * x)) n) =
      ψ (B.lact (toRR x) (B.lact b n))
    have : toRR (Rinv.incl Set.inter_subset_right b * x) = toRR x * b :=
      Rinv.ext (by simp [toRR, mul_comm])
    rw [this, map_mul, mul_apply_eq_comp]
  let f : tensor (stepBimod k m J ∅) B →ₗ[k] QF k m := lift F hF
  have hr : ∀ (b : RR k m) (y : tensor (stepBimod k m J ∅) B),
      f ((tensor (stepBimod k m J ∅) B).ract b y) = f y * ιQ k m b := by
    intro b y
    induction y using tensor_induction with
    | tmul x n =>
      show ψ (B.lact (toRR x) (B.ract b n)) = ψ (B.lact (toRR x) n) * ιQ k m b
      rw [B.lact_ract, h1' b]
    | add x y hx hy => simp only [map_add, hx, hy, add_mul]
    | zero => simp
  have hl : ∀ y : tensor (stepBimod k m J ∅) B, f ((tensor (stepBimod k m J ∅) B).lact a y) =
      ισ k m (twist l) (Rinv.incl (Set.empty_subset J) a) * f y := by
    intro y
    induction y using tensor_induction with
    | tmul x n =>
      obtain ⟨x, rfl⟩ : ∃ x' : Rinv k m (J ∩ ∅), x' = x := ⟨x, rfl⟩
      show ψ (B.lact (toRR (Rinv.incl Set.inter_subset_left a * x)) n) =
        ισ k m (twist l) (Rinv.incl (Set.empty_subset J) a) * ψ (B.lact (toRR x) n)
      have : toRR (Rinv.incl Set.inter_subset_left a * x) =
          Rinv.incl (Set.empty_subset J) a * toRR x := Rinv.ext (by simp [toRR])
      rw [this, map_mul, mul_apply_eq_comp, h2']
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | zero => simp
  refine ⟨f, ⟨hr, hl⟩, fun hf => ?_⟩
  have := congrArg (fun φ : tensor (stepBimod k m J ∅) B →ₗ[k] QF k m =>
    φ (tmul (M := stepBimod k m J ∅) (N := B) (1 : Rinv k m (J ∩ ∅)) e)) hf
  change ψ (B.lact (toRR 1) e) = 0 at this
  rw [map_one, map_one, one_apply_eq_self, h3'] at this
  exact one_ne_zero this

end Vmn

end CatSW

import CategoricalSchurWeyl

/-!
Sanity checks for the external hypothesis of Section 7 (`AbeCat`) and for eq. (7.1).
Compile with `lake env lean test/audit/AbeCatSanity.lean`.
-/

open CatSW CatSW.Vmn LaurentPolynomial

universe u

/-- `AbeCat k m` unfolded: an `𝒜`-algebra isomorphism `[𝓑_m] ≃ H` sending `[B_s{1}]` to
`\underline H_s`, and nothing else. -/
example (k : Type u) [CommRing k] (m : ℕ) :
    AbeCat k m ↔ ∃ ch : KB k m ≃ₐ[LA] HA m, ∀ j : Fin (m - 1),
      ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m) :=
  ⟨fun ⟨d⟩ => ⟨d.ch, d.ch_Bs⟩, fun ⟨ch, h⟩ => ⟨⟨ch, h⟩⟩⟩

/-- Eq. (7.1) for an arbitrary `ch` as above (no other hypothesis; `k` a field). -/
example (k : Type u) [Field k] (m : ℕ) (ch : KB k m ≃ₐ[LA] HA m)
    (h : ∀ j : Fin (m - 1),
      ch (K0.mkGr (HomGrading.HasShift.shift (Bs k m j) 1)) = (SW.Hecke.Hbar j : HA m))
    (J : Set (Fin (m - 1))) :
    ch (K0.mkGr (RJR k m J)) = (T (-lenJ J) : LA) • (SW.HJ SW.vT J : HA m) :=
  Main.eq_factA ⟨ch, h⟩ J

/-- The former hypothesis (with eq. (7.1) as a second clause) follows. -/
example (k : Type u) [Field k] (m : ℕ) (h : AbeCat k m) : AbeFull k m :=
  (Main.abeFull_iff_abeCat k m).2 h

#check @Main.lemma_7_4
#check @Main.theorem_7_5
#check @Main.theorem_7_7
#print axioms Main.eq_factA
#print axioms Main.theorem_7_7

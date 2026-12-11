/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import Mathlib.CategoryTheory.EqToHom

/-!
# A simproc removing identities and `eqToHom`s up to definitional equality

Auxiliary to `TwoKM/LiftBicat*.lean`.  When 1-morphisms of a bicategory are computed by recursion
on words, the same 1-morphism can appear in two syntactically different (but definitionally equal)
forms, so that the simp lemmas `Category.id_comp`, `Category.comp_id`, `eqToHom_refl` do not
fire.  The simproc `idCompDefeq` rewrites `f ≫ g` to `g` (resp. `f`) when `f` (resp. `g`) is an
identity or an `eqToHom` whose source and target are definitionally equal (checked at default
transparency).  It only produces proofs by the lemmas below (no new axioms).
-/

@[expose] public section

namespace CatSW.LiftBicatSimp

open CategoryTheory

universe v u

lemma eqToHom_comp_self {C : Type u} [Category.{v} C] {X Z : C} (p : X = X) (g : X ⟶ Z) :
    eqToHom p ≫ g = g := by simp

lemma comp_eqToHom_self {C : Type u} [Category.{v} C] {X Z : C} (g : X ⟶ Z) (p : Z = Z) :
    g ≫ eqToHom p = g := by simp

lemma eqToHom_self {C : Type u} [Category.{v} C] {X : C} (p : X = X) : eqToHom p = 𝟙 X := by simp

end CatSW.LiftBicatSimp

public meta section

open Lean Meta CategoryTheory

namespace CatSW.LiftBicatSimp

/-- Is `e` an identity or an `eqToHom` with definitionally equal endpoints?  Returns the
object. -/
def trivialEnd? (e : Expr) : MetaM (Option (Expr × Bool)) := do
  match_expr e with
  | CategoryStruct.id _ _ X => return some (X, false)
  | eqToHom _ _ X Y _ =>
      if ← withTransparency .default (withNewMCtxDepth (isDefEq X Y)) then return some (X, true)
      else return none
  | _ => return none

/-- The simproc: see the module docstring. -/
def idCompDefeqProc : Simp.Simproc := fun e => try do
  let_expr CategoryStruct.comp C _ x y z f g := e | return .continue
  if let some (_, isEq) ← trivialEnd? f then
    let pf ← withTransparency .default <|
      if isEq then
        mkAppOptM ``eqToHom_comp_self #[C, none, x, z, (f.getArg! 4), g]
      else mkAppOptM ``Category.id_comp #[C, none, x, z, g]
    return .visit { expr := g, proof? := some pf }
  if let some (_, isEq) ← trivialEnd? g then
    let pf ← withTransparency .default <|
      if isEq then
        mkAppOptM ``comp_eqToHom_self #[C, none, x, y, f, (g.getArg! 4)]
      else mkAppOptM ``Category.comp_id #[C, none, x, y, f]
    return .visit { expr := f, proof? := some pf }
  return .continue
  catch _ => return .continue

/-- `eqToHom p ↦ 𝟙 _` when the endpoints are definitionally equal. -/
def eqToHomDefeqProc : Simp.Simproc := fun e => try do
  let_expr eqToHom C _ X Y p := e | return .continue
  if ← withTransparency .default (withNewMCtxDepth (isDefEq X Y)) then
    let pf ← withTransparency .default (mkAppOptM ``eqToHom_self #[C, none, X, p])
    let rhs ← mkAppOptM ``CategoryStruct.id #[C, none, X]
    return .visit { expr := rhs, proof? := some pf }
  else return .continue
  catch _ => return .continue

/-- Replace the proof `p` in `eqToHom p` by `@id (X = Y) p`, so that its inferred type is
syntactically the equation between the (possibly normalized) implicit arguments `X`, `Y`.  This is
a definitional change; it lets the simp lemmas about `eqToHom` unify. -/
def eqToHomProofProc : Simp.DSimproc := fun e => do
  let_expr eqToHom C _ X Y p := e | return .continue
  let ty ← inferType p
  let want ← mkEq X Y
  if ty == want then return .continue
  if ty.isAppOfArity ``Eq 3 && (ty.getArg! 1) == X && (ty.getArg! 2) == Y then return .continue
  let p' := mkApp2 (.const ``id [.zero]) want p
  return .visit (mkAppN (e.getAppFn) #[C, e.getArg! 1, X, Y, p'])

dsimproc_decl eqToHomProof (eqToHom _) := eqToHomProofProc

/-- Generic version: in an application `f a₁ … aₙ`, replace every proof argument `aᵢ` whose
inferred type is not syntactically the (instantiated) binder type `Tᵢ` by `@id Tᵢ aᵢ`
(a definitional change). -/
def proofNormProc : Simp.DSimproc := fun e => do
  let f := e.getAppFn
  let args := e.getAppArgs
  let mut ty ← inferType f
  let mut changed := false
  let mut newArgs : Array Expr := #[]
  for arg in args do
    ty ← whnf ty
    match ty with
    | .forallE _ bty body _ =>
        let bty' := bty
        let mut arg' := arg
        if ← isProp bty' then
          let aty ← inferType arg
          if aty != bty' then
            arg' := mkApp2 (.const ``id [.zero]) bty' arg
            changed := true
        newArgs := newArgs.push arg'
        ty := body.instantiate1 arg
    | _ => return .continue
  if changed then return .visit (mkAppN f newArgs) else return .continue

simproc_decl idCompDefeq (CategoryStruct.comp (self := _) _ _) := idCompDefeqProc

simproc_decl eqToHomDefeq (eqToHom _) := eqToHomDefeqProc

end CatSW.LiftBicatSimp

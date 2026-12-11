/-
Copyright (c) 2026. Released under Apache 2.0 license.
Formalization of: J. C. Arias, N. Libedinsky, "A categorical Schur–Weyl duality".
-/
module

public import CategoricalSchurWeyl.TwoKM.LiftBicat

/-!
# Normalization of proof arguments (auxiliary to `TwoKM/LiftBicat*.lean`)

`dsimp` procedures (definitional, no new axioms) that rewrite the proof arguments of the
generators of `CatSW.TwoKM.KLData` and of `interp` to terms whose inferred type is syntactically
the expected one (`CatSW.LiftBicatSimp.proofNormProc`), so that simp lemmas unify at reducible
transparency.
-/

public meta section

open Lean Meta

namespace CatSW.TwoKM.KLData

open CatSW.LiftBicatSimp

dsimproc_decl normWordHom (wordHom _ _ _ _ _) := proofNormProc
dsimproc_decl normIdOfEq (idOfEq _ _) := proofNormProc
dsimproc_decl normE (E _ _ _ _ _) := proofNormProc
dsimproc_decl normF (F _ _ _ _ _) := proofNormProc
dsimproc_decl normX (x _ _ _) := proofNormProc
dsimproc_decl normτ (τ _ _ _ _ _ _ _) := proofNormProc
dsimproc_decl normη (η _ _ _ _) := proofNormProc
dsimproc_decl normε (ε _ _ _ _) := proofNormProc
dsimproc_decl normσInv (σInv _ _ _ _ _ _ _ _) := proofNormProc
dsimproc_decl normρInv (ρInv _ _ _ _ _ _) := proofNormProc
dsimproc_decl normρInvPos (ρInvPos _ _ _ _ _ _) := proofNormProc
dsimproc_decl normρInvNeg (ρInvNeg _ _ _ _ _ _) := proofNormProc
dsimproc_decl normInterp (interp _ _ _ _ _ _ _ _) := proofNormProc

end CatSW.TwoKM.KLData

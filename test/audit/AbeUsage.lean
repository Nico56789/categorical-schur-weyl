import CategoricalSchurWeyl

/-!
Where is Abe's theorem used?

Abe's categorification theorem is not an axiom of this project: it is the hypothesis
`CatSW.Vmn.AbeCat k m` (or its equivalent forms) of the theorems that need it.  A theorem can
therefore only use it if the hypothesis appears in its statement.  This file lists the
declarations of the table of contents `CatSW.Main` whose statement mentions one of the forms of
the hypothesis.  Compile with `lake env lean test/audit/AbeUsage.lean`; the expected output is
`docs/verification/abe_usage.txt`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let abe : List Name :=
    [`CatSW.Vmn.AbeCat, `CatSW.Vmn.AbeCatData, `CatSW.Vmn.AbeCatOrdinary,
     `CatSW.Vmn.AbeCatDataOrdinary, `CatSW.Vmn.AbeHyp, `CatSW.Vmn.AbeFull, `CatSW.Vmn.AbeData,
     `CatSW.Vmn.AbeFullOrdinary, `CatSW.Vmn.AbeDataOrdinary]
  for a in abe do
    unless env.contains a do throwError "unknown constant {a}"
  let mentions (e : Expr) : Bool := e.getUsedConstants.any fun c => abe.contains c
  let mut inType : Array String := #[]
  let mut isDef : Array String := #[]
  for (c, info) in env.constants.toList do
    if (`CatSW.Main).isPrefixOf c && !c.isInternal then
      if mentions info.type then
        inType := inType.push c.toString
      else if (info.value?.map mentions).getD false then
        isDef := isDef.push c.toString
  logInfo m!"declarations of CatSW.Main whose statement mentions Abe's hypothesis:\n{"\n".intercalate (inType.qsort (· < ·)).toList}"
  logInfo m!"declarations of CatSW.Main that only abbreviate a form of the hypothesis:\n{"\n".intercalate (isDef.qsort (· < ·)).toList}"

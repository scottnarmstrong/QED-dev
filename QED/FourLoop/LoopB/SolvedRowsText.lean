/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedText
public meta import QED.FourLoop.LoopB.SolvedText

/-!
# The rows of a verified solution, from several texts

* `solved_rows_of Q Y K t₁ t₂ …`: the list `Q : List SRow` as in `solved_rows`, where the text is
  given by definitions `tᵢ : String` one after the other, cut between two words. It is for rows
  which are too long for one file.

Nothing has to be trusted here: the tests of the rows compare the data.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text.Solved

open Lean Elab Command
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage

/-- See the head of the file. -/
elab "solved_rows_of " Q:ident y:ident K:num ts:(ppSpace ident)* : command => liftCoreM do
  let Q := (← getCurrNamespace) ++ Q.getId
  let Y ← realizeGlobalConstNoOverload y
  let ys ← readLay Y
  let ts ← ts.toList.mapM fun n => do textOf (← realizeGlobalConstNoOverload n)
  let mut l : List Expr := []
  for e in entriesText ts do
    let #[a, u, r] := e | throwErrorAt y "a row has {e.size} groups"
    if a.size < 4 then throwErrorAt y "a row is too short"
    let i := a[0]!.toNat!
    let _ ← layTerm (mkConst Y) ys r
    l := (← defE (Q ++ .mkSimple s!"r{i}") (mkConst ``SRow) (mkAppN (mkConst ``SRow.mk)
      #[← formTerm (a.extract 4 a.size), polTerm (polyOf a[1]!), polTerm (polyOf a[2]!),
        ← multTerm u, natE (K.getNat + i), polTerm (polyOf a[3]!), ← formTerm r])) :: l
  addDef Q (mkApp (mkConst ``List [.zero]) (mkConst ``SRow)) (listE (mkConst ``SRow) l.reverse)
  logInfo m!"{l.length} rows"

end QED.FourLoop.LoopB.NumberB.Text.Solved

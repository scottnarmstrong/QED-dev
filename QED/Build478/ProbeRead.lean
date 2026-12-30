/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Fast
public meta import QED.Build478.Make
public import QED.FourLoop.GroupV.Rows.StoredText

/-!
# Reading data for a timing experiment

The matrix is a list of selected columns. The artificial integer rows have the shape of a previous
block and repeat its pattern of zeros.
-/

public meta section

namespace QED.FourLoop.GroupV.LegsB

open Lean Elab Command
open QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text
open QED.FourLoop.GroupV.Rows.Text

/-- Read columns with line breaks inside large numbers. -/
elab "sample_cols " out:ident s:str : command => do
  let t := Syntax.mkStrLit (s.getString.replace "\n" "")
  elabCommand (← `(stored_columns $out:ident $t:str))

/-- Synthetic polynomial rows for timings. A common positive offset denotes a zero entry. -/
elab "sample_values " out:ident src:ident start:num stop:num rows:num w:num t:num D:num
    sh:str : command => liftCoreM do
  let fn := mkConst ``Vals
  let mut shape := []
  for str in ← readWords sh.getString do
    let [a, b] := str.splitOn "," | throwError "expected pairs"
    shape := shape ++ List.replicate (← readNat b) (← readNat a)
  let n := rows.getNat
  for j in [start.getNat:stop.getNat] do
    let some val := (← getConstInfo (src.getId ++ .mkSimple s!"u{j % n}")).value?
      | throwError "no definition"
    let name := (← getCurrNamespace) ++ out.getId ++ .mkSimple s!"p{j}"
    let v ← proposed val w.getNat t.getNat shape
    let a := v.getAppArgs
    let y := a[5]!
    let q := mkRawNatLit (D.getNat + 1)
    let e := mkAppN (mkConst ``Fn.mk) #[a[0]!, a[1]!, q, a[3]!, a[4]!, y]
    addDef name fn e

end QED.FourLoop.GroupV.LegsB

end

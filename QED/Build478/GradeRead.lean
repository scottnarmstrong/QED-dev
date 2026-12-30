/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.Build478.Raise
public meta import QED.Build478.PointRead

/-!
# Reading compact ordinary multipliers and integer grades

The binary input stores only the narrow words. The proposed wide values and slopes
are checked against these words separately.
-/

public meta section

namespace QED.FourLoop.GroupV.LegsGraded

open Lean Elab Command QED.FourLoop.Passage.Leg QED.FourLoop.Passage.Leg.Text
open QED.FourLoop.GroupV.Rows.Text QED.FourLoop.GroupV.LegsB

/-- Read a range of narrow words and propose the corresponding wide values and slopes. -/
elab "grade_words " out:ident path:str first:num stop:num v:num m:num w:num d:num : command =>
    liftCoreM do
  let name := (← getCurrNamespace) ++ out.getId
  let data ← IO.FS.readBinFile path.getString
  let count := (v.getNat * m.getNat + 63) / 64
  unless count > 0 && stop.getNat * count * 8 ≤ data.size do
    throwError "invalid range of multipliers"
  let nat := mkConst ``Nat
  let fn := mkApp (mkConst ``Fn) nat
  for i in [first.getNat:stop.getNat] do
    let x := LegsA.Reader.fromLimbs data (8 * count * i) count
    unless x < 2 ^ (v.getNat * m.getNat) do throwError "excess high bits"
    let f := mkAppN (mkConst ``Fn.mk) #[nat, mkRawNatLit 0, mkRawNatLit (d.getNat + 1),
      listExpr nat [], mkRawNatLit 1, mkRawNatLit x]
    addDef (name ++ .mkSimple s!"u{i}") fn f
    let t ← proposed f w.getNat 1 (List.replicate m.getNat v.getNat)
    addDef (name ++ .mkSimple s!"p{i}") (mkConst ``Vals) t

/-- Read the given number of unsigned entries into a balanced tree. -/
elab "grade_table " out:ident n:num data:str : command => liftCoreM do
  let ns := (← getCurrNamespace) ++ out.getId
  let mut a := #[]
  for s in ← readWords (data.getString.replace "\n" "") do
    a := a.push (mkRawNatLit (← readNat s))
  unless a.size == n.getNat && a.size > 0 do throwError "incorrect table length"
  let nat := mkConst ``Nat
  addDef ns (mkApp (mkConst ``ITree) nat) (treeE nat a 0 a.size)

end QED.FourLoop.GroupV.LegsGraded

end

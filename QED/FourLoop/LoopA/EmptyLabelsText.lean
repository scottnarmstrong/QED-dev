/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.EmptyLabels
public import QED.FourLoop.LoopA.ConvText
public meta import QED.FourLoop.LoopA.ConvText

/-!
# Lists of labels whose numerators leave no term, from a text

`mass_conv_empty Z "…"`: the list `Z` of the labels in the text, written in hexadecimal digits, and
the theorem `Z_all : EmptyAll Z`. The kernel tests every label with the stored list of its
numerators.
-/

public meta section

namespace QED.FourLoop.LoopA.Families.Text

open Lean Elab Command
open QED.FourLoop.LoopB QED.FourLoop.LoopB.ConvText
open QED.FourLoop.LoopA.Families

/-- `mass_conv_empty Z "…"`, see the head of the file. -/
elab "mass_conv_empty " nm:ident s:str : command => do
  let nm := (← getCurrNamespace) ++ nm.getId
  let ws := ((s.getString.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter
    fun w => w != ""
  let mut l : List Nat := []
  let mut h := mkConst ``EmptyAll.nil
  for w in ws.reverse do
    let some κ := label? w | throwError "{w} is not a number"
    let k := κ / 16 ^ 14
    let z := QED.DimReg.GaussCert.numsL 14 κ
    let c := listName k z
    unless (← getEnv).contains c do
      throwError "there is no list {c} for the family {k} and the numerators {z}"
    let p := ((prob.posL 14 κ).map fun i => 2 ^ i).sum
    let t := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let e := mkAppN (mkConst ``convLab_of_empty) #[mkRawNatLit k, natsE z, mkConst c,
      mkConst (c.appendAfter "_ok"), mkRawNatLit p, mkRawNatLit κ, t]
    h := mkAppN (mkConst ``EmptyAll.cons) #[mkRawNatLit κ, natsE l, e, h]
    l := κ :: l
  liftCoreM do
    addV nm (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (natsE l)
    addDecl (.thmDecl
      { name := nm.appendAfter "_all", levelParams := [],
        type := mkApp (mkConst ``EmptyAll) (mkConst nm), value := h })
  logInfo m!"{ws.length} labels without a term"

end QED.FourLoop.LoopA.Families.Text

end

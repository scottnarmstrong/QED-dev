/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Lean.Elab.Command
public meta import Lean.Elab.Command

/-!
# A reader for stored targets

`target_rows B "…"` defines `B : List ℕ`, the numbers in the text, separated by spaces or line
breaks. A number has at most 1366 characters from `0` to `o`; these are the 64 digits in base 64,
the lowest digit first. Any other character, a longer number or an empty text is an error. All that
is used about `B` is proved by kernel tests of the numbers, not of the text.
-/

public meta section

open Lean Elab Command

namespace QED.FourLoop.GroupV.TargetText

/-- The number of a number. -/
def number (w : String) : CoreM Nat := do
  let a := w.toUTF8
  if a.size = 0 || 1366 < a.size then throwError "a number of the text has {a.size} characters"
  let mut x := 0
  for i in [0:a.size] do
    let c := (a.get! (a.size - 1 - i)).toNat
    unless 48 ≤ c && c < 112 do throwError "no digit: character {a.size - i} of a number"
    x := x * 64 + (c - 48)
  return x

/-- `target_rows B "…"`: the list `B` of the numbers in the text, see the head of the file. -/
elab "target_rows " n:ident s:str : command => liftCoreM do
  let ls := (((s.getString.split Char.isWhitespace).toList.map (·.toString)).filter
    (· != "")).reverse
  if ls.isEmpty then throwError "no text"
  let ty := mkConst ``Nat
  let mut v := mkApp (mkConst ``List.nil [.zero]) ty
  for l in ls do
    v := mkApp3 (mkConst ``List.cons [.zero]) ty (mkRawNatLit (← number l)) v
  let name := (← getCurrNamespace) ++ n.getId
  addDecl (.defnDecl {
    name := name
    levelParams := []
    type := mkApp (mkConst ``List [.zero]) ty
    value := v
    hints := .abbrev
    safety := .safe }) (forceExpose := true)

end QED.FourLoop.GroupV.TargetText

end

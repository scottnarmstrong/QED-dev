/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Lean.Elab.Command
public meta import Lean.Elab.Command

/-!
# A reader for lists of labels

`label_list A "…"` defines `A : List (ℕ × List ℤ)`. The text has one word for each entry, separated
by spaces or line breaks: a number, a colon, and integers with commas between them, all decimal, as
in `28823037615171174:4,-2`; as in Lean, `_` may stand between digits. Anything else is an error.
The definition is the same as with the list written in Lean, only its numbers need no search for
instances. All that is used about `A` is proved by kernel tests of the numbers, not of the text.
-/

public meta section

open Lean Elab Command

namespace QED.FourLoop.GroupV.ListText

/-- An integer as a term. -/
def integer (w : String) : CoreM Expr := do
  let some a := w.toInt? | throwError "no integer: {w}"
  return match a with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- `label_list A "…"`: the list `A` in the text, see the head of the file. -/
elab doc:(docComment)? "label_list " n:ident s:str : command => liftCoreM do
  let nat := mkConst ``Nat
  let int := mkConst ``Int
  let ints := mkApp (mkConst ``List [.zero]) int
  let entry := mkApp2 (mkConst ``Prod [.zero, .zero]) nat ints
  let mut v := mkApp (mkConst ``List.nil [.zero]) entry
  let words := ((s.getString.split Char.isWhitespace).toList.map (·.toString)).filter (· != "")
  for w in words.reverse do
    let [y, p] := w.splitOn ":" | throwError "no entry: {w}"
    let some y := y.toNat? | throwError "no number: {y}"
    let mut c := mkApp (mkConst ``List.nil [.zero]) int
    for a in (p.splitOn ",").reverse do
      c := mkApp3 (mkConst ``List.cons [.zero]) int (← integer a) c
    v := mkApp3 (mkConst ``List.cons [.zero]) entry
      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) nat ints (mkRawNatLit y) c) v
  let name := (← getCurrNamespace) ++ n.getId
  addDecl (.defnDecl {
    name := name
    levelParams := []
    type := mkApp (mkConst ``List [.zero]) entry
    value := v
    hints := .abbrev
    safety := .safe }) (forceExpose := true)
  if let some d := doc then addDocStringCore name (← getDocStringText d)

end QED.FourLoop.GroupV.ListText

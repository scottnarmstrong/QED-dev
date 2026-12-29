/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# Long numbers from a text

The command `path_numbers "name x  name x  …"` defines natural numbers. Each `x` is the list of its
pieces of 1000 bits, the lowest first, separated by commas, as in `SectorText.lean`. The definitions
go through the kernel with `addDecl`. Nothing has to be trusted here: a theorem about such a number
says what it is.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- See the head of the file. -/
elab "path_numbers " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  for l in entries s.getString do
    let [n, x] := l.splitOn " " | throwError "not a name and a number: {(l.take 80).toString}"
    addDef (ns ++ .mkSimple n) (mkConst ``Nat) (← big x)

end QED.FourLoop.GroupV.Path.Text

end

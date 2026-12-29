/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# A list of long numbers from a text

The term `long_numbers% "…"` is a list of natural numbers. They are separated by spaces or line
breaks, and each number is a list of pieces of 1000 bits, the lowest first, separated by commas.
Lean reads such a text much faster than one numeral with some hundred thousand digits.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Term

/-- See the head of the file. -/
elab "long_numbers% " s:str : term => do
  let words := (s.getString.splitOn "\n").flatMap (·.splitOn " ") |>.filter (!·.isEmpty)
  return listOf (mkConst ``Nat) (← words.toArray.mapM fun w => big w)

end QED.FourLoop.GroupV.Path.Text

end

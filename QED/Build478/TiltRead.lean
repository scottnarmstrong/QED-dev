/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.ProbeRead

/-!
# Multipliers for the exact algebraic columns
-/

public meta section

namespace QED.FourLoop.GroupV.LegsB

open Lean Elab Command

/-- Read one narrow integer for each multiplier, ignoring the line breaks. -/
elab "short_digits " out:ident D:num s:str : command => do
  let t := Syntax.mkStrLit (s.getString.replace "\n" "")
  elabCommand (← `(stored_polys $out:ident width 1000 degree $D:num $t:str))

end QED.FourLoop.GroupV.LegsB

end

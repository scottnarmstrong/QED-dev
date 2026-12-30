/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Fast
public import QED.FourLoop.GroupV.Rows.StoredText

/-!
# Reading a list of matrix columns once
-/

public meta section

namespace QED.FourLoop.GroupV.LegsGraded

open Lean Elab Command

/-- Read the coefficients of a consecutive list of columns from the indicated text. -/
elab "grade_columns " out:ident path:str : command => do
  let t := Syntax.mkStrLit (← IO.FS.readFile path.getString)
  elabCommand (← `(stored_columns $out:ident $t:str))

end QED.FourLoop.GroupV.LegsGraded

end

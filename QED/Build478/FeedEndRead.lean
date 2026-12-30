/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.StoredText

/-! # Reading packed coefficients of a finite or infinite end chart -/

public meta section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Lean Elab Command

/-- Read packed finite-chart multipliers, with one fixed leading degree. -/
elab "feed_fin_words " out:ident path:str w:num d:num : command => do
  let input := Syntax.mkStrLit (← IO.FS.readFile path.getString)
  elabCommand (← `(stored_polys $out:ident width $w:num degree $d:num $input:str))

/-- Read the packed multipliers and powers of an infinite chart. -/
elab "feed_far_words " out:ident path:str w:num : command => do
  let input := Syntax.mkStrLit (← IO.FS.readFile path.getString)
  elabCommand (← `(stored_polys $out:ident width $w:num $input:str))

end QED.FourLoop.GroupV.LegsGraded.Feed478

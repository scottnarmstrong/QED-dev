/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Rows.DerivativeText

/-! # Reading endpoint Euler-derivative rows and their certificates -/

public meta section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Lean Elab Command

/-- Read the retained derivative rows and the number used by the endpoint series. -/
elab "feed_derivative_rows " out:ident n:num m:num path:str : command => do
  let input := Syntax.mkStrLit (← IO.FS.readFile path.getString)
  elabCommand (← `(derivative_rows $out:ident functions $n:num used $m:num $input:str))

/-- Read the width, degree and exact witnesses for a group of derivative steps. -/
elab "feed_derivative_steps " out:ident n:num b:num d:num path:str : command => do
  let input ← IO.FS.readFile path.getString
  let [sizes, steps] := input.splitOn "\n\n" | throwError "expected sizes and steps"
  let sizes := Syntax.mkStrLit sizes
  let steps := Syntax.mkStrLit steps
  elabCommand (← `(derivative_steps $out:ident functions $n:num width $b:num degree $d:num
    $sizes:str $steps:str))

end QED.FourLoop.GroupV.LegsGraded.Feed478

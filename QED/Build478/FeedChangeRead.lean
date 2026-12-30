/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Rows.ChangeText
public meta import QED.FourLoop.GroupV.Rows.MatrixText

/-! # Reading a polynomial change of functions and its certificate -/

public meta section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Lean Elab Command

/-- Read the rows of the polynomial change from their stored coefficient text. -/
elab "feed_transform " out:ident n:num path:str : command => do
  let input := Syntax.mkStrLit (← IO.FS.readFile path.getString)
  elabCommand (← `(stored_matrix $out:ident columns $n:num $input:str))

/-- Read the common denominators of the columns of the polynomial change. -/
elab "feed_denominators " out:ident " of " mat:ident path:str : command => do
  let input := Syntax.mkStrLit (← IO.FS.readFile path.getString)
  elabCommand (← `(common_denominators $out:ident of $mat:ident $input:str))

/-- Read one block of polynomial identities and its size bounds. -/
elab "feed_change " out:ident r:num n:num b:num d:num path:str : command => do
  let input ← IO.FS.readFile path.getString
  let [sizes, rowText, terms] := input.splitOn "\n\n" |
    throwError "expected sizes, rows and multipliers"
  let sizes := Syntax.mkStrLit sizes
  let rowText := Syntax.mkStrLit rowText
  let terms := Syntax.mkStrLit terms
  elabCommand (← `(change_block $out:ident rows $r:num functions $n:num width $b:num degree $d:num
    $sizes:str $rowText:str $terms:str))

end QED.FourLoop.GroupV.LegsGraded.Feed478

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Rows.EndText

/-! # Reading the integer data of an endpoint readout -/

public meta section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Lean Elab Command
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.Rows.Text

/-- Read the signed integers used by an endpoint test. -/
elab "feed_integers " out:ident n:num path:str : command => do
  let input := Syntax.mkStrLit (← IO.FS.readFile path.getString)
  elabCommand (← `(stored_integers $out:ident count $n:num $input:str))

/-- Read the endpoint denominator, derivative weights and stored leading coefficients. -/
elab "feed_end_numbers " out:ident n:num path:str : command => liftCoreM do
  let input ← IO.FS.readFile path.getString
  let [denText, weightText, valueText] := input.splitOn "\n\n" |
    throwError "expected a denominator, weights and leading coefficients"
  let den ← readNat denText
  let valueWords ← if valueText.isEmpty then pure [] else readWords valueText
  addEndData out.getId den n.getNat weightText valueWords

end QED.FourLoop.GroupV.LegsGraded.Feed478

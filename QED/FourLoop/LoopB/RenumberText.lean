/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Renumber
public import QED.FourLoop.LoopB.LabelText
public meta import QED.FourLoop.LoopB.LabelText

/-!
# A long number from a text

* `number_text F "…"`: the definition `F : ℕ`. The text has the hexadecimal digits of the number,
  the highest ones first, in words of any length.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel QED.FourLoop.LoopB.Families
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE

/-- See the head of the file. -/
elab "number_text " F:ident s:str : command => liftCoreM do
  addDef ((← getCurrNamespace) ++ F.getId) (mkConst ``Nat)
    (natE (hexOf (String.join (words s.getString))))

end QED.FourLoop.LoopB.NumberB.Text

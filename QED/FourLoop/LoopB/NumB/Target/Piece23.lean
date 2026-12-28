/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Target.Parts

/-!
# The labels of the certificate of the target, part 23
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.Target

theorem piece23 : PartL one.B23 one.B24 one.W24 :=
  labelPiece_of_packs one.ls23 (by decide +kernel)

end QED.FourLoop.LoopB.NumB.Target

end

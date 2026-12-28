/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Target.Parts

/-!
# The labels of the certificate of the target, part 12
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.Target

theorem piece12 : PartL one.B12 one.B13 one.W13 :=
  labelPiece_of_packs one.ls12 (by decide +kernel)

end QED.FourLoop.LoopB.NumB.Target

end

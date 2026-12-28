/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 12 to 15
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece12 : PartL one.B12 one.B13 one.W13 :=
  labelPiece_of_packs one.ls12 (by decide +kernel)

theorem piece13 : PartL one.B13 one.B14 one.W14 :=
  labelPiece_of_packs one.ls13 (by decide +kernel)

theorem piece14 : PartL one.B14 one.B15 one.W15 :=
  labelPiece_of_packs one.ls14 (by decide +kernel)

theorem piece15 : PartL one.B15 one.B16 one.W16 :=
  labelPiece_of_packs one.ls15 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

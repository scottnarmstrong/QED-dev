/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 0 to 3
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece0 : PartL one.B0 one.B1 one.W1 :=
  labelPiece_of_packs one.ls0 (by decide +kernel)

theorem piece1 : PartL one.B1 one.B2 one.W2 :=
  labelPiece_of_packs one.ls1 (by decide +kernel)

theorem piece2 : PartL one.B2 one.B3 one.W3 :=
  labelPiece_of_packs one.ls2 (by decide +kernel)

theorem piece3 : PartL one.B3 one.B4 one.W4 :=
  labelPiece_of_packs one.ls3 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

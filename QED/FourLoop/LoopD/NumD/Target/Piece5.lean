/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 20 to 23
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece20 : PartL one.B20 one.B21 one.W21 :=
  labelPiece_of_packs one.ls20 (by decide +kernel)

theorem piece21 : PartL one.B21 one.B22 one.W22 :=
  labelPiece_of_packs one.ls21 (by decide +kernel)

theorem piece22 : PartL one.B22 one.B23 one.W23 :=
  labelPiece_of_packs one.ls22 (by decide +kernel)

theorem piece23 : PartL one.B23 one.B24 one.W24 :=
  labelPiece_of_packs one.ls23 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 36 to 39
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece36 : PartL one.B36 one.B37 one.W37 :=
  labelPiece_of_packs one.ls36 (by decide +kernel)

theorem piece37 : PartL one.B37 one.B38 one.W38 :=
  labelPiece_of_packs one.ls37 (by decide +kernel)

theorem piece38 : PartL one.B38 one.B39 one.W39 :=
  labelPiece_of_packs one.ls38 (by decide +kernel)

theorem piece39 : PartL one.B39 one.B40 one.W40 :=
  labelPiece_of_packs one.ls39 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

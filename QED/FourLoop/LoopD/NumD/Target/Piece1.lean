/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 4 to 7
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece4 : PartL one.B4 one.B5 one.W5 :=
  labelPiece_of_packs one.ls4 (by decide +kernel)

theorem piece5 : PartL one.B5 one.B6 one.W6 :=
  labelPiece_of_packs one.ls5 (by decide +kernel)

theorem piece6 : PartL one.B6 one.B7 one.W7 :=
  labelPiece_of_packs one.ls6 (by decide +kernel)

theorem piece7 : PartL one.B7 one.B8 one.W8 :=
  labelPiece_of_packs one.ls7 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

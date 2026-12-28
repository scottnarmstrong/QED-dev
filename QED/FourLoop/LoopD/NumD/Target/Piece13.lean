/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 52 to 55
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece52 : PartL one.B52 one.B53 one.W53 :=
  labelPiece_of_packs one.ls52 (by decide +kernel)

theorem piece53 : PartL one.B53 one.B54 one.W54 :=
  labelPiece_of_packs one.ls53 (by decide +kernel)

theorem piece54 : PartL one.B54 one.B55 one.W55 :=
  labelPiece_of_packs one.ls54 (by decide +kernel)

theorem piece55 : PartL one.B55 one.B56 one.W56 :=
  labelPiece_of_packs one.ls55 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

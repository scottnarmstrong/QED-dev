/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 44 to 47
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece44 : PartL one.B44 one.B45 one.W45 :=
  labelPiece_of_packs one.ls44 (by decide +kernel)

theorem piece45 : PartL one.B45 one.B46 one.W46 :=
  labelPiece_of_packs one.ls45 (by decide +kernel)

theorem piece46 : PartL one.B46 one.B47 one.W47 :=
  labelPiece_of_packs one.ls46 (by decide +kernel)

theorem piece47 : PartL one.B47 one.B48 one.W48 :=
  labelPiece_of_packs one.ls47 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

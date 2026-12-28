/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 16 to 19
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece16 : PartL one.B16 one.B17 one.W17 :=
  labelPiece_of_packs one.ls16 (by decide +kernel)

theorem piece17 : PartL one.B17 one.B18 one.W18 :=
  labelPiece_of_packs one.ls17 (by decide +kernel)

theorem piece18 : PartL one.B18 one.B19 one.W19 :=
  labelPiece_of_packs one.ls18 (by decide +kernel)

theorem piece19 : PartL one.B19 one.B20 one.W20 :=
  labelPiece_of_packs one.ls19 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

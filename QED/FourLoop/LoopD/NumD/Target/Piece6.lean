/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 24 to 27
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece24 : PartL one.B24 one.B25 one.W25 :=
  labelPiece_of_packs one.ls24 (by decide +kernel)

theorem piece25 : PartL one.B25 one.B26 one.W26 :=
  labelPiece_of_packs one.ls25 (by decide +kernel)

theorem piece26 : PartL one.B26 one.B27 one.W27 :=
  labelPiece_of_packs one.ls26 (by decide +kernel)

theorem piece27 : PartL one.B27 one.B28 one.W28 :=
  labelPiece_of_packs one.ls27 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

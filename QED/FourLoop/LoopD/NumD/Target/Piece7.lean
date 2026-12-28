/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 28 to 31
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece28 : PartL one.B28 one.B29 one.W29 :=
  labelPiece_of_packs one.ls28 (by decide +kernel)

theorem piece29 : PartL one.B29 one.B30 one.W30 :=
  labelPiece_of_packs one.ls29 (by decide +kernel)

theorem piece30 : PartL one.B30 one.B31 one.W31 :=
  labelPiece_of_packs one.ls30 (by decide +kernel)

theorem piece31 : PartL one.B31 one.B32 one.W32 :=
  labelPiece_of_packs one.ls31 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 32 to 35
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece32 : PartL one.B32 one.B33 one.W33 :=
  labelPiece_of_packs one.ls32 (by decide +kernel)

theorem piece33 : PartL one.B33 one.B34 one.W34 :=
  labelPiece_of_packs one.ls33 (by decide +kernel)

theorem piece34 : PartL one.B34 one.B35 one.W35 :=
  labelPiece_of_packs one.ls34 (by decide +kernel)

theorem piece35 : PartL one.B35 one.B36 one.W36 :=
  labelPiece_of_packs one.ls35 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

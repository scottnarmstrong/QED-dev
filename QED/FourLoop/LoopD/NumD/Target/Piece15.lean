/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 60 to 63
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece60 : PartL one.B60 one.B61 one.W61 :=
  labelPiece_of_packs one.ls60 (by decide +kernel)

theorem piece61 : PartL one.B61 one.B62 one.W62 :=
  labelPiece_of_packs one.ls61 (by decide +kernel)

theorem piece62 : PartL one.B62 one.B63 one.W63 :=
  labelPiece_of_packs one.ls62 (by decide +kernel)

theorem piece63 : PartL one.B63 one.B64 one.W64 :=
  labelPiece_of_packs one.ls63 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

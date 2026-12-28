/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 8 to 11
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece8 : PartL one.B8 one.B9 one.W9 :=
  labelPiece_of_packs one.ls8 (by decide +kernel)

theorem piece9 : PartL one.B9 one.B10 one.W10 :=
  labelPiece_of_packs one.ls9 (by decide +kernel)

theorem piece10 : PartL one.B10 one.B11 one.W11 :=
  labelPiece_of_packs one.ls10 (by decide +kernel)

theorem piece11 : PartL one.B11 one.B12 one.W12 :=
  labelPiece_of_packs one.ls11 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

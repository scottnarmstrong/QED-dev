/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 64 to 67
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece64 : PartL one.B64 one.B65 one.W65 :=
  labelPiece_of_packs one.ls64 (by decide +kernel)

theorem piece65 : PartL one.B65 one.B66 one.W66 :=
  labelPiece_of_packs one.ls65 (by decide +kernel)

theorem piece66 : PartL one.B66 one.B67 one.W67 :=
  labelPiece_of_packs one.ls66 (by decide +kernel)

theorem piece67 : PartL one.B67 one.B68 one.W68 :=
  labelPiece_of_packs one.ls67 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

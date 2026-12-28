/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The labels of the certificate of the target, parts 48 to 51
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem piece48 : PartL one.B48 one.B49 one.W49 :=
  labelPiece_of_packs one.ls48 (by decide +kernel)

theorem piece49 : PartL one.B49 one.B50 one.W50 :=
  labelPiece_of_packs one.ls49 (by decide +kernel)

theorem piece50 : PartL one.B50 one.B51 one.W51 :=
  labelPiece_of_packs one.ls50 (by decide +kernel)

theorem piece51 : PartL one.B51 one.B52 one.W52 :=
  labelPiece_of_packs one.ls51 (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

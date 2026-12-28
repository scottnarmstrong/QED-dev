/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Parts

/-!
# The labels of the certificate of the target, parts 76 to 79
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem piece76 : PartL one.B76 one.B77 one.W77 :=
  ⟨one.ls76, by decide +kernel⟩

theorem piece77 : PartL one.B77 one.B78 one.W78 :=
  ⟨one.ls77, by decide +kernel⟩

theorem piece78 : PartL one.B78 one.B79 one.W79 :=
  ⟨one.ls78, by decide +kernel⟩

theorem piece79 : PartL one.B79 one.B80 one.W80 :=
  ⟨one.ls79, by decide +kernel⟩

end QED.FourLoop.LoopC.NumC.Target

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Parts

/-!
# The labels of the certificate of the target, parts 72 to 75
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem piece72 : PartL one.B72 one.B73 one.W73 :=
  ⟨one.ls72, by decide +kernel⟩

theorem piece73 : PartL one.B73 one.B74 one.W74 :=
  ⟨one.ls73, by decide +kernel⟩

theorem piece74 : PartL one.B74 one.B75 one.W75 :=
  ⟨one.ls74, by decide +kernel⟩

theorem piece75 : PartL one.B75 one.B76 one.W76 :=
  ⟨one.ls75, by decide +kernel⟩

end QED.FourLoop.LoopC.NumC.Target

end

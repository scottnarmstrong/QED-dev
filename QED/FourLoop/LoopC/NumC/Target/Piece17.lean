/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Parts

/-!
# The labels of the certificate of the target, parts 68 to 71
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem piece68 : PartL one.B68 one.B69 one.W69 :=
  ⟨one.ls68, by decide +kernel⟩

theorem piece69 : PartL one.B69 one.B70 one.W70 :=
  ⟨one.ls69, by decide +kernel⟩

theorem piece70 : PartL one.B70 one.B71 one.W71 :=
  ⟨one.ls70, by decide +kernel⟩

theorem piece71 : PartL one.B71 one.B72 one.W72 :=
  ⟨one.ls71, by decide +kernel⟩

end QED.FourLoop.LoopC.NumC.Target

end

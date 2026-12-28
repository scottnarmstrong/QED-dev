/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Parts

/-!
# The labels of the certificate of the target, parts 40 to 43
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem piece40 : PartL one.B40 one.B41 one.W41 :=
  ⟨one.ls40, by decide +kernel⟩

theorem piece41 : PartL one.B41 one.B42 one.W42 :=
  ⟨one.ls41, by decide +kernel⟩

theorem piece42 : PartL one.B42 one.B43 one.W43 :=
  ⟨one.ls42, by decide +kernel⟩

theorem piece43 : PartL one.B43 one.B44 one.W44 :=
  ⟨one.ls43, by decide +kernel⟩

end QED.FourLoop.LoopC.NumC.Target

end

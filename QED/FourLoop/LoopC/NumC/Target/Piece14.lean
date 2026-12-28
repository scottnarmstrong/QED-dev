/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Parts

/-!
# The labels of the certificate of the target, parts 56 to 59
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem piece56 : PartL one.B56 one.B57 one.W57 :=
  ⟨one.ls56, by decide +kernel⟩

theorem piece57 : PartL one.B57 one.B58 one.W58 :=
  ⟨one.ls57, by decide +kernel⟩

theorem piece58 : PartL one.B58 one.B59 one.W59 :=
  ⟨one.ls58, by decide +kernel⟩

theorem piece59 : PartL one.B59 one.B60 one.W60 :=
  ⟨one.ls59, by decide +kernel⟩

end QED.FourLoop.LoopC.NumC.Target

end

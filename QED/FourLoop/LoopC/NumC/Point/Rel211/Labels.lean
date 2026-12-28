/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Point.Rel211.Functions

/-!
# The labels of the certificate for the function 211 at `x = 1`
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopC.NumC.Point.Rel211

theorem labels0 : PartL one.B0 one.B1 one.W1 :=
  ⟨one.ls0, by decide +kernel⟩

theorem labels1 : PartL one.B1 one.B2 one.W2 :=
  ⟨one.ls1, by decide +kernel⟩

end QED.FourLoop.LoopC.NumC.Point.Rel211

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Point.Rel211.Functions

/-!
# The rows of the certificate for the function 211 at `x = 1`
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB QED.FourLoop.TraceModel

namespace QED.FourLoop.LoopC.NumC.Point.Rel211

theorem rows0 : PartR one.R.p0 0 one.s0 one.s1 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows1 : PartR one.R.p1 32768 one.s1 one.s2 :=
  part_of_rowsPart _ (by decide +kernel)

end QED.FourLoop.LoopC.NumC.Point.Rel211

end

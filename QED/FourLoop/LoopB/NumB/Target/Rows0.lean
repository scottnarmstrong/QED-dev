/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Target.Parts

/-!
# The rows of the certificate of the target, part 0
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.Target

theorem rows0 : PartR one.R.p0 0 one.s0 one.s1 :=
  part_of_rowsPart _ (by decide +kernel)

end QED.FourLoop.LoopB.NumB.Target

end

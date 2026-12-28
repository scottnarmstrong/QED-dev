/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.Target.Parts

/-!
# The rows of the certificate of the target, part 2

The number of the first row is written as a sum: with the numeral itself the kernel needs more than
ten minutes, with the sum half a minute.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.Target

theorem rows2 : PartR one.R.p2 65536 one.s2 one.s3 :=
  part_of_rowsPart (j := Nat.add 65536 0) _ (by decide +kernel)

end QED.FourLoop.LoopB.NumB.Target

end

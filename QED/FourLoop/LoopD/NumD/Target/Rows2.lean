/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The rows of the certificate of the target, parts 12 to 17

The number of the first row of a part is written as a sum: from the numeral itself the kernel can
need very long.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem rows12 : PartR one.R.p12 393216 one.s12 one.s13 :=
  part_of_rowsPart (j := Nat.add 393216 0) _ (by decide +kernel)

theorem rows13 : PartR one.R.p13 425984 one.s13 one.s14 :=
  part_of_rowsPart (j := Nat.add 425984 0) _ (by decide +kernel)

theorem rows14 : PartR one.R.p14 458752 one.s14 one.s15 :=
  part_of_rowsPart (j := Nat.add 458752 0) _ (by decide +kernel)

theorem rows15 : PartR one.R.p15 491520 one.s15 one.s16 :=
  part_of_rowsPart (j := Nat.add 491520 0) _ (by decide +kernel)

theorem rows16 : PartR one.R.p16 524288 one.s16 one.s17 :=
  part_of_rowsPart (j := Nat.add 524288 0) _ (by decide +kernel)

theorem rows17 : PartR one.R.p17 557056 one.s17 one.s18 :=
  part_of_rowsPart (j := Nat.add 557056 0) _ (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

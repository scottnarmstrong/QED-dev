/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The rows of the certificate of the target, parts 30 to 35

The number of the first row of a part is written as a sum: from the numeral itself the kernel can
need very long.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem rows30 : PartR one.R.p30 983040 one.s30 one.s31 :=
  part_of_rowsPart (j := Nat.add 983040 0) _ (by decide +kernel)

theorem rows31 : PartR one.R.p31 1015808 one.s31 one.s32 :=
  part_of_rowsPart (j := Nat.add 1015808 0) _ (by decide +kernel)

theorem rows32 : PartR one.R.p32 1048576 one.s32 one.s33 :=
  part_of_rowsPart (j := Nat.add 1048576 0) _ (by decide +kernel)

theorem rows33 : PartR one.R.p33 1081344 one.s33 one.s34 :=
  part_of_rowsPart (j := Nat.add 1081344 0) _ (by decide +kernel)

theorem rows34 : PartR one.R.p34 1114112 one.s34 one.s35 :=
  part_of_rowsPart (j := Nat.add 1114112 0) _ (by decide +kernel)

theorem rows35 : PartR one.R.p35 1146880 one.s35 one.s36 :=
  part_of_rowsPart (j := Nat.add 1146880 0) _ (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The rows of the certificate of the target, parts 6 to 11

The number of the first row of a part is written as a sum: from the numeral itself the kernel can
need very long.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem rows6 : PartR one.R.p6 196608 one.s6 one.s7 :=
  part_of_rowsPart (j := Nat.add 196608 0) _ (by decide +kernel)

theorem rows7 : PartR one.R.p7 229376 one.s7 one.s8 :=
  part_of_rowsPart (j := Nat.add 229376 0) _ (by decide +kernel)

theorem rows8 : PartR one.R.p8 262144 one.s8 one.s9 :=
  part_of_rowsPart (j := Nat.add 262144 0) _ (by decide +kernel)

theorem rows9 : PartR one.R.p9 294912 one.s9 one.s10 :=
  part_of_rowsPart (j := Nat.add 294912 0) _ (by decide +kernel)

theorem rows10 : PartR one.R.p10 327680 one.s10 one.s11 :=
  part_of_rowsPart (j := Nat.add 327680 0) _ (by decide +kernel)

theorem rows11 : PartR one.R.p11 360448 one.s11 one.s12 :=
  part_of_rowsPart (j := Nat.add 360448 0) _ (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

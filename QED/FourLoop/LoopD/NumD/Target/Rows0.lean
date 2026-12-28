/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The rows of the certificate of the target, parts 0 to 5

The number of the first row of a part is written as a sum: from the numeral itself the kernel can
need very long.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem rows0 : PartR one.R.p0 0 one.s0 one.s1 :=
  part_of_rowsPart (j := Nat.add 0 0) _ (by decide +kernel)

theorem rows1 : PartR one.R.p1 32768 one.s1 one.s2 :=
  part_of_rowsPart (j := Nat.add 32768 0) _ (by decide +kernel)

theorem rows2 : PartR one.R.p2 65536 one.s2 one.s3 :=
  part_of_rowsPart (j := Nat.add 65536 0) _ (by decide +kernel)

theorem rows3 : PartR one.R.p3 98304 one.s3 one.s4 :=
  part_of_rowsPart (j := Nat.add 98304 0) _ (by decide +kernel)

theorem rows4 : PartR one.R.p4 131072 one.s4 one.s5 :=
  part_of_rowsPart (j := Nat.add 131072 0) _ (by decide +kernel)

theorem rows5 : PartR one.R.p5 163840 one.s5 one.s6 :=
  part_of_rowsPart (j := Nat.add 163840 0) _ (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

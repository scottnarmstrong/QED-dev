/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The rows of the certificate of the target, parts 36 to 41

The number of the first row of a part is written as a sum: from the numeral itself the kernel can
need very long.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem rows36 : PartR one.R.p36 1179648 one.s36 one.s37 :=
  part_of_rowsPart (j := Nat.add 1179648 0) _ (by decide +kernel)

theorem rows37 : PartR one.R.p37 1212416 one.s37 one.s38 :=
  part_of_rowsPart (j := Nat.add 1212416 0) _ (by decide +kernel)

theorem rows38 : PartR one.R.p38 1245184 one.s38 one.s39 :=
  part_of_rowsPart (j := Nat.add 1245184 0) _ (by decide +kernel)

theorem rows39 : PartR one.R.p39 1277952 one.s39 one.s40 :=
  part_of_rowsPart (j := Nat.add 1277952 0) _ (by decide +kernel)

theorem rows40 : PartR one.R.p40 1310720 one.s40 one.s41 :=
  part_of_rowsPart (j := Nat.add 1310720 0) _ (by decide +kernel)

theorem rows41 : PartR one.R.p41 1343488 one.s41 one.s42 :=
  part_of_rowsPart (j := Nat.add 1343488 0) _ (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

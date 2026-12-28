/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The rows of the certificate of the target, parts 42 to 47

The number of the first row of a part is written as a sum: from the numeral itself the kernel can
need very long.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem rows42 : PartR one.R.p42 1376256 one.s42 one.s43 :=
  part_of_rowsPart (j := Nat.add 1376256 0) _ (by decide +kernel)

theorem rows43 : PartR one.R.p43 1409024 one.s43 one.s44 :=
  part_of_rowsPart (j := Nat.add 1409024 0) _ (by decide +kernel)

theorem rows44 : PartR one.R.p44 1441792 one.s44 one.s45 :=
  part_of_rowsPart (j := Nat.add 1441792 0) _ (by decide +kernel)

theorem rows45 : PartR one.R.p45 1474560 one.s45 one.s46 :=
  part_of_rowsPart (j := Nat.add 1474560 0) _ (by decide +kernel)

theorem rows46 : PartR one.R.p46 1507328 one.s46 one.s47 :=
  part_of_rowsPart (j := Nat.add 1507328 0) _ (by decide +kernel)

theorem rows47 : PartR one.R.p47 1540096 one.s47 one.s48 :=
  part_of_rowsPart (j := Nat.add 1540096 0) _ (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

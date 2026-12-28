/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The rows of the certificate of the target, parts 48 to 53

The number of the first row of a part is written as a sum: from the numeral itself the kernel can
need very long.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem rows48 : PartR one.R.p48 1572864 one.s48 one.s49 :=
  part_of_rowsPart (j := Nat.add 1572864 0) _ (by decide +kernel)

theorem rows49 : PartR one.R.p49 1605632 one.s49 one.s50 :=
  part_of_rowsPart (j := Nat.add 1605632 0) _ (by decide +kernel)

theorem rows50 : PartR one.R.p50 1638400 one.s50 one.s51 :=
  part_of_rowsPart (j := Nat.add 1638400 0) _ (by decide +kernel)

theorem rows51 : PartR one.R.p51 1671168 one.s51 one.s52 :=
  part_of_rowsPart (j := Nat.add 1671168 0) _ (by decide +kernel)

theorem rows52 : PartR one.R.p52 1703936 one.s52 one.s53 :=
  part_of_rowsPart (j := Nat.add 1703936 0) _ (by decide +kernel)

theorem rows53 : PartR one.R.p53 1736704 one.s53 one.s54 :=
  part_of_rowsPart (j := Nat.add 1736704 0) _ (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.NumD.Target.Parts

/-!
# The rows of the certificate of the target, parts 18 to 23

The number of the first row of a part is written as a sum: from the numeral itself the kernel can
need very long.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopD.NumD.Target

theorem rows18 : PartR one.R.p18 589824 one.s18 one.s19 :=
  part_of_rowsPart (j := Nat.add 589824 0) _ (by decide +kernel)

theorem rows19 : PartR one.R.p19 622592 one.s19 one.s20 :=
  part_of_rowsPart (j := Nat.add 622592 0) _ (by decide +kernel)

theorem rows20 : PartR one.R.p20 655360 one.s20 one.s21 :=
  part_of_rowsPart (j := Nat.add 655360 0) _ (by decide +kernel)

theorem rows21 : PartR one.R.p21 688128 one.s21 one.s22 :=
  part_of_rowsPart (j := Nat.add 688128 0) _ (by decide +kernel)

theorem rows22 : PartR one.R.p22 720896 one.s22 one.s23 :=
  part_of_rowsPart (j := Nat.add 720896 0) _ (by decide +kernel)

theorem rows23 : PartR one.R.p23 753664 one.s23 one.s24 :=
  part_of_rowsPart (j := Nat.add 753664 0) _ (by decide +kernel)

end QED.FourLoop.LoopD.NumD.Target

end

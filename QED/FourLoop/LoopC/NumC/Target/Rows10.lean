/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Parts

/-!
# The rows of the certificate of the target, parts 60 to 65
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem rows60 : PartR one.R.p60 1966080 one.s60 one.s61 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows61 : PartR one.R.p61 1998848 one.s61 one.s62 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows62 : PartR one.R.p62 2031616 one.s62 one.s63 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows63 : PartR one.R.p63 2064384 one.s63 one.s64 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows64 : PartR one.R.p64 2097152 one.s64 one.s65 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows65 : PartR one.R.p65 2129920 one.s65 one.s66 :=
  part_of_rowsPart _ (by decide +kernel)

end QED.FourLoop.LoopC.NumC.Target

end

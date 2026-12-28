/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Parts

/-!
# The rows of the certificate of the target, parts 54 to 59
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem rows54 : PartR one.R.p54 1769472 one.s54 one.s55 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows55 : PartR one.R.p55 1802240 one.s55 one.s56 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows56 : PartR one.R.p56 1835008 one.s56 one.s57 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows57 : PartR one.R.p57 1867776 one.s57 one.s58 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows58 : PartR one.R.p58 1900544 one.s58 one.s59 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows59 : PartR one.R.p59 1933312 one.s59 one.s60 :=
  part_of_rowsPart _ (by decide +kernel)

end QED.FourLoop.LoopC.NumC.Target

end

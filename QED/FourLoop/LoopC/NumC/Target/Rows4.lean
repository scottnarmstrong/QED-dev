/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Parts

/-!
# The rows of the certificate of the target, parts 24 to 29
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem rows24 : PartR one.R.p24 786432 one.s24 one.s25 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows25 : PartR one.R.p25 819200 one.s25 one.s26 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows26 : PartR one.R.p26 851968 one.s26 one.s27 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows27 : PartR one.R.p27 884736 one.s27 one.s28 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows28 : PartR one.R.p28 917504 one.s28 one.s29 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows29 : PartR one.R.p29 950272 one.s29 one.s30 :=
  part_of_rowsPart _ (by decide +kernel)

end QED.FourLoop.LoopC.NumC.Target

end

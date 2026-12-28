/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.NumC.Target.Parts

/-!
# The rows of the certificate of the target, parts 66 to 68
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopC.NumC.Target

theorem rows66 : PartR one.R.p66 2162688 one.s66 one.s67 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows67 : PartR one.R.p67 2195456 one.s67 one.s68 :=
  part_of_rowsPart _ (by decide +kernel)

theorem rows68 : PartR one.R.p68 2228224 one.s68 one.s69 :=
  part_of_rowsPart _ (by decide +kernel)

end QED.FourLoop.LoopC.NumC.Target

end

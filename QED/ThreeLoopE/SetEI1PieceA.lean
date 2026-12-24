/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1PStep
public import QED.ThreeLoopE.SetEI1TabWA

/-!
# The pieces of side A in the form of the final theorem for the first set (e) master
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- **H4**, the `p` step of side A. -/
theorem i1H4 : I1H4 fun q t => s2F t q := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_dlog_pos,
    Measure.quasiMeasurePreserving_snd.ae ae_dlog_pos] with x h1 h2 using i1u_hasFP_p h1 h2

end QED.ThreeLoopE

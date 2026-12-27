/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumStart
public import QED.FourLoop.SetOneC.NumSystem

/-!
# Group I(c), decimals: the start values of the system

`startStatement` proves `StartStatement`: the fifteen scaled functions are bounded by `8370` on
`(0, 1]`, and `outU0` tends to `7 ζ(3) / 2` as `K → 0+`.
-/

@[expose] public section

open Set Filter Topology QED.Polylog

namespace QED.FourLoop.DressedLoop.Num

/-- The scaled functions are bounded by `8370` on `(0, 1]`. -/
theorem scaled_outer_le {K : ℝ} (hK : 0 < K) (h : K ≤ 1) (i : Fin 15) :
    |scaled K (outer K) i| ≤ 8370 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    Start.start_bounded hK h
  fin_cases i
  · exact h0.trans (by norm_num)
  · exact h1.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h3.trans (by norm_num)
  · exact h4.trans (by norm_num)
  · exact h5.trans (by norm_num)
  · exact h6.trans (by norm_num)
  · exact h7.trans (by norm_num)
  · exact h8.trans (by norm_num)
  · exact h9.trans (by norm_num)
  · exact h10.trans (by norm_num)
  · exact h11
  · exact h12.trans (by norm_num)
  · exact h13.trans (by norm_num)
  · exact h14.trans (by norm_num)

/-- **The start values of the system.** -/
theorem startStatement : StartStatement := by
  refine ⟨⟨8370, fun K hK i => scaled_outer_le hK.1 hK.2 i⟩, ?_⟩
  rw [show 7 / 2 * zeta3 = 7 * zeta3 / 2 by ring]
  exact Start.tendsto_outU0

end QED.FourLoop.DressedLoop.Num

end

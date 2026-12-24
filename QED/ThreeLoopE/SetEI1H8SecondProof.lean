/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Inst
import QED.ThreeLoopE.SetEI1H8SecGt
import QED.ThreeLoopE.SetEI1H8SecLt
import QED.ThreeLoopE.SetEI1H8SecLt13

/-!
# The identities at the second roots

`h8SecondGt`, `h8SecondLt`: the hypotheses `H8.SecondGt`, `H8.SecondLt` of `i1H8_of` hold. The five
sums vanish for all `s, g > 0`.
-/

public section

namespace QED.ThreeLoopE

/-- **The two sums of the chart `gt` vanish at the second root.** -/
theorem h8SecondGt : H8.SecondGt := by
  filter_upwards [H8.ae_pos_ne] with x ⟨hs, hg, _⟩ using ⟨h8SecGt_13 hs hg, h8SecGt_14 hs hg⟩

/-- **The three sums of the chart `lt` vanish at the second roots.** -/
theorem h8SecondLt : H8.SecondLt := by
  filter_upwards [H8.ae_pos_ne] with x ⟨hs, hg, _⟩ using
    ⟨h8SecLt_13 hs hg, h8SecLt_18 hs hg, h8SecLt_19 hs hg⟩

end QED.ThreeLoopE

end

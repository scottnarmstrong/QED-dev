/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MixedLabels
public import QED.FourLoop.LoopB.BoundFrac

/-!
# The bound of the labels with one electron line and three lines of the closed loop

The labels of `mixedLabs` have the limit `1 / (16 x ^ 3)` for `d → 4`.

* `BoundFor.mixed`: **the bound** `B x ^ (-3)` for every `B > 1 / 16`;
* `DecayFor.mixed`: **the decay** with every power up to `3`.
-/

@[expose] public section

open QED.FourLoop.LoopB.Families (mixedLabs tendsto_mixedLabs_dim)

namespace QED.FourLoop.LoopB.NumberB

variable {κ : ℕ}

/-- **The bound of the labels of `mixedLabs`**, from their limit. -/
theorem BoundFor.mixed (h : κ ∈ mixedLabs) {B : ℝ} (hB : 1 / 16 < B) : BoundFor κ B 3 :=
  (BoundBy.start (c := 1 / 16) (tendsto_mixedLabs_dim h) (by norm_num) hB).boundFor

/-- **The decay of the labels of `mixedLabs`** at a large mass. -/
theorem DecayFor.mixed (h : κ ∈ mixedLabs) {θ : ℝ} (hθ : θ ≤ 3) : DecayFor κ θ :=
  (DecayBy.bound (.start (c := 1 / 16) (B := 1) (tendsto_mixedLabs_dim h) (by norm_num)
    (by norm_num)) (by exact_mod_cast hθ)).decayFor

/-- The case of the label `5 0 0 0 0 3 0 0 0 3 3 3 0 0 0`. -/
example : BoundFor 0x566699966696666 1 3 ∧ DecayFor 0x566699966696666 3 :=
  ⟨.mixed (by decide) (by norm_num), .mixed (by decide) le_rfl⟩

end QED.FourLoop.LoopB.NumberB

end

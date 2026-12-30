/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.Joint478

/-! # Published rational centres and their rounded decimals -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478.Centre

noncomputable section

open QED.FourLoop.GroupV.OtherFive

/-- The absolute numerator of the sole nonzero infinity weight. -/
def farNum : ℕ :=
   ((342361355840993052 * 10 ^ 45 + 111779418969170404680977664335984180354605869) * 10 ^ 45 +
    418989418837120444207762696419261193092572093)

/-- The positive denominator of the infinity weight. -/
def farDen : ℕ :=
   ((69992023193 * 10 ^ 45 + 56381579920071267763883691301421788582797965) * 10 ^ 45 +
    624659405118495974380029543152421664737722368)

/-- The published tadpole weight. -/
def tadpoleWeight : ℚ := -(farNum : ℚ) / farDen

/-- The trace centre read at infinity. -/
def traceCentre : ℚ := tadpoleWeight / 16

/-- The exact coefficient centre for the 478 diagrams. -/
def number : ℚ := traceCentre / 196608

/-- The scaled rational rounds to the indicated integer, with ties going to the even integer. -/
def RoundedAt (places : ℕ) (x : ℚ) (digit : ℤ) : Prop :=
  let z := x * 10 ^ places
  (digit : ℚ) - 1 / 2 ≤ z ∧ z ≤ (digit : ℚ) + 1 / 2 ∧
    (digit % 2 = 0 ∨ (digit : ℚ) - 1 / 2 < z ∧ z < (digit : ℚ) + 1 / 2)

/-- The centre for the 478 diagrams has this rounded decimal at place 50. -/
theorem rounded478 : RoundedAt 50 number
    (-155494496420446755533916813241657629512942682358916) := by
  unfold RoundedAt
  decide +kernel

/-- The exact sum of the two centres has this rounded decimal at place 50. -/
theorem roundedGroupV : RoundedAt 50 (groupVNumber number)
    (-217686602773954007744325935589589393867025543456384) := by
  unfold RoundedAt
  decide +kernel

/-- Both neighbouring 50-place decimals fail for the centre of the 478 diagrams. -/
theorem adjacentDigits :
    (¬ RoundedAt 50 number (-155494496420446755533916813241657629512942682358917)) ∧
    (¬ RoundedAt 50 number (-155494496420446755533916813241657629512942682358915)) := by
  unfold RoundedAt
  decide +kernel

end

end QED.FourLoop.GroupV.LegsGraded.Feed478.Centre

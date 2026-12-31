/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFiveSets

open QED.FourLoop.GroupV

namespace QED.Certificate478

/-- The approved proposition, independently of its archived proof. -/
@[expose] public def OtherFive : Prop :=
    (∃ a : ℝ, IsOtherFiveSetsCoefficient a) ∧
      ∀ a : ℝ, IsOtherFiveSetsCoefficient a →
        |a - (-1.5549449642044675553391681324165762951294268235891631744640396548)| ≤
          8 / 10 ^ 51

end QED.Certificate478

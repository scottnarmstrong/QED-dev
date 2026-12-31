/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Coefficient

open QED.FourLoop.GroupV

namespace QED.Certificate478

/-- The approved proposition, independently of its archived proof. -/
@[expose] public def GroupV : Prop :=
    (∃ a : ℝ, IsGroupVCoefficient a) ∧
      ∀ a : ℝ, IsGroupVCoefficient a →
        |a - (-2.176866027739540077443259355895893938670255434563835178860934744602)| ≤
          1 / 10 ^ 50

end QED.Certificate478

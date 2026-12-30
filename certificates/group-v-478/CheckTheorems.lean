/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.WholeSumFinal

/-!
# Check of the final four-loop theorems

This file needs the compiled archives of group V (`python3 scripts/fetch_478.py`, then
`lake build +QED.Build478.WholeSumFinal`). It is not part of the library. The two theorems about
group V are compared with their statements written out here. The theorem about the sum of all
groups is printed. Each list of axioms must be `[propext, Classical.choice, Quot.sound]`.
-/

open QED.FourLoop.GroupV QED.FourLoop.GroupV.OtherFive.Assembly.FinalTheorem

/-- The 478 diagrams of the sets 1, 2, 4, 5 and 6. -/
example :
    (∃ a : ℝ, IsOtherFiveSetsCoefficient a) ∧
      ∀ a : ℝ, IsOtherFiveSetsCoefficient a →
        |a - (-1.5549449642044675553391681324165762951294268235891631744640396548)| ≤
          8 / 10 ^ 51 :=
  otherFive_coefficient_near_478

/-- All 518 diagrams of group V. -/
example :
    (∃ a : ℝ, IsGroupVCoefficient a) ∧
      ∀ a : ℝ, IsGroupVCoefficient a →
        |a - (-2.176866027739540077443259355895893938670255434563835178860934744602)| ≤
          1 / 10 ^ 50 :=
  groupV_coefficient_near_518

#check @QED.GradedProof.Lande.electron_pauli_through_four_loops

#print axioms otherFive_coefficient_near_478
#print axioms groupV_coefficient_near_518
#print axioms QED.GradedProof.Lande.electron_pauli_through_four_loops

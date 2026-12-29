/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThree.RowAbove.EndTest00

/-!
# The row for `t > 1` at the infinite end

`farCon_atInfinity` states all conditions for the limit of the row at the infinite end, and
`farCon_eq` gives the weights of the limits of the functions of the row.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree.RowAbove

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows

/-- The degrees of the further rows. -/
theorem furtherDeg_used : furtherDeg further.used 14 = true := by decide +kernel

/-- The functions with a limit in the block 0. -/
theorem conTest_atInfinity : (block6_0.farEnd atInfinity.den atInfinity.w atInfinity.coef).conTest
    (fun j => .bd (functionExponents.get j) 16) limits.get (0 + 14) size = true := by
  decide +kernel

/-- The test of the block 0 without the functions of the row. -/
theorem endHead_atInfinity : farEndHead block6_0 system.all atInfinity further.used
    (fun a => .bd (furtherExponents.get a) 16) size 0 14 19 = true := by
  decide +kernel

/-- **The test of the block 0.** -/
theorem endOk_atInfinity : FarEndOk block6_0 system.all leadSum atInfinity further.used
    functionExponents.get 16 (fun a => .bd (furtherExponents.get a) 16) limits.get
    limitWeights.get size 0 14 19 [142] :=
  ⟨endHead_atInfinity, by decide +kernel, List.ne_nil_of_length_pos (by decide +kernel),
    atInfinityPart0_0, trivial⟩

/-- **The conditions of the row at the infinite end.** -/
theorem farCon_atInfinity : FarCon [((block6_0, 0), atInfinity)] system.all size 1 48 0 14
    further.used
    (fun j => .bd (functionExponents.get j) 16) (fun a => .bd (furtherExponents.get a) 16)
    limits.get :=
  farCon_of (by simpa using ⟨small6_0.1, rfl, rfl⟩) sumTest_system furtherDeg_used
    (by simpa using conTest_atInfinity) (by simpa using ⟨limitWeights.get, _, _, endOk_atInfinity⟩)

/-- **The weights of the limits of the functions at the infinite end.** -/
theorem farCon_eq (j : ℕ) (hj : j < size) : farCon [((block6_0, 0), atInfinity)] 1 48 0 14
    further.used
    (fun j => .bd (functionExponents.get j) 16) limits.get j =
      limitWeights.get j / (atInfinity.den * 2 ^ block6_0.P *
        48 ^ (block6_0.L.D + (block6_0.L.U.get j).a) * 1 ^ 14) := by
  have h := (farEndTest_sound (R := 1) (Q := 48) rfl rfl furtherDeg_used endOk_atInfinity).2.2 j hj
  simp only [farCon, endCon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact h

end QED.FourLoop.GroupV.SetThree.RowAbove

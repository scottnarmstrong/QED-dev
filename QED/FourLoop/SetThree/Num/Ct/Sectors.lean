/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Run

/-!
# The sectors of the factors of the counterterms

The counterterms of set (e) are products of one-loop and two-loop factors. `probOne` has the
one-loop family `f1a` with a massless and with a massive photon. `probTwo` has the two-loop families
`f2a` (sectors 0, 1, 2) and `f2b` (sectors 3, 4, 5), each without a massive photon, with the first
photon massive and with the second photon massive; the sector 6 is the product of two one-loop
families with massless photons. The squared mass is `t`, and the square of the external momentum is
`-1`.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

/-- **The sectors of the one-loop factors.** -/
def probOne : Prob := ⟨1, -1, 0, [
  ⟨2, 0, [⟨0, 0, [1, 0], [1, 0]⟩, ⟨1, 0, [1, 1], [1, 1]⟩]⟩,
  ⟨2, 0, [⟨0, 1, [1, 0], [1, 0]⟩, ⟨1, 0, [1, 1], [1, 1]⟩]⟩]⟩

/-- **The sectors of the two-loop factors.** -/
def probTwo : Prob := ⟨2, -1, 0, [
  ⟨5, 0, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 1], [1, 0,
  1]⟩, ⟨1, 0, [1, 1, 1], [1, 1, 1]⟩, ⟨1, 0, [0, 1, 1], [0, 1, 1]⟩]⟩,
  ⟨5, 0, [⟨0, 1, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 1], [1, 0,
  1]⟩, ⟨1, 0, [1, 1, 1], [1, 1, 1]⟩, ⟨1, 0, [0, 1, 1], [0, 1, 1]⟩]⟩,
  ⟨5, 0, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 1, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 1], [1, 0,
  1]⟩, ⟨1, 0, [1, 1, 1], [1, 1, 1]⟩, ⟨1, 0, [0, 1, 1], [0, 1, 1]⟩]⟩,
  ⟨4, 1, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 1], [1, 0,
  1]⟩, ⟨1, 0, [1, 1, 1], [1, 1, 1]⟩, ⟨0, 0, [1, 1, 0], [1, 1, 0]⟩]⟩,
  ⟨4, 1, [⟨0, 1, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 1], [1, 0,
  1]⟩, ⟨1, 0, [1, 1, 1], [1, 1, 1]⟩, ⟨0, 0, [1, 1, 0], [1, 1, 0]⟩]⟩,
  ⟨4, 1, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 1, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 1], [1, 0,
  1]⟩, ⟨1, 0, [1, 1, 1], [1, 1, 1]⟩, ⟨0, 0, [1, 1, 0], [1, 1, 0]⟩]⟩,
  ⟨4, 0, [⟨0, 0, [1, 0, 0], [1, 0, 0]⟩, ⟨0, 0, [0, 1, 0], [0, 1, 0]⟩, ⟨1, 0, [1, 0, 1], [1, 0,
  1]⟩, ⟨1, 0, [0, 1, 1], [0, 1, 1]⟩]⟩]⟩

theorem probOne_sq (t : ℝ) : probOne.sq t = -1 := by simp [Prob.sq, probOne]

theorem probTwo_sq (t : ℝ) : probTwo.sq t = -1 := by simp [Prob.sq, probTwo]

end QED.FourLoop.SetThree.Num

end

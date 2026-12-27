/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.Sectors

/-!
# Sectors for a large photon mass

The masters in the start row for a large squared photon mass `T` are labels without numerators. Each
sector of `far` contains exactly the lines of some of them, so that the powers of all lines are
positive. The sectors 0, 1 and 2 are for the relation between the vacuum integrals, and
the sectors 1 and 10 do not contain the massive photon.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

/-- **The sectors for a large photon mass.** -/
def far : Prob := ⟨3, -1, 0, [
  -- 0: one line of an electron, the massive photon and an electron, each with its own momentum
⟨3, 0, [⟨1, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨0, 1, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨1, 0, [0, 0, 1,
  0], [0, 0, 1, 0]⟩]⟩,
  -- 1: three electrons, each with its own momentum
⟨3, 0, [⟨1, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨1, 0, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨1, 0, [0, 0, 1,
  0], [0, 0, 1, 0]⟩]⟩,
  -- 2: an electron, and the vacuum integral of the massive photon and two electrons
⟨4, 0, [⟨1, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨0, 1, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨1, 0, [0, 0, 1,
  0], [0, 0, 1, 0]⟩, ⟨1, 0, [0, 1, 1, 0], [0, 1, 1, 0]⟩]⟩,
  -- 3: the lines of `b16`, `b23`, `b25`
⟨5, 0, [⟨0, 0, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨0, 1, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨0, 0, [0, 0, 1,
  0], [0, 0, 1, 0]⟩, ⟨1, 0, [1, 1, 0, 1], [1, 1, 0, 1]⟩, ⟨1, 0, [0, 1, 1, 1], [0, 1, 1, 1]⟩]⟩,
  -- 4: the lines of `b19`, `b24`
⟨5, 0, [⟨0, 1, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨0, 0, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨0, 0, [0, 0, 1,
  0], [0, 0, 1, 0]⟩, ⟨1, 0, [1, 1, 0, 1], [1, 1, 0, 1]⟩, ⟨1, 0, [0, 1, 1, 1], [0, 1, 1, 1]⟩]⟩,
  -- 5: the lines of `b18`, `b27`
⟨5, 0, [⟨0, 1, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨0, 0, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨1, 0, [1, 1, 0,
  1], [1, 1, 0, 1]⟩, ⟨1, 0, [1, 1, 1, 1], [1, 1, 1, 1]⟩, ⟨1, 0, [0, 0, 1, 1], [0, 0, 1, 1]⟩]⟩,
  -- 6: the lines of `b41`
⟨6, 0, [⟨0, 1, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨0, 0, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨0, 0, [0, 0, 1,
  0], [0, 0, 1, 0]⟩, ⟨1, 0, [1, 0, 0, 1], [1, 0, 0, 1]⟩, ⟨1, 0, [1, 1, 0, 1], [1, 1, 0, 1]⟩, ⟨1,
  0, [0, 1, 1, 1], [0, 1, 1, 1]⟩]⟩,
  -- 7: the lines of `S212`
⟨4, 0, [⟨0, 1, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨0, 0, [0, 0, 1, 0], [0, 0, 1, 0]⟩, ⟨1, 0, [1, 0, 0,
  1], [1, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 1, 1], [0, 1, 1, 1]⟩]⟩,
  -- 8: the lines of `M8`
⟨5, 0, [⟨0, 1, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨1, 0, [1, 0, 0, 1], [1, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0,
  1], [0, 1, 0, 1]⟩, ⟨1, 0, [0, 1, 1, 1], [0, 1, 1, 1]⟩, ⟨1, 0, [0, 0, 1, 1], [0, 0, 1, 1]⟩]⟩,
  -- 9: the lines of `Bt`
⟨4, 0, [⟨0, 1, [1, 0, 0, 0], [1, 0, 0, 0]⟩, ⟨1, 0, [1, 0, 0, 1], [1, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 0,
  1], [0, 1, 0, 1]⟩, ⟨1, 0, [0, 0, 1, 1], [0, 0, 1, 1]⟩]⟩,
  -- 10: an electron, and two photons without mass and an electron
⟨4, 0, [⟨0, 0, [0, 1, 0, 0], [0, 1, 0, 0]⟩, ⟨0, 0, [0, 0, 1, 0], [0, 0, 1, 0]⟩, ⟨1, 0, [1, 0, 0,
  1], [1, 0, 0, 1]⟩, ⟨1, 0, [0, 1, 1, 1], [0, 1, 1, 1]⟩]⟩]⟩

theorem far_sq (t : ℝ) : far.sq t = -1 := by simp [Prob.sq, far]

end QED.FourLoop.SetThree.Num

end

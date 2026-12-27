/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CtRed.Basic

/-!
# Relations of the sectors of the factors

The relations by integration by parts (`mo`, `mt`), the changes of the momenta (`ro`, `rt`) and
the sets of vanishing labels (`zo`, `zt`), for the sectors of `probOne` and `probTwo`.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.ThreeLoopE QED.ThreeLoopE.SetECert QED.Algebra.IBPCert
open QED.Algebra.CompactCert

namespace QED.FourLoop.SetThree.Num.CtRed

/-- A relation by integration by parts. -/
def mo0 : probOne.Mov := ⟨⟨0, 0, 0, [⟨[(0, 2)], 0, 0, 0⟩, ⟨[(0, 1), (1, 1)], -1, -1, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mo1 : probOne.Mov := ⟨⟨0, 0, 1, [⟨[(0, -1), (1, 1)], -1, -1, 0⟩, ⟨[(0, -1), (1, 1)], 1, -1,
  0⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mo2 : probOne.Mov := ⟨⟨1, 0, 0, [⟨[(0, 2)], 0, 0, -2⟩, ⟨[(0, 1), (1, 1)], -1, -1, -1⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mo3 : probOne.Mov := ⟨⟨1, 0, 1, [⟨[(0, -1), (1, 1)], -1, -1, 1⟩, ⟨[(0, -1), (1, 1)], 1, -1,
  1⟩]⟩, by decide +kernel⟩

/-- A set of vanishing labels. -/
def zo0 : probOne.Zer := ⟨⟨0, 0, [], [1], [1], 1, [[1]]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt0 : probTwo.Mov := ⟨⟨1, 0, 0, [⟨[(0, 2)], 0, 0, -2⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (2, 1)], -1,
  -1, -1⟩, ⟨[(0, 1), (3, 1), (4, -1)], 0, 0, -1⟩, ⟨[], 0, 0, 0⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt1 : probTwo.Mov := ⟨⟨1, 0, 2, [⟨[(0, -1), (2, 1)], -1, -1, 1⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1), (2,
  1)], 1, -1, 1⟩, ⟨[(0, -1), (1, -1), (2, 1), (4, 1)], 0, -2, 1⟩, ⟨[], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt10 : probTwo.Mov := ⟨⟨5, 0, 1, [⟨[(0, -1), (1, -1), (4, 1)], 0, 0, 1⟩, ⟨[], 0, 0, 0⟩, ⟨[(1,
  -1), (2, -1), (3, 1)], 0, 0, 1⟩, ⟨[(1, 1), (2, -1), (3, 1)], 0, 0, -1⟩, ⟨[(0, -1), (1, 1), (4,
  1)], 0, 0, -1⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt11 : probTwo.Mov := ⟨⟨5, 0, 2, [⟨[(0, -1), (2, 1)], -1, -1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1),
  (2, 1)], 1, -1, 0⟩, ⟨[(3, 1), (4, -1)], 1, -1, 0⟩, ⟨[(3, 1), (4, -1)], -1, -1, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt12 : probTwo.Mov := ⟨⟨5, 1, 0, [⟨[], 0, 0, 0⟩, ⟨[(0, -1), (1, -1), (4, 1)], 0, 0, 1⟩, ⟨[],
  0, 0, 0⟩, ⟨[(1, -1), (2, 1), (4, 1)], -1, -1, 1⟩, ⟨[(0, 1), (1, -1), (4, 1)], 0, 0, 1⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt13 : probTwo.Mov := ⟨⟨5, 1, 1, [⟨[], 0, 0, 0⟩, ⟨[(1, 2)], 0, 0, -2⟩, ⟨[], 0, 0, 0⟩, ⟨[(1,
  1), (2, -1), (3, 1)], 0, 0, -1⟩, ⟨[(0, -1), (1, 1), (4, 1)], 0, 0, -1⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt14 : probTwo.Mov := ⟨⟨5, 1, 2, [⟨[], 0, 0, 0⟩, ⟨[(0, 1), (2, -1), (3, 1), (4, -1)], 0, 0,
  0⟩, ⟨[], 0, 0, 0⟩, ⟨[(3, 1), (4, -1)], 1, -1, 0⟩, ⟨[(3, 1), (4, -1)], -1, -1, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt15 : probTwo.Mov := ⟨⟨1, 0, 1, [⟨[(2, -1), (3, 1), (4, -1)], 1, 1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1,
  -1), (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(1, 1), (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt16 : probTwo.Mov := ⟨⟨2, 1, 1, [⟨[], 0, 0, 0⟩, ⟨[(1, 2)], 0, 0, -2⟩, ⟨[], 0, 0, 0⟩, ⟨[(1,
  1), (2, -1), (3, 1)], 0, 0, -1⟩, ⟨[(1, 1), (4, 1)], -1, -1, -1⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt17 : probTwo.Mov := ⟨⟨4, 0, 1, [⟨[(0, -1), (1, -1), (4, 1)], 0, 0, 1⟩, ⟨[], 0, 0, 0⟩, ⟨[(1,
  -1), (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(1, 1), (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(0, -1), (1, 1), (4,
  1)], 0, 0, 1⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt18 : probTwo.Mov := ⟨⟨4, 0, 2, [⟨[(0, -1), (2, 1)], -1, -1, 1⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1),
  (2, 1)], 1, -1, 1⟩, ⟨[(3, 1), (4, -1)], 1, -1, 0⟩, ⟨[(3, 1), (4, -1)], -1, -1, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt19 : probTwo.Mov := ⟨⟨4, 1, 2, [⟨[], 0, 0, 0⟩, ⟨[(0, 1), (2, -1), (3, 1), (4, -1)], 0, 0,
  -1⟩, ⟨[], 0, 0, 0⟩, ⟨[(3, 1), (4, -1)], 1, -1, 0⟩, ⟨[(3, 1), (4, -1)], -1, -1, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt2 : probTwo.Mov := ⟨⟨1, 1, 0, [⟨[], 0, 0, 0⟩, ⟨[(2, -1), (3, 1), (4, -1)], 1, 1, 0⟩, ⟨[], 0,
  0, 0⟩, ⟨[(0, 1), (3, 1), (4, -1)], 0, 0, -1⟩, ⟨[(0, -1), (3, 1), (4, -1)], 0, 0, 1⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt20 : probTwo.Mov := ⟨⟨2, 0, 1, [⟨[(2, -1), (3, 1), (4, -1)], 1, 1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1,
  -1), (2, -1), (3, 1)], 0, 0, 1⟩, ⟨[(1, 1), (2, -1), (3, 1)], 0, 0, -1⟩, ⟨[], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt21 : probTwo.Mov := ⟨⟨2, 0, 2, [⟨[(0, -1), (2, 1)], -1, -1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1),
  (2, 1)], 1, -1, 0⟩, ⟨[(0, -1), (1, -1), (2, 1), (4, 1)], 0, -2, 1⟩, ⟨[], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt22 : probTwo.Mov := ⟨⟨2, 1, 0, [⟨[], 0, 0, 0⟩, ⟨[(2, -1), (3, 1), (4, -1)], 1, 1, 0⟩, ⟨[],
  0, 0, 0⟩, ⟨[(0, 1), (3, 1), (4, -1)], 0, 0, 0⟩, ⟨[(0, -1), (3, 1), (4, -1)], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt23 : probTwo.Mov := ⟨⟨2, 1, 2, [⟨[], 0, 0, 0⟩, ⟨[(1, -1), (4, 1)], -1, -1, 1⟩, ⟨[], 0, 0,
  0⟩, ⟨[(0, -1), (1, -1), (2, 1), (4, 1)], 0, -2, 1⟩, ⟨[(1, -1), (4, 1)], 1, -1, 1⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt24 : probTwo.Mov := ⟨⟨0, 0, 0, [⟨[(0, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (2, 1)], -1,
  -1, 0⟩, ⟨[(0, 1), (3, 1), (4, -1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt25 : probTwo.Mov := ⟨⟨0, 0, 1, [⟨[(2, -1), (3, 1), (4, -1)], 1, 1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1,
  -1), (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(1, 1), (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt26 : probTwo.Mov := ⟨⟨0, 0, 2, [⟨[(0, -1), (2, 1)], -1, -1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1),
  (2, 1)], 1, -1, 0⟩, ⟨[(0, -1), (1, -1), (2, 1), (4, 1)], 0, -2, 0⟩, ⟨[], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt27 : probTwo.Mov := ⟨⟨0, 1, 0, [⟨[], 0, 0, 0⟩, ⟨[(2, -1), (3, 1), (4, -1)], 1, 1, 0⟩, ⟨[],
  0, 0, 0⟩, ⟨[(0, 1), (3, 1), (4, -1)], 0, 0, 0⟩, ⟨[(0, -1), (3, 1), (4, -1)], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt28 : probTwo.Mov := ⟨⟨0, 1, 1, [⟨[], 0, 0, 0⟩, ⟨[(1, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1, 1),
  (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(1, 1), (4, 1)], -1, -1, 0⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt29 : probTwo.Mov := ⟨⟨3, 0, 0, [⟨[(0, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (2, 1)], -1,
  -1, 0⟩, ⟨[(1, -1), (2, 1), (4, 1)], -1, -1, 0⟩, ⟨[(0, 1), (1, -1), (4, 1)], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt3 : probTwo.Mov := ⟨⟨1, 1, 1, [⟨[], 0, 0, 0⟩, ⟨[(1, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1, 1),
  (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(1, 1), (4, 1)], -1, -1, 0⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt30 : probTwo.Mov := ⟨⟨3, 0, 1, [⟨[(0, -1), (1, -1), (4, 1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1,
  -1), (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(1, 1), (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(0, -1), (1, 1), (4,
  1)], 0, 0, 0⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt31 : probTwo.Mov := ⟨⟨3, 0, 2, [⟨[(0, -1), (2, 1)], -1, -1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1),
  (2, 1)], 1, -1, 0⟩, ⟨[(3, 1), (4, -1)], 1, -1, 0⟩, ⟨[(3, 1), (4, -1)], -1, -1, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt32 : probTwo.Mov := ⟨⟨3, 1, 0, [⟨[], 0, 0, 0⟩, ⟨[(0, -1), (1, -1), (4, 1)], 0, 0, 0⟩, ⟨[],
  0, 0, 0⟩, ⟨[(1, -1), (2, 1), (4, 1)], -1, -1, 0⟩, ⟨[(0, 1), (1, -1), (4, 1)], 0, 0, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt33 : probTwo.Mov := ⟨⟨3, 1, 1, [⟨[], 0, 0, 0⟩, ⟨[(1, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1, 1),
  (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(0, -1), (1, 1), (4, 1)], 0, 0, 0⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt34 : probTwo.Mov := ⟨⟨3, 1, 2, [⟨[], 0, 0, 0⟩, ⟨[(0, 1), (2, -1), (3, 1), (4, -1)], 0, 0,
  0⟩, ⟨[], 0, 0, 0⟩, ⟨[(3, 1), (4, -1)], 1, -1, 0⟩, ⟨[(3, 1), (4, -1)], -1, -1, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt35 : probTwo.Mov := ⟨⟨0, 1, 2, [⟨[], 0, 0, 0⟩, ⟨[(1, -1), (4, 1)], -1, -1, 0⟩, ⟨[], 0, 0,
  0⟩, ⟨[(0, -1), (1, -1), (2, 1), (4, 1)], 0, -2, 0⟩, ⟨[(1, -1), (4, 1)], 1, -1, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt4 : probTwo.Mov := ⟨⟨1, 1, 2, [⟨[], 0, 0, 0⟩, ⟨[(1, -1), (4, 1)], -1, -1, 0⟩, ⟨[], 0, 0, 0⟩,
  ⟨[(0, -1), (1, -1), (2, 1), (4, 1)], 0, -2, 1⟩, ⟨[(1, -1), (4, 1)], 1, -1, 0⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt5 : probTwo.Mov := ⟨⟨2, 0, 0, [⟨[(0, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (2, 1)], -1,
  -1, 0⟩, ⟨[(0, 1), (3, 1), (4, -1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt6 : probTwo.Mov := ⟨⟨4, 0, 0, [⟨[(0, 2)], 0, 0, -2⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (2, 1)], -1,
  -1, -1⟩, ⟨[(1, -1), (2, 1), (4, 1)], -1, -1, 0⟩, ⟨[(0, 1), (1, -1), (4, 1)], 0, 0, -1⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt7 : probTwo.Mov := ⟨⟨4, 1, 0, [⟨[], 0, 0, 0⟩, ⟨[(0, -1), (1, -1), (4, 1)], 0, 0, 1⟩, ⟨[], 0,
  0, 0⟩, ⟨[(1, -1), (2, 1), (4, 1)], -1, -1, 0⟩, ⟨[(0, 1), (1, -1), (4, 1)], 0, 0, -1⟩]⟩,
  by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt8 : probTwo.Mov := ⟨⟨4, 1, 1, [⟨[], 0, 0, 0⟩, ⟨[(1, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1, 1),
  (2, -1), (3, 1)], 0, 0, 0⟩, ⟨[(0, -1), (1, 1), (4, 1)], 0, 0, 1⟩]⟩, by decide +kernel⟩

/-- A relation by integration by parts. -/
def mt9 : probTwo.Mov := ⟨⟨5, 0, 0, [⟨[(0, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (2, 1)], -1,
  -1, 0⟩, ⟨[(1, -1), (2, 1), (4, 1)], -1, -1, 1⟩, ⟨[(0, 1), (1, -1), (4, 1)], 0, 0, 1⟩]⟩,
  by decide +kernel⟩

/-- A change of the momenta. -/
def rt0 : probTwo.Route := ⟨⟨1, 4, [.kept 0, .kept 1, .kept 2, .kept 3, .lin ⟨[(0, 1), (1, 1), (2,
  -1), (3, 1), (4, -1)], 1, 1, -1⟩], [0, 1, 2, 3], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0], [0,
  1]], [([1, 0, 0], [1, 0, 0]), ([0, 1, 0], [0, 1, 0]), ([1, 0, 1], [1, 0, 1]), ([1, 1, 1], [1, 1,
  1]), ([1, 1, 0], [1, 1, 0])]⟩, by decide +kernel⟩

/-- A change of the momenta. -/
def rt1 : probTwo.Route := ⟨⟨2, 1, [.kept 1, .kept 0, .kept 4, .kept 3, .kept 2], [1, 0, 4, 3, 2],
  [[0, 1, 0], [1, 0, 0], [0, 0, 1]], [[0, 1], [1, 0]], [([0, 1, 0], [0, 1, 0]), ([1, 0, 0], [1, 0,
  0]), ([0, 1, 1], [0, 1, 1]), ([1, 1, 1], [1, 1, 1]), ([1, 0, 1], [1, 0, 1])]⟩,
  by decide +kernel⟩

/-- A change of the momenta. -/
def rt2 : probTwo.Route := ⟨⟨2, 5, [.kept 0, .kept 1, .kept 2, .kept 3, .lin ⟨[(0, 1), (1, 1), (2,
  -1), (3, 1), (4, -1)], 1, 1, -1⟩], [0, 1, 2, 3], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0], [0,
  1]], [([1, 0, 0], [1, 0, 0]), ([0, 1, 0], [0, 1, 0]), ([1, 0, 1], [1, 0, 1]), ([1, 1, 1], [1, 1,
  1]), ([1, 1, 0], [1, 1, 0])]⟩, by decide +kernel⟩

/-- A change of the momenta. -/
def rt3 : probTwo.Route := ⟨⟨0, 0, [.kept 1, .kept 0, .kept 4, .kept 3, .kept 2], [1, 0, 4, 3, 2],
  [[0, 1, 0], [1, 0, 0], [0, 0, 1]], [[0, 1], [1, 0]], [([0, 1, 0], [0, 1, 0]), ([1, 0, 0], [1, 0,
  0]), ([0, 1, 1], [0, 1, 1]), ([1, 1, 1], [1, 1, 1]), ([1, 0, 1], [1, 0, 1])]⟩,
  by decide +kernel⟩

/-- A change of the momenta. -/
def rt4 : probTwo.Route := ⟨⟨0, 3, [.kept 0, .kept 1, .kept 2, .kept 3, .lin ⟨[(0, 1), (1, 1), (2,
  -1), (3, 1), (4, -1)], 1, 1, 0⟩], [0, 1, 2, 3], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[1, 0], [0,
  1]], [([1, 0, 0], [1, 0, 0]), ([0, 1, 0], [0, 1, 0]), ([1, 0, 1], [1, 0, 1]), ([1, 1, 1], [1, 1,
  1]), ([1, 1, 0], [1, 1, 0])]⟩, by decide +kernel⟩

/-- A change of the momenta. -/
def rt5 : probTwo.Route := ⟨⟨0, 3, [.kept 1, .kept 0, .lin ⟨[(0, 1), (1, 1), (2, -1), (3, 1), (4,
  -1)], 1, 1, 0⟩, .kept 3, .kept 2], [1, 0, 4, 3], [[0, 1, 0], [1, 0, 0], [0, 0, 1]], [[0, 1], [1,
  0]], [([0, 1, 0], [0, 1, 0]), ([1, 0, 0], [1, 0, 0]), ([0, 1, 1], [0, 1, 1]), ([1, 1, 1], [1, 1,
  1]), ([1, 1, 0], [1, 1, 0])]⟩, by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt0 : probTwo.Zer := ⟨⟨1, 1, [0, 2], [3, 4], [0, 1], -1, [[0, -1, 0], [-1, 0, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt1 : probTwo.Zer := ⟨⟨1, 1, [3], [0, 2, 4], [1, -1], -1, [[1, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt10 : probTwo.Zer := ⟨⟨2, 0, [4], [1, 2, 3], [1, 0], 1, [[1, 0], [0, 1]]⟩, by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt11 : probTwo.Zer := ⟨⟨4, 1, [0], [2, 3, 4], [0, 1], -1, [[0, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt12 : probTwo.Zer := ⟨⟨4, 1, [3], [0, 2, 4], [1, -1], -1, [[1, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt13 : probTwo.Zer := ⟨⟨4, 0, [3], [0, 1, 2, 4], [1, -1], 1, [[1, 0], [-1, 1]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt14 : probTwo.Zer := ⟨⟨5, 0, [1], [2, 3, 4], [1, 0], 1, [[1, 0], [0, 1]]⟩, by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt15 : probTwo.Zer := ⟨⟨5, 1, [2], [0, 1, 3, 4], [0, 1], -1, [[0, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt16 : probTwo.Zer := ⟨⟨1, 1, [0], [2, 3, 4], [0, 1], -1, [[0, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt17 : probTwo.Zer := ⟨⟨1, 0, [3], [0, 1, 2, 4], [1, -1], 1, [[1, 0], [-1, 1]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt18 : probTwo.Zer := ⟨⟨0, 1, [0, 2], [3, 4], [0, 1], -1, [[0, -1, 0], [-1, 0, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt19 : probTwo.Zer := ⟨⟨0, 0, [1, 4], [2, 3], [1, 0], 1, [[1, 0, 0], [0, 1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt2 : probTwo.Zer := ⟨⟨2, 0, [1, 4], [2, 3], [1, 0], 1, [[1, 0, 0], [0, 1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt20 : probTwo.Zer := ⟨⟨3, 0, [1], [2, 3, 4], [1, 0], 1, [[1, 0], [0, 1]]⟩, by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt21 : probTwo.Zer := ⟨⟨3, 1, [0, 2], [3, 4], [0, 1], -1, [[0, -1, 0], [-1, 0, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt22 : probTwo.Zer := ⟨⟨3, 0, [3], [1, 2, 4], [1, -1], 1, [[1, 0], [-1, 1]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt23 : probTwo.Zer := ⟨⟨3, 1, [2], [0, 3, 4], [0, 1], -1, [[0, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt24 : probTwo.Zer := ⟨⟨3, 1, [3], [0, 2, 4], [1, -1], -1, [[1, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt25 : probTwo.Zer := ⟨⟨3, 0, [3], [1, 2, 4], [1, -1], 1, [[1, 0], [-1, 1]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt26 : probTwo.Zer := ⟨⟨0, 0, [3], [1, 2, 4], [1, -1], 1, [[1, 0], [-1, 1]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt27 : probTwo.Zer := ⟨⟨0, 0, [4], [1, 2, 3], [1, 0], 1, [[1, 0], [0, 1]]⟩, by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt28 : probTwo.Zer := ⟨⟨0, 1, [2], [0, 3, 4], [0, 1], -1, [[0, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt29 : probTwo.Zer := ⟨⟨0, 1, [3], [0, 2, 4], [1, -1], -1, [[1, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt3 : probTwo.Zer := ⟨⟨4, 1, [0, 2], [3, 4], [0, 1], -1, [[0, -1, 0], [-1, 0, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt4 : probTwo.Zer := ⟨⟨4, 1, [2], [0, 3, 4], [0, 1], -1, [[0, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt5 : probTwo.Zer := ⟨⟨5, 0, [1], [2, 3, 4], [1, 0], 1, [[1, 0], [0, 1]]⟩, by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt6 : probTwo.Zer := ⟨⟨5, 0, [3], [1, 2, 4], [1, -1], 1, [[1, 0], [-1, 1]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt7 : probTwo.Zer := ⟨⟨5, 0, [3], [1, 2, 4], [1, -1], 1, [[1, 0], [-1, 1]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt8 : probTwo.Zer := ⟨⟨1, 1, [2], [0, 3, 4], [0, 1], -1, [[0, -1], [-1, 0]]⟩,
  by decide +kernel⟩

/-- A set of vanishing labels. -/
def zt9 : probTwo.Zer := ⟨⟨2, 0, [3], [1, 2, 4], [1, -1], 1, [[1, 0], [-1, 1]]⟩,
  by decide +kernel⟩

end QED.FourLoop.SetThree.Num.CtRed

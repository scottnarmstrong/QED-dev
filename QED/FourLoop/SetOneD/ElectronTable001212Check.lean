/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronTable001212
public import QED.FourLoop.SetOneD.ElectronCheck
import Mathlib.Tactic.IntervalCases

/-!
# The checks of the table of the word 001212

`crit` is the list of the sets of items whose rays need a cancellation between the terms of the
table `data`, with the classes of the terms on these rays. `rays` contains the tables of these rays:
the orders of the polynomials, the masks of the monomials of least order, the orders of the atoms,
and the representatives of the atoms. The kernel evaluates the checks of `ElectronCheck`, and
`braidOK` says that the conditions on the table hold on the rays of all sets.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast
open QED.FourLoop.QuenchedLoop.Electron.Check

namespace QED.FourLoop.QuenchedLoop.Electron.W001212

/-- The sets whose rays need a cancellation, with the classes of the terms. -/
def crit : List (ℕ × List (List ℕ)) :=
  [(17, [[0], [1], [2, 4], [3, 5]]), (49, [[0, 1], [2, 4], [3, 5]]), (66, [[0], [1, 4], [2, 5],
  [3]]), (98, [[0, 3], [1, 4], [2, 5]]), (115, [[0, 2], [1, 4], [3, 5]])]

/-- The ray of the set 17. -/
def r0 : Ray :=
  ⟨[2, 0, 0, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 0,
  2, 0, 2], [1, 85137, 2449, 55, 127, 1, 31, 15, 7, 9, 3, 10825, 15, 111, 7, 23, 29, 3, 63, 3, 63,
  5333, 1828863, 1365, 262143], [0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2], [1, 2, 3,
  4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 12, 5, 3, 4, 13, 14, 22, 23, 24, 12, 26, 27, 28, 29,
  30, 31, 32, 33, 34, 35, 36, 37, 22, 39, 40, 27, 42, 29, 37, 31, 32, 33, 48, 40, 42], [[0], [1],
  [2, 4], [3, 5]]⟩

/-- The ray of the set 49. -/
def r1 : Ray :=
  ⟨[2, 0, 0, 0, 2, 2, 0, 0, 0], [0, 2, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 2, 2, 2,
  2, 2, 2], [1, 3444047283, 10108851, 51, 127, 7, 31, 15, 7, 187, 3, 15400667, 15, 111, 5, 23, 29,
  3, 63, 3, 63, 2097151, 1745877, 262143, 240597], [0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, 0, 0,
  2, 2, 2], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 12, 5, 3, 4, 13, 14, 22, 23, 24,
  12, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 22, 39, 40, 27, 42, 29, 37, 31, 32, 33, 48,
  40, 42], [[0, 1], [2, 4], [3, 5]]⟩

/-- The ray of the set 66. -/
def r2 : Ray :=
  ⟨[0, 2, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2,
  0, 2, 0], [1, 44565060, 344132, 61, 111, 7, 23, 29, 7, 68, 3, 1376548, 23, 127, 2, 31, 15, 3,
  63, 3, 63, 1834367, 87082, 262143, 21546], [0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2,
  2, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0,
  0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 15, 8, 24, 25,
  26, 19, 28, 20, 30, 31, 32, 33, 34, 35, 36, 21, 2, 8, 9, 4, 10, 13, 14, 45, 17, 18, 26, 28, 30],
  [[0], [1, 4], [2, 5], [3]]⟩

/-- The ray of the set 98. -/
def r3 : Ray :=
  ⟨[0, 2, 0, 0, 0, 2, 2, 0, 0], [0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2,
  2, 2, 2], [1, 3892220774, 13628006, 57, 111, 6, 23, 29, 7, 246, 3, 16766390, 23, 127, 7, 31, 15,
  3, 63, 3, 63, 1829162, 2097151, 260778, 262143], [0, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2,
  0, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2,
  0, 0, 0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 15, 8, 24,
  25, 26, 19, 28, 20, 30, 31, 32, 33, 34, 35, 36, 21, 2, 8, 9, 4, 10, 13, 14, 45, 17, 18, 26, 28,
  30], [[0, 3], [1, 4], [2, 5]]⟩

/-- The ray of the set 115. -/
def r4 : Ray :=
  ⟨[2, 2, 0, 0, 2, 2, 2, 0, 0], [0, 4, 4, 0, 2, 2, 2, 0, 0, 4, 0, 4, 0, 2, 2, 2, 0, 2, 2, 2, 2, 4,
  4, 4, 4], [1, 3352287223, 9337591, 49, 111, 7, 23, 13, 7, 255, 3, 16777215, 7, 111, 7, 23, 13,
  3, 63, 3, 63, 1834367, 1828863, 262143, 262143], [0, 4, 4, 4, 4, 4, 4, 2, 4, 4, 2, 2, 4, 4, 2,
  0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 4, 0, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 16, 17, 18, 4, 13, 14, 2, 8, 11,
  12, 26, 4, 9, 13, 10, 31, 5, 3, 34, 7, 6, 14, 2, 39, 40, 4, 42, 13, 14, 45, 17, 18, 48, 40, 42],
  [[0, 2], [1, 4], [3, 5]]⟩

/-- The rays of the sets in `crit`. -/
def rays : List Ray := [r0, r1, r2, r3, r4]

theorem wf : data.wfOK 9 = true := by
  decide +kernel

theorem exch_used : ((used data).dedup.all fun k => exch (data.p k)) = true := by
  decide +kernel

theorem side_ok : side data rays crit = true := by
  decide +kernel

theorem ray0 :
    (data.rayF r0 && rayVF data r0 && data.margOK 1 6 1 34 r0) = true := by
  decide +kernel

theorem ray1 :
    (data.rayF r1 && rayVF data r1 && data.margOK 1 6 1 34 r1) = true := by
  decide +kernel

theorem ray2 :
    (data.rayF r2 && rayVF data r2 && data.margOK 1 6 1 34 r2) = true := by
  decide +kernel

theorem ray3 :
    (data.rayF r3 && rayVF data r3 && data.margOK 1 6 1 34 r3) = true := by
  decide +kernel

theorem ray4 :
    (data.rayF r4 && rayVF data r4 && data.margOK 1 6 1 34 r4) = true := by
  decide +kernel

theorem free0 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 0 + k) ||
    64 * 0 + k == 0 || 64 * 0 + k == 1023 || triv data (64 * 0 + k)) = true := by
  decide +kernel

theorem free1 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 1 + k) ||
    64 * 1 + k == 0 || 64 * 1 + k == 1023 || triv data (64 * 1 + k)) = true := by
  decide +kernel

theorem free2 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 2 + k) ||
    64 * 2 + k == 0 || 64 * 2 + k == 1023 || triv data (64 * 2 + k)) = true := by
  decide +kernel

theorem free3 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 3 + k) ||
    64 * 3 + k == 0 || 64 * 3 + k == 1023 || triv data (64 * 3 + k)) = true := by
  decide +kernel

theorem free4 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 4 + k) ||
    64 * 4 + k == 0 || 64 * 4 + k == 1023 || triv data (64 * 4 + k)) = true := by
  decide +kernel

theorem free5 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 5 + k) ||
    64 * 5 + k == 0 || 64 * 5 + k == 1023 || triv data (64 * 5 + k)) = true := by
  decide +kernel

theorem free6 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 6 + k) ||
    64 * 6 + k == 0 || 64 * 6 + k == 1023 || triv data (64 * 6 + k)) = true := by
  decide +kernel

theorem free7 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 7 + k) ||
    64 * 7 + k == 0 || 64 * 7 + k == 1023 || triv data (64 * 7 + k)) = true := by
  decide +kernel

theorem free8 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 8 + k) ||
    64 * 8 + k == 0 || 64 * 8 + k == 1023 || triv data (64 * 8 + k)) = true := by
  decide +kernel

theorem free9 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 9 + k) ||
    64 * 9 + k == 0 || 64 * 9 + k == 1023 || triv data (64 * 9 + k)) = true := by
  decide +kernel

theorem free10 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 10 + k) ||
    64 * 10 + k == 0 || 64 * 10 + k == 1023 || triv data (64 * 10 + k)) = true := by
  decide +kernel

theorem free11 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 11 + k) ||
    64 * 11 + k == 0 || 64 * 11 + k == 1023 || triv data (64 * 11 + k)) = true := by
  decide +kernel

theorem free12 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 12 + k) ||
    64 * 12 + k == 0 || 64 * 12 + k == 1023 || triv data (64 * 12 + k)) = true := by
  decide +kernel

theorem free13 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 13 + k) ||
    64 * 13 + k == 0 || 64 * 13 + k == 1023 || triv data (64 * 13 + k)) = true := by
  decide +kernel

theorem free14 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 14 + k) ||
    64 * 14 + k == 0 || 64 * 14 + k == 1023 || triv data (64 * 14 + k)) = true := by
  decide +kernel

theorem free15 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 15 + k) ||
    64 * 15 + k == 0 || 64 * 15 + k == 1023 || triv data (64 * 15 + k)) = true := by
  decide +kernel

theorem group0 : ((List.range 1023).all (grp data 17 [[0], [1], [2, 4], [3, 5]])) = true := by
  decide +kernel

theorem group1 : ((List.range 1023).all (grp data 49 [[0, 1], [2, 4], [3, 5]])) = true := by
  decide +kernel

theorem group2 : ((List.range 1023).all (grp data 66 [[0], [1, 4], [2, 5], [3]])) = true := by
  decide +kernel

theorem group3 : ((List.range 1023).all (grp data 98 [[0, 3], [1, 4], [2, 5]])) = true := by
  decide +kernel

theorem group4 : ((List.range 1023).all (grp data 115 [[0, 2], [1, 4], [3, 5]])) = true := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 0 to 63. -/
def s0 : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170,
  0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170,
  0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0)]

theorem sign0 : ((List.range 64).map fun k => sgnT data (64 * 0 + k)) = s0 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 64 to 127. -/
def s1 : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170,
  0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170,
  0), (170, 0), (170, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0)]

theorem sign1 : ((List.range 64).map fun k => sgnT data (64 * 1 + k)) = s1 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 128 to 191. -/
def s2 : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (128, 0), (160, 0),
  (136, 0), (168, 0), (170, 0), (170, 0), (170, 0), (234, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (170, 0), (170, 0), (170, 0), (170, 0), (160, 0), (160, 0), (170, 0), (170, 0), (170, 0), (170,
  0), (186, 0), (250, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0),
  (128, 0), (160, 0), (136, 0), (170, 0), (170, 0), (170, 0), (170, 0), (234, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (160, 0), (160, 0), (170, 0), (170, 0),
  (170, 0), (170, 0), (186, 0), (250, 0)]

theorem sign2 : ((List.range 64).map fun k => sgnT data (64 * 2 + k)) = s2 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 192 to 255. -/
def s3 : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (136, 0), (170, 0),
  (136, 0), (170, 0), (170, 0), (174, 0), (170, 0), (238, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (170, 0), (170, 0), (170, 0), (170, 0), (168, 0), (170, 0), (170, 0), (170, 0), (170, 0), (174,
  0), (186, 0), (254, 0), (0, 0), (0, 0), (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0),
  (136, 0), (170, 0), (136, 0), (170, 0), (170, 0), (174, 0), (170, 0), (238, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (170, 0), (170, 0), (170, 0), (170, 0), (170, 0), (170, 0), (170, 0), (170, 0),
  (171, 0), (175, 0), (187, 0), (255, 0)]

theorem sign3 : ((List.range 64).map fun k => sgnT data (64 * 3 + k)) = s3 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 256 to 319. -/
def s4 : List (ℕ × ℕ) :=
  [(0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0,
  170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0,
  170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem sign4 : ((List.range 64).map fun k => sgnT data (64 * 4 + k)) = s4 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 320 to 383. -/
def s5 : List (ℕ × ℕ) :=
  [(0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0,
  170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0,
  170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem sign5 : ((List.range 64).map fun k => sgnT data (64 * 5 + k)) = s5 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 384 to 447. -/
def s6 : List (ℕ × ℕ) :=
  [(0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 42), (0, 10), (0,
  34), (0, 2), (0, 0), (0, 0), (0, 0), (64, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (16, 0), (80, 0), (0,
  170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 42), (0, 10), (0, 34),
  (0, 0), (0, 0), (0, 0), (0, 0), (64, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (16, 0), (80, 0)]

theorem sign6 : ((List.range 64).map fun k => sgnT data (64 * 6 + k)) = s6 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 448 to 511. -/
def s7 : List (ℕ × ℕ) :=
  [(0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 34), (0, 0), (0,
  34), (0, 0), (0, 0), (4, 0), (0, 0), (68, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (16, 0), (84, 0), (0,
  170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 34), (0, 0), (0, 34),
  (0, 0), (0, 0), (4, 0), (0, 0), (68, 0), (0, 170), (0, 170), (0, 170), (0, 170), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (5, 0), (17, 0), (85, 0)]

theorem sign7 : ((List.range 64).map fun k => sgnT data (64 * 7 + k)) = s7 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 512 to 575. -/
def s8 : List (ℕ × ℕ) :=
  [(0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (0, 85), (0,
  85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (0, 85), (0, 85), (0, 85),
  (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (0, 85), (0, 85), (0, 85), (0, 85), (170,
  85), (170, 85), (170, 85), (170, 85), (0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85),
  (170, 85), (170, 85), (0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170,
  85), (0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (0, 85),
  (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85)]

theorem sign8 : ((List.range 64).map fun k => sgnT data (64 * 8 + k)) = s8 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 576 to 639. -/
def s9 : List (ℕ × ℕ) :=
  [(0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (0, 85), (0,
  85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (0, 85), (0, 85), (0, 85),
  (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (0, 85), (0, 85), (0, 85), (0, 85), (170,
  85), (170, 85), (170, 85), (170, 85), (0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85),
  (170, 85), (170, 85), (0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170,
  85), (0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (0, 85),
  (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85)]

theorem sign9 : ((List.range 64).map fun k => sgnT data (64 * 9 + k)) = s9 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 640 to 703. -/
def s10 : List (ℕ × ℕ) :=
  [(0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (128, 85),
  (160, 85), (136, 85), (168, 85), (170, 85), (170, 85), (170, 85), (170, 21), (0, 85), (0, 85),
  (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (160, 85), (160, 85), (170, 85),
  (170, 85), (170, 85), (170, 85), (170, 69), (170, 5), (0, 85), (0, 85), (0, 85), (0, 85), (170,
  85), (170, 85), (170, 85), (170, 85), (128, 85), (160, 85), (136, 85), (170, 85), (170, 85),
  (170, 85), (170, 85), (170, 21), (0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170,
  85), (170, 85), (160, 85), (160, 85), (170, 85), (170, 85), (170, 85), (170, 85), (170, 69),
  (170, 5)]

theorem sign10 : ((List.range 64).map fun k => sgnT data (64 * 10 + k)) = s10 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 704 to 767. -/
def s11 : List (ℕ × ℕ) :=
  [(0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (136, 85),
  (170, 85), (136, 85), (170, 85), (170, 85), (170, 81), (170, 85), (170, 17), (0, 85), (0, 85),
  (0, 85), (0, 85), (170, 85), (170, 85), (170, 85), (170, 85), (168, 85), (170, 85), (170, 85),
  (170, 85), (170, 85), (170, 81), (170, 69), (170, 1), (0, 85), (0, 85), (0, 85), (0, 85), (170,
  85), (170, 85), (170, 85), (170, 85), (136, 85), (170, 85), (136, 85), (170, 85), (170, 85),
  (170, 81), (170, 85), (170, 17), (0, 85), (0, 85), (0, 85), (0, 85), (170, 85), (170, 85), (170,
  85), (170, 85), (170, 85), (170, 85), (170, 85), (170, 85), (170, 84), (170, 80), (170, 68),
  (170, 0)]

theorem sign11 : ((List.range 64).map fun k => sgnT data (64 * 11 + k)) = s11 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 768 to 831. -/
def s12 : List (ℕ × ℕ) :=
  [(0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255),
  (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255), (0, 255), (0, 255),
  (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85),
  (0, 85), (0, 85), (0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85),
  (0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255),
  (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255), (0, 255), (0, 255),
  (0, 85), (0, 85), (0, 85), (0, 85)]

theorem sign12 : ((List.range 64).map fun k => sgnT data (64 * 12 + k)) = s12 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 832 to 895. -/
def s13 : List (ℕ × ℕ) :=
  [(0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255),
  (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255), (0, 255), (0, 255),
  (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85),
  (0, 85), (0, 85), (0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85),
  (0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255),
  (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 255), (0, 255), (0, 255), (0, 255),
  (0, 85), (0, 85), (0, 85), (0, 85)]

theorem sign13 : ((List.range 64).map fun k => sgnT data (64 * 13 + k)) = s13 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 896 to 959. -/
def s14 : List (ℕ × ℕ) :=
  [(0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 127), (0, 95),
  (0, 119), (0, 87), (0, 85), (0, 85), (0, 85), (0, 21), (0, 255), (0, 255), (0, 255), (0, 255),
  (0, 85), (0, 85), (0, 85), (0, 85), (0, 95), (0, 95), (0, 85), (0, 85), (0, 85), (0, 85), (0,
  69), (0, 5), (0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0,
  127), (0, 95), (0, 119), (0, 85), (0, 85), (0, 85), (0, 85), (0, 21), (0, 255), (0, 255), (0,
  255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 95), (0, 95), (0, 85), (0, 85), (0, 85),
  (0, 85), (0, 69), (0, 5)]

theorem sign14 : ((List.range 64).map fun k => sgnT data (64 * 14 + k)) = s14 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 960 to 1023. -/
def s15 : List (ℕ × ℕ) :=
  [(0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 119), (0, 85),
  (0, 119), (0, 85), (0, 85), (0, 81), (0, 85), (0, 17), (0, 255), (0, 255), (0, 255), (0, 255),
  (0, 85), (0, 85), (0, 85), (0, 85), (0, 87), (0, 85), (0, 85), (0, 85), (0, 85), (0, 81), (0,
  69), (0, 1), (0, 255), (0, 255), (0, 255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0,
  119), (0, 85), (0, 119), (0, 85), (0, 85), (0, 81), (0, 85), (0, 17), (0, 255), (0, 255), (0,
  255), (0, 255), (0, 85), (0, 85), (0, 85), (0, 85), (0, 85), (0, 85), (0, 85), (0, 85), (0, 84),
  (0, 80), (0, 68), (0, 0)]

theorem sign15 : ((List.range 64).map fun k => sgnT data (64 * 15 + k)) = s15 := by
  decide +kernel

/-- The masks of the signs for all sets. -/
def signs : List (List (ℕ × ℕ)) :=
  [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem nest00 : nest (Tab.of signs.flatten) 8 0 0 = true := by
  decide +kernel

theorem nest01 : nest (Tab.of signs.flatten) 8 0 1 = true := by
  decide +kernel

theorem nest02 : nest (Tab.of signs.flatten) 8 0 2 = true := by
  decide +kernel

theorem nest03 : nest (Tab.of signs.flatten) 8 0 3 = true := by
  decide +kernel

theorem nest11 : nest (Tab.of signs.flatten) 8 1 1 = true := by
  decide +kernel

theorem nest13 : nest (Tab.of signs.flatten) 8 1 3 = true := by
  decide +kernel

theorem nest22 : nest (Tab.of signs.flatten) 8 2 2 = true := by
  decide +kernel

theorem nest23 : nest (Tab.of signs.flatten) 8 2 3 = true := by
  decide +kernel

theorem nest33 : nest (Tab.of signs.flatten) 8 3 3 = true := by
  decide +kernel

theorem sign : (let T := Tab.of ((List.range 1024).map fun b =>
    if b == 0 || b == 1023 then (0, 0) else sgn data (exs data) b); nest T 10 0 0) = true := by
  refine sign_of_rows signs rfl (fun i hi => ?_) ?_
  · interval_cases i
    exacts [sign0, sign1, sign2, sign3, sign4, sign5, sign6, sign7, sign8, sign9, sign10, sign11,
      sign12, sign13, sign14, sign15]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨nest00, nest01, nest02, nest03, nest11, nest13, nest22, nest23, nest33⟩

/-- **The conditions on the table of the word 001212 hold on all rays.** -/
theorem braidOK : BraidOK data (rayOf data rays crit) := by
  refine braidOK_of_checks wf exch_used side_ok ?_ (fun i hi => ?_) ?_ sign
  · simp only [rays, List.all_cons, List.all_nil, Bool.and_true,
      ray0, ray1, ray2, ray3, ray4]
  · interval_cases i
    exacts [free0, free1, free2, free3, free4, free5, free6, free7, free8, free9, free10, free11,
      free12, free13, free14, free15]
  · simp only [crit, List.all_cons, List.all_nil, Bool.and_true,
      group0, group1, group2, group3, group4]

end QED.FourLoop.QuenchedLoop.Electron.W001212

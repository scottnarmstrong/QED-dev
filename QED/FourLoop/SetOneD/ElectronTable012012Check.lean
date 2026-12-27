/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronTable012012
public import QED.FourLoop.SetOneD.ElectronCheck
import Mathlib.Tactic.IntervalCases

/-!
# The checks of the table of the word 012012

`crit` is the list of the sets of items whose rays need a cancellation between the terms of the
table `data`, with the classes of the terms on these rays. `rays` contains the tables of these rays:
the orders of the polynomials, the masks of the monomials of least order, the orders of the atoms,
and the representatives of the atoms. The kernel evaluates the checks of `ElectronCheck`, and
`braidOK` says that the conditions on the table hold on the rays of all sets.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast
open QED.FourLoop.QuenchedLoop.Electron.Check

namespace QED.FourLoop.QuenchedLoop.Electron.W012012

/-- The sets whose rays need a cancellation, with the classes of the terms. -/
def crit : List (ℕ × List (List ℕ)) :=
  [(123, [[0, 1], [2]]), (207, [[0, 2], [1]])]

/-- The ray of the set 123. -/
def r0 : Ray :=
  ⟨[2, 2, 0, 2, 2, 2, 2, 0, 0], [0, 4, 4, 0, 0, 4, 0, 0, 2, 2, 4, 2, 4, 4], [1, 36389609391,
  4413081322416, 33, 3, 4095, 1, 3, 3, 1467, 1, 15, 16777215, 3397591], [0, 4, 4, 4, 4, 4, 4, 2,
  4, 2, 4, 4, 2, 2, 4, 4, 0, 2, 2, 2, 2, 0, 0, 0, 4, 0, 2, 2, 2, 0, 2, 2], [1, 2, 3, 4, 5, 6, 7,
  8, 9, 10, 11, 12, 13, 14, 15, 16, 2, 10, 8, 13, 14, 15, 4, 16, 25, 26, 27, 28, 16, 30, 31, 32],
  [[0, 1], [2]]⟩

/-- The ray of the set 207. -/
def r1 : Ray :=
  ⟨[2, 2, 2, 2, 0, 0, 2, 2, 0], [0, 4, 4, 0, 2, 2, 4, 2, 0, 4, 0, 0, 4, 4], [1, 13804305915,
  310346004557, 12, 3, 1659, 1, 15, 3, 4095, 1, 3, 3567483, 16777215], [0, 4, 4, 4, 2, 4, 4, 4, 4,
  4, 4, 2, 2, 4, 4, 2, 4, 2, 2, 0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0], [1, 2, 3, 4, 5, 6, 7, 8,
  9, 10, 11, 12, 13, 14, 15, 16, 17, 10, 19, 20, 21, 22, 23, 24, 2, 13, 12, 5, 16, 10, 6, 9], [[0,
  2], [1]]⟩

/-- The rays of the sets in `crit`. -/
def rays : List Ray := [r0, r1]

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

theorem group0 : ((List.range 1023).all (grp data 123 [[0, 1], [2]])) = true := by
  decide +kernel

theorem group1 : ((List.range 1023).all (grp data 207 [[0, 2], [1]])) = true := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 0 to 63. -/
def s0 : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (0, 0), (0, 0), (8, 0), (8, 0), (8, 0), (8, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (8, 0), (8, 0), (8, 0), (8, 0), (32, 0), (32, 0), (32, 0), (32, 0), (40, 0), (40, 0), (40, 0),
  (40, 0), (32, 0), (32, 0), (32, 0), (32, 0), (42, 0), (42, 0), (42, 0), (42, 0), (32, 0), (32,
  0), (32, 0), (32, 0), (40, 0), (42, 0), (40, 0), (42, 0), (32, 0), (32, 0), (32, 0), (32, 0),
  (40, 0), (42, 0), (40, 0), (42, 0), (32, 0), (32, 0), (32, 0), (48, 0), (40, 0), (42, 0), (40,
  0), (58, 0), (32, 0), (32, 0), (32, 0), (48, 0), (42, 0), (42, 0), (42, 0), (58, 0)]

theorem sign0 : ((List.range 64).map fun k => sgnT data (64 * 0 + k)) = s0 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 64 to 127. -/
def s1 : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (0, 0), (0, 0), (8, 0), (8, 0), (8, 0), (8, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (8, 0), (8, 0), (8, 0), (8, 0), (32, 0), (32, 0), (32, 0), (32, 0), (40, 0), (40, 0), (40, 0),
  (42, 0), (32, 0), (32, 0), (32, 0), (32, 0), (42, 0), (42, 0), (42, 0), (42, 0), (32, 0), (32,
  0), (32, 0), (32, 0), (40, 0), (42, 0), (40, 0), (42, 0), (32, 0), (32, 0), (32, 0), (32, 0),
  (40, 0), (42, 0), (42, 0), (42, 0), (32, 0), (32, 0), (32, 0), (48, 0), (40, 0), (42, 0), (40,
  0), (58, 0), (32, 0), (32, 0), (32, 0), (48, 0), (42, 0), (42, 0), (42, 0), (58, 0)]

theorem sign1 : ((List.range 64).map fun k => sgnT data (64 * 1 + k)) = s1 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 128 to 191. -/
def s2 : List (ℕ × ℕ) :=
  [(8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (12, 0), (8, 0), (8, 0), (8, 0), (8,
  0), (8, 0), (8, 0), (8, 0), (12, 0), (40, 0), (40, 0), (42, 0), (42, 0), (40, 0), (40, 0), (42,
  0), (46, 0), (40, 0), (40, 0), (42, 0), (42, 0), (42, 0), (42, 0), (42, 0), (46, 0), (40, 0),
  (40, 0), (40, 0), (40, 0), (40, 0), (42, 0), (40, 0), (46, 0), (40, 0), (40, 0), (40, 0), (42,
  0), (40, 0), (42, 0), (40, 0), (46, 0), (40, 0), (40, 0), (42, 0), (58, 0), (40, 0), (42, 0),
  (42, 0), (62, 0), (40, 0), (40, 0), (42, 0), (58, 0), (42, 0), (42, 0), (42, 0), (62, 0)]

theorem sign2 : ((List.range 64).map fun k => sgnT data (64 * 2 + k)) = s2 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 192 to 255. -/
def s3 : List (ℕ × ℕ) :=
  [(8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0), (12, 0), (8, 0), (8, 0), (8, 0), (8,
  0), (8, 0), (8, 0), (8, 0), (12, 0), (40, 0), (40, 0), (42, 0), (42, 0), (40, 0), (40, 0), (42,
  0), (46, 0), (40, 0), (42, 0), (42, 0), (42, 0), (42, 0), (42, 0), (42, 0), (46, 0), (42, 0),
  (42, 0), (42, 0), (42, 0), (42, 0), (42, 0), (42, 0), (46, 0), (42, 0), (42, 0), (42, 0), (42,
  0), (42, 0), (42, 0), (42, 0), (46, 0), (42, 0), (42, 0), (42, 0), (58, 0), (42, 0), (42, 0),
  (42, 0), (62, 0), (42, 0), (42, 0), (42, 0), (58, 0), (43, 0), (43, 0), (43, 0), (63, 0)]

theorem sign3 : ((List.range 64).map fun k => sgnT data (64 * 3 + k)) = s3 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 256 to 319. -/
def s4 : List (ℕ × ℕ) :=
  [(0, 42), (0, 42), (0, 42), (0, 42), (0, 34), (0, 34), (0, 34), (0, 34), (0, 42), (0, 42), (0,
  42), (0, 42), (0, 34), (0, 34), (0, 34), (0, 34), (0, 10), (0, 10), (0, 10), (0, 10), (0, 2),
  (0, 2), (0, 2), (0, 2), (0, 10), (0, 10), (0, 10), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0,
  10), (0, 10), (0, 10), (0, 10), (0, 2), (0, 0), (0, 2), (0, 0), (0, 10), (0, 10), (0, 10), (0,
  10), (0, 2), (0, 0), (0, 2), (0, 0), (0, 10), (0, 10), (0, 10), (16, 10), (0, 2), (0, 0), (0,
  2), (16, 0), (0, 10), (0, 10), (0, 10), (16, 10), (0, 0), (0, 0), (0, 0), (16, 0)]

theorem sign4 : ((List.range 64).map fun k => sgnT data (64 * 4 + k)) = s4 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 320 to 383. -/
def s5 : List (ℕ × ℕ) :=
  [(0, 42), (0, 42), (0, 42), (0, 42), (0, 34), (0, 34), (0, 34), (0, 34), (0, 42), (0, 42), (0,
  42), (0, 42), (0, 34), (0, 34), (0, 34), (0, 34), (0, 10), (0, 10), (0, 10), (0, 10), (0, 2),
  (0, 2), (0, 2), (0, 0), (0, 10), (0, 10), (0, 10), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0,
  10), (0, 10), (0, 10), (0, 10), (0, 2), (0, 0), (0, 2), (0, 0), (0, 10), (0, 10), (0, 10), (0,
  10), (0, 2), (0, 0), (0, 0), (0, 0), (0, 10), (0, 10), (0, 10), (16, 10), (0, 2), (0, 0), (0,
  2), (16, 0), (0, 10), (0, 10), (0, 10), (16, 10), (0, 0), (0, 0), (0, 0), (16, 0)]

theorem sign5 : ((List.range 64).map fun k => sgnT data (64 * 5 + k)) = s5 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 384 to 447. -/
def s6 : List (ℕ × ℕ) :=
  [(0, 34), (0, 34), (0, 34), (0, 34), (0, 34), (0, 34), (0, 34), (4, 34), (0, 34), (0, 34), (0,
  34), (0, 34), (0, 34), (0, 34), (0, 34), (4, 34), (0, 2), (0, 2), (0, 0), (0, 0), (0, 2), (0,
  2), (0, 0), (4, 0), (0, 2), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 2), (0,
  2), (0, 2), (0, 2), (0, 2), (0, 0), (0, 2), (4, 0), (0, 2), (0, 2), (0, 2), (0, 0), (0, 2), (0,
  0), (0, 2), (4, 0), (0, 2), (0, 2), (0, 0), (16, 0), (0, 2), (0, 0), (0, 0), (20, 0), (0, 2),
  (0, 2), (0, 0), (16, 0), (0, 0), (0, 0), (0, 0), (20, 0)]

theorem sign6 : ((List.range 64).map fun k => sgnT data (64 * 6 + k)) = s6 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 448 to 511. -/
def s7 : List (ℕ × ℕ) :=
  [(0, 34), (0, 34), (0, 34), (0, 34), (0, 34), (0, 34), (0, 34), (4, 34), (0, 34), (0, 34), (0,
  34), (0, 34), (0, 34), (0, 34), (0, 34), (4, 34), (0, 2), (0, 2), (0, 0), (0, 0), (0, 2), (0,
  2), (0, 0), (4, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0,
  0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0,
  0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (16, 0), (0, 0), (0, 0), (0, 0), (20, 0), (0, 0),
  (0, 0), (0, 0), (16, 0), (1, 0), (1, 0), (1, 0), (21, 0)]

theorem sign7 : ((List.range 64).map fun k => sgnT data (64 * 7 + k)) = s7 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 512 to 575. -/
def s8 : List (ℕ × ℕ) :=
  [(0, 21), (0, 21), (0, 21), (0, 21), (8, 21), (8, 21), (8, 21), (8, 21), (0, 21), (0, 21), (0,
  21), (0, 21), (8, 21), (8, 21), (8, 21), (8, 21), (32, 21), (32, 21), (32, 21), (32, 21), (40,
  21), (40, 21), (40, 21), (40, 21), (32, 21), (32, 21), (32, 21), (32, 21), (42, 21), (42, 21),
  (42, 21), (42, 21), (32, 21), (32, 21), (32, 21), (32, 21), (40, 21), (42, 21), (40, 21), (42,
  21), (32, 21), (32, 21), (32, 21), (32, 21), (40, 21), (42, 21), (40, 21), (42, 21), (32, 21),
  (32, 21), (32, 21), (32, 5), (40, 21), (42, 21), (40, 21), (42, 5), (32, 21), (32, 21), (32,
  21), (32, 5), (42, 21), (42, 21), (42, 21), (42, 5)]

theorem sign8 : ((List.range 64).map fun k => sgnT data (64 * 8 + k)) = s8 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 576 to 639. -/
def s9 : List (ℕ × ℕ) :=
  [(0, 21), (0, 21), (0, 21), (0, 21), (8, 21), (8, 21), (8, 21), (8, 21), (0, 21), (0, 21), (0,
  21), (0, 21), (8, 21), (8, 21), (8, 21), (8, 21), (32, 21), (32, 21), (32, 21), (32, 21), (40,
  21), (40, 21), (40, 21), (42, 21), (32, 21), (32, 21), (32, 21), (32, 21), (42, 21), (42, 21),
  (42, 21), (42, 21), (32, 21), (32, 21), (32, 21), (32, 21), (40, 21), (42, 21), (40, 21), (42,
  21), (32, 21), (32, 21), (32, 21), (32, 21), (40, 21), (42, 21), (42, 21), (42, 21), (32, 21),
  (32, 21), (32, 21), (32, 5), (40, 21), (42, 21), (40, 21), (42, 5), (32, 21), (32, 21), (32,
  21), (32, 5), (42, 21), (42, 21), (42, 21), (42, 5)]

theorem sign9 : ((List.range 64).map fun k => sgnT data (64 * 9 + k)) = s9 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 640 to 703. -/
def s10 : List (ℕ × ℕ) :=
  [(8, 21), (8, 21), (8, 21), (8, 21), (8, 21), (8, 21), (8, 21), (8, 17), (8, 21), (8, 21), (8,
  21), (8, 21), (8, 21), (8, 21), (8, 21), (8, 17), (40, 21), (40, 21), (42, 21), (42, 21), (40,
  21), (40, 21), (42, 21), (42, 17), (40, 21), (40, 21), (42, 21), (42, 21), (42, 21), (42, 21),
  (42, 21), (42, 17), (40, 21), (40, 21), (40, 21), (40, 21), (40, 21), (42, 21), (40, 21), (42,
  17), (40, 21), (40, 21), (40, 21), (42, 21), (40, 21), (42, 21), (40, 21), (42, 17), (40, 21),
  (40, 21), (42, 21), (42, 5), (40, 21), (42, 21), (42, 21), (42, 1), (40, 21), (40, 21), (42,
  21), (42, 5), (42, 21), (42, 21), (42, 21), (42, 1)]

theorem sign10 : ((List.range 64).map fun k => sgnT data (64 * 10 + k)) = s10 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 704 to 767. -/
def s11 : List (ℕ × ℕ) :=
  [(8, 21), (8, 21), (8, 21), (8, 21), (8, 21), (8, 21), (8, 21), (8, 17), (8, 21), (8, 21), (8,
  21), (8, 21), (8, 21), (8, 21), (8, 21), (8, 17), (40, 21), (40, 21), (42, 21), (42, 21), (40,
  21), (40, 21), (42, 21), (42, 17), (40, 21), (42, 21), (42, 21), (42, 21), (42, 21), (42, 21),
  (42, 21), (42, 17), (42, 21), (42, 21), (42, 21), (42, 21), (42, 21), (42, 21), (42, 21), (42,
  17), (42, 21), (42, 21), (42, 21), (42, 21), (42, 21), (42, 21), (42, 21), (42, 17), (42, 21),
  (42, 21), (42, 21), (42, 5), (42, 21), (42, 21), (42, 21), (42, 1), (42, 21), (42, 21), (42,
  21), (42, 5), (42, 20), (42, 20), (42, 20), (42, 0)]

theorem sign11 : ((List.range 64).map fun k => sgnT data (64 * 11 + k)) = s11 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 768 to 831. -/
def s12 : List (ℕ × ℕ) :=
  [(0, 63), (0, 63), (0, 63), (0, 63), (0, 55), (0, 55), (0, 55), (0, 55), (0, 63), (0, 63), (0,
  63), (0, 63), (0, 55), (0, 55), (0, 55), (0, 55), (0, 31), (0, 31), (0, 31), (0, 31), (0, 23),
  (0, 23), (0, 23), (0, 23), (0, 31), (0, 31), (0, 31), (0, 31), (0, 21), (0, 21), (0, 21), (0,
  21), (0, 31), (0, 31), (0, 31), (0, 31), (0, 23), (0, 21), (0, 23), (0, 21), (0, 31), (0, 31),
  (0, 31), (0, 31), (0, 23), (0, 21), (0, 23), (0, 21), (0, 31), (0, 31), (0, 31), (0, 15), (0,
  23), (0, 21), (0, 23), (0, 5), (0, 31), (0, 31), (0, 31), (0, 15), (0, 21), (0, 21), (0, 21),
  (0, 5)]

theorem sign12 : ((List.range 64).map fun k => sgnT data (64 * 12 + k)) = s12 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 832 to 895. -/
def s13 : List (ℕ × ℕ) :=
  [(0, 63), (0, 63), (0, 63), (0, 63), (0, 55), (0, 55), (0, 55), (0, 55), (0, 63), (0, 63), (0,
  63), (0, 63), (0, 55), (0, 55), (0, 55), (0, 55), (0, 31), (0, 31), (0, 31), (0, 31), (0, 23),
  (0, 23), (0, 23), (0, 21), (0, 31), (0, 31), (0, 31), (0, 31), (0, 21), (0, 21), (0, 21), (0,
  21), (0, 31), (0, 31), (0, 31), (0, 31), (0, 23), (0, 21), (0, 23), (0, 21), (0, 31), (0, 31),
  (0, 31), (0, 31), (0, 23), (0, 21), (0, 21), (0, 21), (0, 31), (0, 31), (0, 31), (0, 15), (0,
  23), (0, 21), (0, 23), (0, 5), (0, 31), (0, 31), (0, 31), (0, 15), (0, 21), (0, 21), (0, 21),
  (0, 5)]

theorem sign13 : ((List.range 64).map fun k => sgnT data (64 * 13 + k)) = s13 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 896 to 959. -/
def s14 : List (ℕ × ℕ) :=
  [(0, 55), (0, 55), (0, 55), (0, 55), (0, 55), (0, 55), (0, 55), (0, 51), (0, 55), (0, 55), (0,
  55), (0, 55), (0, 55), (0, 55), (0, 55), (0, 51), (0, 23), (0, 23), (0, 21), (0, 21), (0, 23),
  (0, 23), (0, 21), (0, 17), (0, 23), (0, 23), (0, 21), (0, 21), (0, 21), (0, 21), (0, 21), (0,
  17), (0, 23), (0, 23), (0, 23), (0, 23), (0, 23), (0, 21), (0, 23), (0, 17), (0, 23), (0, 23),
  (0, 23), (0, 21), (0, 23), (0, 21), (0, 23), (0, 17), (0, 23), (0, 23), (0, 21), (0, 5), (0,
  23), (0, 21), (0, 21), (0, 1), (0, 23), (0, 23), (0, 21), (0, 5), (0, 21), (0, 21), (0, 21), (0,
  1)]

theorem sign14 : ((List.range 64).map fun k => sgnT data (64 * 14 + k)) = s14 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 960 to 1023. -/
def s15 : List (ℕ × ℕ) :=
  [(0, 55), (0, 55), (0, 55), (0, 55), (0, 55), (0, 55), (0, 55), (0, 51), (0, 55), (0, 55), (0,
  55), (0, 55), (0, 55), (0, 55), (0, 55), (0, 51), (0, 23), (0, 23), (0, 21), (0, 21), (0, 23),
  (0, 23), (0, 21), (0, 17), (0, 23), (0, 21), (0, 21), (0, 21), (0, 21), (0, 21), (0, 21), (0,
  17), (0, 21), (0, 21), (0, 21), (0, 21), (0, 21), (0, 21), (0, 21), (0, 17), (0, 21), (0, 21),
  (0, 21), (0, 21), (0, 21), (0, 21), (0, 21), (0, 17), (0, 21), (0, 21), (0, 21), (0, 5), (0,
  21), (0, 21), (0, 21), (0, 1), (0, 21), (0, 21), (0, 21), (0, 5), (0, 20), (0, 20), (0, 20), (0,
  0)]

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

/-- **The conditions on the table of the word 012012 hold on all rays.** -/
theorem braidOK : BraidOK data (rayOf data rays crit) := by
  refine braidOK_of_checks wf exch_used side_ok ?_ (fun i hi => ?_) ?_ sign
  · simp only [rays, List.all_cons, List.all_nil, Bool.and_true,
      ray0, ray1]
  · interval_cases i
    exacts [free0, free1, free2, free3, free4, free5, free6, free7, free8, free9, free10, free11,
      free12, free13, free14, free15]
  · simp only [crit, List.all_cons, List.all_nil, Bool.and_true,
      group0, group1]

end QED.FourLoop.QuenchedLoop.Electron.W012012

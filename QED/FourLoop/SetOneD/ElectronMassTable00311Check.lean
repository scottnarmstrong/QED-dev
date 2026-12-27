/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassTable00311
public import QED.FourLoop.SetOneD.ElectronCheckSets
import Mathlib.Tactic.IntervalCases

/-!
# The checks of the table of the word 00311

`crit` is the list of the sets of items whose rays need a cancellation between the terms of the
table `data`, with the classes of the terms on these rays. `rays` contains the tables of these rays:
the orders of the polynomials, the masks of the monomials of least order, the orders of the atoms,
and the representatives of the atoms. The kernel evaluates the checks of `ElectronCheckSets`, and
`setsOK` says that the conditions on the table hold on the rays of all sets.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast
open QED.FourLoop.QuenchedLoop.Electron.Fan QED.FourLoop.QuenchedLoop.Electron.Fan.Check
open QED.FourLoop.QuenchedLoop.Electron.Check (used nest)

namespace QED.FourLoop.QuenchedLoop.Electron.M00311

/-- The sets whose rays need a cancellation, with the classes of the terms. -/
def crit : List (ℕ × List (List ℕ)) :=
  [(17, [[0, 1]])]

/-- The ray of the set 17. -/
def r0 : Ray :=
  ⟨[2, 0, 0, 0, 2, 0, 0], [0, 2, 2, 0, 0, 2, 0, 2, 0], [1, 479, 111, 29, 15, 3, 7, 255, 15], [0,
  2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2], [1, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5, 12, 6, 7], [[0, 1]]⟩

/-- The rays of the sets in `crit`. -/
def rays : List Ray := [r0]

theorem wf : data.wfOK 7 = true := by
  decide +kernel

theorem exch_used : ((used data).dedup.all fun k => Fan.exch 6 (data.p k)) = true := by
  decide +kernel

theorem side_ok : side 6 data rays crit = true := by
  decide +kernel

theorem ray0 :
    (data.rayF r0 && rayVF data r0 && data.margOK 1 6 1 34 r0) = true := by
  decide +kernel

theorem free0 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 0 + k) ||
    64 * 0 + k == 0 || 64 * 0 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 0 + k)) = true := by
  decide +kernel

theorem free1 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 1 + k) ||
    64 * 1 + k == 0 || 64 * 1 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 1 + k)) = true := by
  decide +kernel

theorem free2 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 2 + k) ||
    64 * 2 + k == 0 || 64 * 2 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 2 + k)) = true := by
  decide +kernel

theorem free3 : ((List.range 64).all fun k => (crit.any fun c => c.1 == 64 * 3 + k) ||
    64 * 3 + k == 0 || 64 * 3 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 3 + k)) = true := by
  decide +kernel

theorem group0 : ((List.range (2 ^ 8)).all (grp 6 data 17 [[0, 1]])) = true := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 0 to 63. -/
def s0 : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (10, 0), (10, 0), (0, 0), (0, 0), (10, 0), (10, 0), (0, 0), (0, 0), (10, 0),
  (10, 0), (0, 0), (0, 0), (10, 0), (10, 0), (0, 0), (0, 0), (10, 0), (10, 0), (0, 0), (0, 0),
  (10, 0), (10, 0), (0, 0), (0, 0), (10, 0), (10, 0), (0, 0), (0, 0), (10, 0), (10, 0), (0, 0),
  (0, 0), (10, 0), (10, 0), (0, 0), (0, 0), (10, 0), (10, 0), (0, 0), (0, 0), (10, 0), (10, 0),
  (8, 0), (10, 0), (10, 0), (14, 0), (0, 0), (0, 0), (10, 0), (10, 0), (0, 0), (0, 0), (10, 0),
  (10, 0), (0, 0), (0, 0), (10, 0), (10, 0), (10, 0), (10, 0), (11, 0), (15, 0)]

theorem sign0 : ((List.range 64).map fun k => sgnT 6 data (64 * 0 + k)) = s0 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 64 to 127. -/
def s1 : List (ℕ × ℕ) :=
  [(0, 10), (0, 10), (0, 0), (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 10), (0, 10), (0, 0),
  (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 10), (0, 10),
  (0, 0), (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 10), (0,
  10), (0, 0), (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 2),
  (0, 0), (0, 0), (4, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0, 10), (0, 10), (0, 0), (0, 0), (0,
  10), (0, 10), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (5, 0)]

theorem sign1 : ((List.range 64).map fun k => sgnT 6 data (64 * 1 + k)) = s1 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 128 to 191. -/
def s2 : List (ℕ × ℕ) :=
  [(0, 5), (0, 5), (10, 5), (10, 5), (0, 5), (0, 5), (10, 5), (10, 5), (0, 5), (0, 5), (10, 5),
  (10, 5), (0, 5), (0, 5), (10, 5), (10, 5), (0, 5), (0, 5), (10, 5), (10, 5), (0, 5), (0, 5),
  (10, 5), (10, 5), (0, 5), (0, 5), (10, 5), (10, 5), (0, 5), (0, 5), (10, 5), (10, 5), (0, 5),
  (0, 5), (10, 5), (10, 5), (0, 5), (0, 5), (10, 5), (10, 5), (0, 5), (0, 5), (10, 5), (10, 5),
  (8, 5), (10, 5), (10, 5), (10, 1), (0, 5), (0, 5), (10, 5), (10, 5), (0, 5), (0, 5), (10, 5),
  (10, 5), (0, 5), (0, 5), (10, 5), (10, 5), (10, 5), (10, 5), (10, 4), (10, 0)]

theorem sign2 : ((List.range 64).map fun k => sgnT 6 data (64 * 2 + k)) = s2 := by
  decide +kernel

/-- The masks of the signs on the rays of the sets 192 to 255. -/
def s3 : List (ℕ × ℕ) :=
  [(0, 15), (0, 15), (0, 5), (0, 5), (0, 15), (0, 15), (0, 5), (0, 5), (0, 15), (0, 15), (0, 5),
  (0, 5), (0, 15), (0, 15), (0, 5), (0, 5), (0, 15), (0, 15), (0, 5), (0, 5), (0, 15), (0, 15),
  (0, 5), (0, 5), (0, 15), (0, 15), (0, 5), (0, 5), (0, 15), (0, 15), (0, 5), (0, 5), (0, 15), (0,
  15), (0, 5), (0, 5), (0, 15), (0, 15), (0, 5), (0, 5), (0, 15), (0, 15), (0, 5), (0, 5), (0, 7),
  (0, 5), (0, 5), (0, 1), (0, 15), (0, 15), (0, 5), (0, 5), (0, 15), (0, 15), (0, 5), (0, 5), (0,
  15), (0, 15), (0, 5), (0, 5), (0, 5), (0, 5), (0, 4), (0, 0)]

theorem sign3 : ((List.range 64).map fun k => sgnT 6 data (64 * 3 + k)) = s3 := by
  decide +kernel

/-- The masks of the signs for all sets. -/
def signs : List (List (ℕ × ℕ)) :=
  [s0, s1, s2, s3]

theorem nest_signs : nest (Tab.of signs.flatten) 8 0 0 = true := by
  decide +kernel

/-- **The conditions on the table of the word 00311 hold on all rays.** -/
theorem setsOK : SetsOK 6 1 6 1 34 data (rayOf 6 data rays crit) := by
  refine setsOK_of_checks 64 4 rfl wf exch_used side_ok ?_ (fun i hi => ?_) ?_
    (sign_of_rows (w := 64) (n := 4) rfl signs rfl (fun i hi => ?_) nest_signs)
  · simp only [rays, List.all_cons, List.all_nil, Bool.and_true, ray0]
  · interval_cases i
    exacts [free0, free1, free2, free3]
  · simp only [crit, List.all_cons, List.all_nil, Bool.and_true]
    exact group0
  · interval_cases i
    exacts [sign0, sign1, sign2, sign3]

end QED.FourLoop.QuenchedLoop.Electron.M00311

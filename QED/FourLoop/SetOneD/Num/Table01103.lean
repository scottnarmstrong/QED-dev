/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassTable01103Check
public import QED.FourLoop.SetOneD.Num.TableFour
import Mathlib.Tactic.IntervalCases

/-!
# The table of the word `01103` with traces in `d` dimensions

`data` has the polynomials, the atoms and the exponents of the table `M01103.data`. Its numerators
are those of the word and of its subtraction term with the traces of the Dirac matrices and the
contractions in `d` dimensions; the numerators of `M01103.data` have the traces of `d = 4`. The
table is data: this file does not prove where the numerators come from.

* `four`: the two tables have the same density at `d = 4`.
* `setsOK`: the conditions `Fan.SetsOK` hold, with the radius `1 / 6` in `d` and the margin
  `1 / 34`. In particular the leading terms cancel on the one ray that needs it, for all `d`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast
open QED.FourLoop.QuenchedLoop.Electron.Fan QED.FourLoop.QuenchedLoop.Electron.Fan.Check
open QED.FourLoop.QuenchedLoop.Electron.Check (used)

namespace QED.FourLoop.QuenchedLoop.Electron.InD.D01103

/-- The numerator of term 0, part 1 of 2. -/
def num0_0 : List (List ℤ × List (ℕ × ℕ)) :=
  [([0, 0, 8], [(1, 2)]), ([0, -32, 16], [(1, 2), (4, 1)]), ([0, 32, 0, -8], [(1, 2), (4, 1), (5,
  1)]), ([0, 0, 0, 4, 2], [(1, 2), (5, 2)]), ([0, 64, -32], [(1, 1), (2, 1), (3, 1)]), ([0, 0,
  16], [(1, 1), (2, 2)]), ([0, 128, -64], [(1, 1), (2, 1), (6, 1)]), ([128, -128, 32], [(1, 1),
  (3, 1), (6, 1)]), ([0, 0, 16], [(1, 1), (6, 2)]), ([0, -192, 160, -32], [(1, 1), (2, 1), (4, 1),
  (6, 1)]), ([-128, 192, -96, 16], [(1, 1), (2, 2), (4, 1)]), ([-128, 128, -64, 16], [(1, 1), (3,
  1), (5, 1), (6, 1)]), ([0, 0, -32, 16], [(1, 1), (4, 1), (6, 2)]), ([0, 0, 0, -8], [(1, 1), (2,
  2), (5, 1)]), ([0, 0, -32], [(1, 1), (2, 1), (5, 1), (6, 1)]), ([0, 0, 0, -8], [(1, 1), (5, 1),
  (6, 2)]), ([0, -32, 16], [(0, 2), (1, 2), (2, 1), (3, 1)]), ([0, 0, -8], [(0, 2), (1, 2), (2,
  2)]), ([0, -64, 32], [(0, 2), (1, 2), (2, 1), (6, 1)]), ([-64, 64, -16], [(0, 2), (1, 2), (3,
  1), (6, 1)])]

/-- The numerator of term 0, part 2 of 2. -/
def num0_1 : List (List ℤ × List (ℕ × ℕ)) :=
  [([0, 0, -8], [(0, 2), (1, 2), (6, 2)]), ([0, 96, -80, 16], [(0, 2), (1, 2), (2, 1), (4, 1), (6,
  1)]), ([64, -96, 48, -8], [(0, 2), (1, 2), (2, 2), (4, 1)]), ([64, -64, 32, -8], [(0, 2), (1,
  2), (3, 1), (5, 1), (6, 1)]), ([0, 0, 16, -8], [(0, 2), (1, 2), (4, 1), (6, 2)]), ([0, 0, 0, 4],
  [(0, 2), (1, 2), (2, 2), (5, 1)]), ([0, 0, 16], [(0, 2), (1, 2), (2, 1), (5, 1), (6, 1)]), ([0,
  0, 0, 4], [(0, 2), (1, 2), (5, 1), (6, 2)]), ([128, -128, 32], [(2, 2), (3, 1), (6, 1)]), ([0,
  64, -32], [(2, 1), (3, 1), (6, 2)]), ([0, 0, 16], [(2, 2), (6, 2)]), ([-256, 256, -64], [(0, 2),
  (1, 1), (2, 2), (3, 1), (6, 1)]), ([0, -128, 64], [(0, 2), (1, 1), (2, 1), (3, 1), (6, 2)]),
  ([0, 0, -32], [(0, 2), (1, 1), (2, 2), (6, 2)]), ([64, -64, 16], [(0, 4), (1, 2), (2, 2), (3,
  1), (6, 1)]), ([0, 32, -16], [(0, 4), (1, 2), (2, 1), (3, 1), (6, 2)]), ([0, 0, 8], [(0, 4), (1,
  2), (2, 2), (6, 2)]), ([0, 0, -32, 8], [(1, 2), (5, 1)]), ([0, -128, 96, -16], [(1, 1), (2, 1),
  (3, 1), (5, 1)]), ([0, 64, -48, 8], [(0, 2), (1, 2), (2, 1), (3, 1), (5, 1)])]

/-- The numerator of term 0. -/
def num0 : List (List ℤ × List (ℕ × ℕ)) := num0_0 ++ num0_1

/-- The numerator of term 1, part 1 of 2. -/
def num1_0 : List (List ℤ × List (ℕ × ℕ)) :=
  [([0, 0, -8], [(7, 2)]), ([0, 32, -16], [(7, 2), (12, 1)]), ([0, -32, 0, 8], [(7, 2), (11, 1),
  (12, 1)]), ([0, 0, 0, -4, -2], [(7, 2), (11, 2)]), ([0, -64, 32], [(7, 1), (9, 1), (10, 1)]),
  ([0, 0, -16], [(7, 1), (9, 2)]), ([0, -128, 64], [(7, 1), (9, 1), (13, 1)]), ([-128, 128, -32],
  [(7, 1), (10, 1), (13, 1)]), ([0, 0, -16], [(7, 1), (13, 2)]), ([0, 192, -160, 32], [(7, 1), (9,
  1), (12, 1), (13, 1)]), ([128, -192, 96, -16], [(7, 1), (9, 2), (12, 1)]), ([128, -128, 64,
  -16], [(7, 1), (10, 1), (11, 1), (13, 1)]), ([0, 0, 32, -16], [(7, 1), (12, 1), (13, 2)]), ([0,
  0, 0, 8], [(7, 1), (9, 2), (11, 1)]), ([0, 0, 32], [(7, 1), (9, 1), (11, 1), (13, 1)]), ([0, 0,
  0, 8], [(7, 1), (11, 1), (13, 2)]), ([0, 32, -16], [(0, 2), (7, 2), (9, 1), (10, 1)]), ([0, 0,
  8], [(0, 2), (7, 2), (9, 2)]), ([0, 64, -32], [(0, 2), (7, 2), (9, 1), (13, 1)]), ([64, -64,
  16], [(0, 2), (7, 2), (10, 1), (13, 1)])]

/-- The numerator of term 1, part 2 of 2. -/
def num1_1 : List (List ℤ × List (ℕ × ℕ)) :=
  [([0, 0, 8], [(0, 2), (7, 2), (13, 2)]), ([0, -96, 80, -16], [(0, 2), (7, 2), (9, 1), (12, 1),
  (13, 1)]), ([-64, 96, -48, 8], [(0, 2), (7, 2), (9, 2), (12, 1)]), ([-64, 64, -32, 8], [(0, 2),
  (7, 2), (10, 1), (11, 1), (13, 1)]), ([0, 0, -16, 8], [(0, 2), (7, 2), (12, 1), (13, 2)]), ([0,
  0, 0, -4], [(0, 2), (7, 2), (9, 2), (11, 1)]), ([0, 0, -16], [(0, 2), (7, 2), (9, 1), (11, 1),
  (13, 1)]), ([0, 0, 0, -4], [(0, 2), (7, 2), (11, 1), (13, 2)]), ([-128, 128, -32], [(9, 2), (10,
  1), (13, 1)]), ([0, -64, 32], [(9, 1), (10, 1), (13, 2)]), ([0, 0, -16], [(9, 2), (13, 2)]),
  ([256, -256, 64], [(0, 2), (7, 1), (9, 2), (10, 1), (13, 1)]), ([0, 128, -64], [(0, 2), (7, 1),
  (9, 1), (10, 1), (13, 2)]), ([0, 0, 32], [(0, 2), (7, 1), (9, 2), (13, 2)]), ([-64, 64, -16],
  [(0, 4), (7, 2), (9, 2), (10, 1), (13, 1)]), ([0, -32, 16], [(0, 4), (7, 2), (9, 1), (10, 1),
  (13, 2)]), ([0, 0, -8], [(0, 4), (7, 2), (9, 2), (13, 2)]), ([0, 0, 32, -8], [(7, 2), (11, 1)]),
  ([0, 128, -96, 16], [(7, 1), (9, 1), (10, 1), (11, 1)]), ([0, -64, 48, -8], [(0, 2), (7, 2), (9,
  1), (10, 1), (11, 1)])]

/-- The numerator of term 1. -/
def num1 : List (List ℤ × List (ℕ × ℕ)) := num1_0 ++ num1_1

/-- **The table of the word `01103` with traces in `d` dimensions.** -/
def data : Data := ⟨M01103.polys, M01103.ats, [1, 1, 1, 1, 1, 1, 1], [
  ⟨1, [(3, 0), (2, 1)], num0⟩,
  ⟨7, [(8, 0), (6, 4)], num1⟩]⟩

theorem frame_eq : data.terms.map frame = M01103.data.terms.map frame := by
  decide +kernel

/-- **The density at `d = 4`** is the one of the table with traces at `d = 4`. -/
theorem four {n : ℕ} (α : Fin n → ℝ) : data.dens 4 α = M01103.data.dens 4 α :=
  dens_four (S := data) (T := M01103.data) rfl rfl rfl frame_eq α

theorem four_only (i : ℕ) {n : ℕ} (α : Fin n → ℝ) :
    (only data i).dens 4 α = (only M01103.data i).dens 4 α :=
  dens_four_only (S := data) (T := M01103.data) rfl rfl rfl frame_eq i α

theorem wf : data.wfOK 7 = true := by
  decide +kernel

theorem exch_used : ((used data).dedup.all fun k => Fan.exch 6 (data.p k)) = true := by
  decide +kernel

theorem side_ok : side 6 data M01103.rays M01103.crit = true := by
  decide +kernel

theorem ray0 :
    (data.rayF M01103.r0 && rayVF data M01103.r0 && data.margOK 1 6 1 34 M01103.r0) = true := by
  decide +kernel

theorem free0 : ((List.range 64).all fun k => (M01103.crit.any fun c => c.1 == 64 * 0 + k) ||
    64 * 0 + k == 0 || 64 * 0 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 0 + k)) = true := by
  decide +kernel

theorem free1 : ((List.range 64).all fun k => (M01103.crit.any fun c => c.1 == 64 * 1 + k) ||
    64 * 1 + k == 0 || 64 * 1 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 1 + k)) = true := by
  decide +kernel

theorem free2 : ((List.range 64).all fun k => (M01103.crit.any fun c => c.1 == 64 * 2 + k) ||
    64 * 2 + k == 0 || 64 * 2 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 2 + k)) = true := by
  decide +kernel

theorem free3 : ((List.range 64).all fun k => (M01103.crit.any fun c => c.1 == 64 * 3 + k) ||
    64 * 3 + k == 0 || 64 * 3 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 3 + k)) = true := by
  decide +kernel

theorem group0 : ((List.range (2 ^ 8)).all (grp 6 data 5 [[0, 1]])) = true := by
  decide +kernel

theorem sgn_eq : sgnT 6 data = sgnT 6 M01103.data := rfl

/-- **The conditions on the table hold on all rays.** -/
theorem setsOK : SetsOK 6 1 6 1 34 data (rayOf 6 data M01103.rays M01103.crit) := by
  refine setsOK_of_checks 64 4 rfl wf exch_used side_ok ?_ (fun i hi => ?_) ?_
    (sign_of_rows (w := 64) (n := 4) rfl M01103.signs rfl (fun i hi => ?_) M01103.nest_signs)
  · simp only [M01103.rays, List.all_cons, List.all_nil, Bool.and_true, ray0]
  · interval_cases i
    exacts [free0, free1, free2, free3]
  · simp only [M01103.crit, List.all_cons, List.all_nil, Bool.and_true]
    exact group0
  · rw [sgn_eq]
    interval_cases i
    exacts [M01103.sign0, M01103.sign1, M01103.sign2, M01103.sign3]

end QED.FourLoop.QuenchedLoop.Electron.InD.D01103
end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassTable00311Check
public import QED.FourLoop.SetOneD.Num.TableFour
import Mathlib.Tactic.IntervalCases

/-!
# The table of the word `00311` with traces in `d` dimensions

`data` has the polynomials, the atoms and the exponents of the table `M00311.data`. Its numerators
are those of the word and of its subtraction term with the traces of the Dirac matrices and the
contractions in `d` dimensions; the numerators of `M00311.data` have the traces of `d = 4`. The
table is data: this file does not prove where the numerators come from.

* `four`: the two tables have the same density at `d = 4`.
* `setsOK`: the conditions `Fan.SetsOK` hold, with the radius `1 / 6` in `d` and the margin
  `1 / 34`. In particular the leading terms cancel on the one ray that needs it, for all `d`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast
open QED.FourLoop.QuenchedLoop.Electron.Fan QED.FourLoop.QuenchedLoop.Electron.Fan.Check
open QED.FourLoop.QuenchedLoop.Electron.Check (used)

namespace QED.FourLoop.QuenchedLoop.Electron.InD.D00311

/-- The numerator of term 0, part 1 of 2. -/
def num0_0 : List (List ℤ × List (ℕ × ℕ)) :=
  [([0, 0, 8], [(1, 2)]), ([0, 0, -24], [(1, 2), (4, 1)]), ([0, -16, -8, 8], [(1, 2), (6, 1)]),
  ([0, 48, -16, -12, 4], [(1, 2), (4, 1), (6, 1)]), ([0, 0, 8, 0, -2], [(1, 2), (4, 2)]), ([0, 96,
  -48], [(1, 1), (2, 1), (3, 1)]), ([64, -64, 16], [(1, 1), (2, 1), (5, 1)]), ([0, 0, 48], [(1,
  1), (3, 2)]), ([0, 96, -48], [(1, 1), (3, 1), (5, 1)]), ([-64, -64, 112, -32], [(1, 1), (2, 1),
  (3, 1), (6, 1)]), ([-128, 160, -64, 8], [(1, 1), (2, 1), (4, 1), (5, 1)]), ([-64, -96, 112,
  -24], [(1, 1), (3, 1), (4, 1), (5, 1)]), ([-128, 128, -64, 16], [(1, 1), (3, 2), (6, 1)]), ([0,
  -32, 0, 8], [(1, 1), (2, 1), (3, 1), (4, 1)]), ([0, -32, 0, 8], [(1, 1), (3, 2), (4, 1)]), ([0,
  -48, 24], [(0, 2), (1, 2), (2, 1), (3, 1)]), ([-32, 32, -8], [(0, 2), (1, 2), (2, 1), (5, 1)]),
  ([0, 0, -24], [(0, 2), (1, 2), (3, 2)]), ([0, -48, 24], [(0, 2), (1, 2), (3, 1), (5, 1)]), ([32,
  32, -56, 16], [(0, 2), (1, 2), (2, 1), (3, 1), (6, 1)])]

/-- The numerator of term 0, part 2 of 2. -/
def num0_1 : List (List ℤ × List (ℕ × ℕ)) :=
  [([64, -80, 32, -4], [(0, 2), (1, 2), (2, 1), (4, 1), (5, 1)]), ([32, 48, -56, 12], [(0, 2), (1,
  2), (3, 1), (4, 1), (5, 1)]), ([64, -64, 32, -8], [(0, 2), (1, 2), (3, 2), (6, 1)]), ([0, 16, 0,
  -4], [(0, 2), (1, 2), (2, 1), (3, 1), (4, 1)]), ([0, 16, 0, -4], [(0, 2), (1, 2), (3, 2), (4,
  1)]), ([192, -192, 48], [(2, 1), (3, 2), (5, 1)]), ([0, 32, -16], [(2, 1), (3, 3)]), ([0, 32,
  -16], [(3, 3), (5, 1)]), ([-384, 384, -96], [(0, 2), (1, 1), (2, 1), (3, 2), (5, 1)]), ([0, -64,
  32], [(0, 2), (1, 1), (2, 1), (3, 3)]), ([0, -64, 32], [(0, 2), (1, 1), (3, 3), (5, 1)]), ([96,
  -96, 24], [(0, 4), (1, 2), (2, 1), (3, 2), (5, 1)]), ([0, 16, -8], [(0, 4), (1, 2), (2, 1), (3,
  3)]), ([0, 16, -8], [(0, 4), (1, 2), (3, 3), (5, 1)])]

/-- The numerator of term 0. -/
def num0 : List (List ℤ × List (ℕ × ℕ)) := num0_0 ++ num0_1

/-- The numerator of term 1, part 1 of 2. -/
def num1_0 : List (List ℤ × List (ℕ × ℕ)) :=
  [([0, 0, -8], [(7, 2)]), ([0, 0, 24], [(7, 2), (10, 1)]), ([0, 16, 8, -8], [(7, 2), (13, 1)]),
  ([0, -48, 16, 12, -4], [(7, 2), (10, 1), (13, 1)]), ([0, 0, -8, 0, 2], [(7, 2), (10, 2)]), ([0,
  -96, 48], [(7, 1), (8, 1), (9, 1)]), ([-64, 64, -16], [(7, 1), (8, 1), (12, 1)]), ([0, 0, -48],
  [(7, 1), (9, 2)]), ([0, -96, 48], [(7, 1), (9, 1), (12, 1)]), ([64, 64, -112, 32], [(7, 1), (8,
  1), (9, 1), (13, 1)]), ([128, -160, 64, -8], [(7, 1), (8, 1), (10, 1), (12, 1)]), ([64, 96,
  -112, 24], [(7, 1), (9, 1), (10, 1), (12, 1)]), ([128, -128, 64, -16], [(7, 1), (9, 2), (13,
  1)]), ([0, 32, 0, -8], [(7, 1), (8, 1), (9, 1), (10, 1)]), ([0, 32, 0, -8], [(7, 1), (9, 2),
  (10, 1)]), ([0, 48, -24], [(0, 2), (7, 2), (8, 1), (9, 1)]), ([32, -32, 8], [(0, 2), (7, 2), (8,
  1), (12, 1)]), ([0, 0, 24], [(0, 2), (7, 2), (9, 2)]), ([0, 48, -24], [(0, 2), (7, 2), (9, 1),
  (12, 1)]), ([-32, -32, 56, -16], [(0, 2), (7, 2), (8, 1), (9, 1), (13, 1)])]

/-- The numerator of term 1, part 2 of 2. -/
def num1_1 : List (List ℤ × List (ℕ × ℕ)) :=
  [([-64, 80, -32, 4], [(0, 2), (7, 2), (8, 1), (10, 1), (12, 1)]), ([-32, -48, 56, -12], [(0, 2),
  (7, 2), (9, 1), (10, 1), (12, 1)]), ([-64, 64, -32, 8], [(0, 2), (7, 2), (9, 2), (13, 1)]), ([0,
  -16, 0, 4], [(0, 2), (7, 2), (8, 1), (9, 1), (10, 1)]), ([0, -16, 0, 4], [(0, 2), (7, 2), (9,
  2), (10, 1)]), ([-192, 192, -48], [(8, 1), (9, 2), (12, 1)]), ([0, -32, 16], [(8, 1), (9, 3)]),
  ([0, -32, 16], [(9, 3), (12, 1)]), ([384, -384, 96], [(0, 2), (7, 1), (8, 1), (9, 2), (12, 1)]),
  ([0, 64, -32], [(0, 2), (7, 1), (8, 1), (9, 3)]), ([0, 64, -32], [(0, 2), (7, 1), (9, 3), (12,
  1)]), ([-96, 96, -24], [(0, 4), (7, 2), (8, 1), (9, 2), (12, 1)]), ([0, -16, 8], [(0, 4), (7,
  2), (8, 1), (9, 3)]), ([0, -16, 8], [(0, 4), (7, 2), (9, 3), (12, 1)])]

/-- The numerator of term 1. -/
def num1 : List (List ℤ × List (ℕ × ℕ)) := num1_0 ++ num1_1

/-- **The table of the word `00311` with traces in `d` dimensions.** -/
def data : Data := ⟨M00311.polys, M00311.ats, [1, 1, 1, 1, 1, 1, 1], [
  ⟨1, [(3, 0), (2, 1)], num0⟩,
  ⟨7, [(8, 0), (6, 4)], num1⟩]⟩

theorem frame_eq : data.terms.map frame = M00311.data.terms.map frame := by
  decide +kernel

/-- **The density at `d = 4`** is the one of the table with traces at `d = 4`. -/
theorem four {n : ℕ} (α : Fin n → ℝ) : data.dens 4 α = M00311.data.dens 4 α :=
  dens_four (S := data) (T := M00311.data) rfl rfl rfl frame_eq α

theorem four_only (i : ℕ) {n : ℕ} (α : Fin n → ℝ) :
    (only data i).dens 4 α = (only M00311.data i).dens 4 α :=
  dens_four_only (S := data) (T := M00311.data) rfl rfl rfl frame_eq i α

theorem wf : data.wfOK 7 = true := by
  decide +kernel

theorem exch_used : ((used data).dedup.all fun k => Fan.exch 6 (data.p k)) = true := by
  decide +kernel

theorem side_ok : side 6 data M00311.rays M00311.crit = true := by
  decide +kernel

theorem ray0 :
    (data.rayF M00311.r0 && rayVF data M00311.r0 && data.margOK 1 6 1 34 M00311.r0) = true := by
  decide +kernel

theorem free0 : ((List.range 64).all fun k => (M00311.crit.any fun c => c.1 == 64 * 0 + k) ||
    64 * 0 + k == 0 || 64 * 0 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 0 + k)) = true := by
  decide +kernel

theorem free1 : ((List.range 64).all fun k => (M00311.crit.any fun c => c.1 == 64 * 1 + k) ||
    64 * 1 + k == 0 || 64 * 1 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 1 + k)) = true := by
  decide +kernel

theorem free2 : ((List.range 64).all fun k => (M00311.crit.any fun c => c.1 == 64 * 2 + k) ||
    64 * 2 + k == 0 || 64 * 2 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 2 + k)) = true := by
  decide +kernel

theorem free3 : ((List.range 64).all fun k => (M00311.crit.any fun c => c.1 == 64 * 3 + k) ||
    64 * 3 + k == 0 || 64 * 3 + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * 3 + k)) = true := by
  decide +kernel

theorem group0 : ((List.range (2 ^ 8)).all (grp 6 data 17 [[0, 1]])) = true := by
  decide +kernel

theorem sgn_eq : sgnT 6 data = sgnT 6 M00311.data := rfl

/-- **The conditions on the table hold on all rays.** -/
theorem setsOK : SetsOK 6 1 6 1 34 data (rayOf 6 data M00311.rays M00311.crit) := by
  refine setsOK_of_checks 64 4 rfl wf exch_used side_ok ?_ (fun i hi => ?_) ?_
    (sign_of_rows (w := 64) (n := 4) rfl M00311.signs rfl (fun i hi => ?_) M00311.nest_signs)
  · simp only [M00311.rays, List.all_cons, List.all_nil, Bool.and_true, ray0]
  · interval_cases i
    exacts [free0, free1, free2, free3]
  · simp only [M00311.crit, List.all_cons, List.all_nil, Bool.and_true]
    exact group0
  · rw [sgn_eq]
    interval_cases i
    exacts [M00311.sign0, M00311.sign1, M00311.sign2, M00311.sign3]

end QED.FourLoop.QuenchedLoop.Electron.InD.D00311
end

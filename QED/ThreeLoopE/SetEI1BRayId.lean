/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BRayVal
public import QED.ThreeLoopE.SetEI1BChartLt
public import QED.ThreeLoopE.SetEI1BRho
import Mathlib.Tactic.Ring

/-!
# The tables of side B and the profiles at the four corners

The limits of the tables on the rays, `rayTab`, in the combinations that occur in the density of
side B, are the profiles of `SetEI1TabCorr`, multiplied by the common denominator. Each of the four
theorems is one kernel check, `rayId_eq`.

* `i1BLtH_id`, `i1BLtPhi_id`: chart `lt`, `s = V * w`, at `w = 0` and at `w = ∞`.
* `i1BGtH_id`, `i1BGtPhi_id`: chart `gt`, `s = V * w` at `w = 0`, and `s = V` at `w = ∞`.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.ThreeLoopE

/-- The letters in `s` of the chart `lt` that are large against `w` at `w = 0`. -/
def i1BLtBig : ℕ → Bool
  | 0 | 1 | 3 | 6 | 7 => false
  | _ => true

/-- The limits of the other letters divided by `w`. -/
def i1BLtTau : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- The letters in `s` of the chart `gt` that are large against `w` at `w = 0`. -/
def i1BGtBig : ℕ → Bool
  | 0 | 2 | 4 | 6 | 7 => false
  | _ => true

/-- The limits of the other letters divided by `w`. -/
def i1BGtTauH : ℕ → ℕ
  | 0 => 0
  | 2 => 1
  | _ => 2

/-- The limits of the letters at `w = ∞`, both charts. -/
def i1BGtTau : ℕ → ℕ
  | 0 => 0
  | _ => 1

/-- The tables of `i1BLtH_id` with their prefactors. -/
def i1BLtHP : List (List (ℚ × ℕ) × List I1TabTerm) :=
  [([(1, 1)], i1WB2Lt1), ([(1, 0), (-1, 1)], i1WB2Lt2), ([(1, 1)], i1WB2Lt3), ([(1, 2)], i1BLtA)]

/-- The profiles of `i1BLtH_id` with their prefactors and powers of `Z`. -/
def i1BLtHQ : List (List (ℚ × ℕ) × ℕ × List I1TabTerm) :=
  [([(6, 1)], 0, i1CorrHLtT0_1), ([(12, 1), (6, 0)], 0, i1CorrHLtT0_2),
    ([(6, 2)], 0, i1CorrHLtT0_3), ([(6, 1)], 1, i1CorrHLtT1_1),
    ([(12, 1), (6, 0)], 1, i1CorrHLtT1_2), ([(6, 2)], 1, i1CorrHLtT1_3)]

theorem i1BLtH_id_check : rayZero (WTrie.add
    (rayTrieL i1BLtBig i1BLtTau i1InfSwap 1 (-1) true i1BLtHP) (rayTrieR i1BLtHQ)) = true := by
  decide +kernel

/-- **Chart `lt`, `w = 0`.** Here `Z = log w`. -/
theorem i1BLtH_id (V Z : ℝ) :
    V * rayTab i1BLtBig i1BLtTau i1InfSwap 1 (-1) true i1WB2Lt1 V Z +
      (1 - V) * rayTab i1BLtBig i1BLtTau i1InfSwap 1 (-1) true i1WB2Lt2 V Z +
      V * rayTab i1BLtBig i1BLtTau i1InfSwap 1 (-1) true i1WB2Lt3 V Z +
      V ^ 2 * rayTab i1BLtBig i1BLtTau i1InfSwap 1 (-1) true i1BLtA V Z =
    6 * (V * i1CorrSum i1CorrHLtT0_1 V + (2 * V + 1) * i1CorrSum i1CorrHLtT0_2 V +
        V ^ 2 * i1CorrSum i1CorrHLtT0_3 V) +
      6 * Z * (V * i1CorrSum i1CorrHLtT1_1 V + (2 * V + 1) * i1CorrSum i1CorrHLtT1_2 V +
        V ^ 2 * i1CorrSum i1CorrHLtT1_3 V) := by
  have h := rayId_eq (by decide +kernel) i1BLtH_id_check V Z
  simp only [i1BLtHP, i1BLtHQ, rayIdL, rayIdR, rayPoly, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at h
  push_cast at h
  linear_combination h

/-- **Chart `lt`, `w = ∞`.** Here `Z = log w`. -/
theorem i1BLtPhi_id (V Z : ℝ) :
    V * rayTab (fun _ => false) i1BGtTau i1InfSwap 1 (-1 / 2) false i1WB2Lt1 V Z +
      (1 - V) * rayTab (fun _ => false) i1BGtTau i1InfSwap 1 (-1 / 2) false i1WB2Lt2 V Z =
    2 * (V * i1CorrSum i1CorrPhiLtT0_1 V + (2 * V + 1) * i1CorrSum i1CorrPhiLtT0_2 V) +
      2 * Z * (V * i1CorrSum i1CorrPhiLtT1_1 V + (2 * V + 1) * i1CorrSum i1CorrPhiLtT1_2 V) := by
  have h := rayId_eq (big := fun _ => false) (τ := i1BGtTau) (σ := i1InfSwap) (a := 1)
    (b := -1 / 2) (top := false)
    (P := [([(1, 1)], i1WB2Lt1), ([(1, 0), (-1, 1)], i1WB2Lt2)])
    (Q := [([(2, 1)], 0, i1CorrPhiLtT0_1), ([(4, 1), (2, 0)], 0, i1CorrPhiLtT0_2),
      ([(2, 1)], 1, i1CorrPhiLtT1_1), ([(4, 1), (2, 0)], 1, i1CorrPhiLtT1_2)])
    (by decide +kernel) (by decide +kernel) V Z
  simp only [rayIdL, rayIdR, rayPoly, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at h
  push_cast at h
  linear_combination h

/-- The tables of `i1BGtH_id` with their prefactors. -/
def i1BGtHP : List (List (ℚ × ℕ) × List I1TabTerm) :=
  [([(1, 1), (1, 0)], i1WB2Gt1), ([(1, 1)], i1WB2Gt2), ([(1, 1)], i1WB2Gt3),
    ([(1, 2)], i1BA), ([(96, 1), (-12, 0)], i1WB2Gt6)]

/-- The profiles of `i1BGtH_id` with their prefactors and powers of `Z`. -/
def i1BGtHQ : List (List (ℚ × ℕ) × ℕ × List I1TabTerm) :=
  [([(2, 1), (2, 0)], 0, i1CorrHGtT0_1), ([(2, 1)], 0, i1CorrHGtT0_2),
    ([(2, 2)], 0, i1CorrHGtT0_3), ([(2, 1), (2, 0)], 1, i1CorrHGtT1_1),
    ([(2, 1)], 1, i1CorrHGtT1_2), ([(2, 2)], 1, i1CorrHGtT1_3)]

theorem i1BGtH_id_check : rayZero (WTrie.add
    (rayTrieL i1BGtBig i1BGtTauH id 1 (-1) true i1BGtHP) (rayTrieR i1BGtHQ)) = true := by
  decide +kernel

/-- **Chart `gt`, `w = 0`.** Here `Z = log w`. -/
theorem i1BGtH_id (V Z : ℝ) :
    (V + 1) * rayTab i1BGtBig i1BGtTauH id 1 (-1) true i1WB2Gt1 V Z +
      V * rayTab i1BGtBig i1BGtTauH id 1 (-1) true i1WB2Gt2 V Z +
      V * rayTab i1BGtBig i1BGtTauH id 1 (-1) true i1WB2Gt3 V Z +
      V ^ 2 * rayTab i1BGtBig i1BGtTauH id 1 (-1) true i1BA V Z +
      12 * (8 * V - 1) * rayTab i1BGtBig i1BGtTauH id 1 (-1) true i1WB2Gt6 V Z =
    2 * ((V + 1) * i1CorrSum i1CorrHGtT0_1 V + V * i1CorrSum i1CorrHGtT0_2 V +
        V ^ 2 * i1CorrSum i1CorrHGtT0_3 V) +
      2 * Z * ((V + 1) * i1CorrSum i1CorrHGtT1_1 V + V * i1CorrSum i1CorrHGtT1_2 V +
        V ^ 2 * i1CorrSum i1CorrHGtT1_3 V) := by
  have h := rayId_eq (by decide +kernel) i1BGtH_id_check V Z
  simp only [i1BGtHP, i1BGtHQ, rayIdL, rayIdR, rayPoly, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at h
  push_cast at h
  linear_combination h

/-- **Chart `gt`, `w = ∞`.** Here `Z = log w`, and the letters in `s` are not divided by `w`. -/
theorem i1BGtPhi_id (V Z : ℝ) :
    rayTab (fun _ => false) i1BGtTau id 0 (-1 / 2) false i1WB2Gt6 V Z =
      2 * i1CorrSum i1CorrPhiGtT0_1 V + 2 * Z * i1CorrSum i1CorrPhiGtT1_1 V := by
  have h := rayId_eq (big := fun _ => false) (τ := i1BGtTau) (σ := id) (a := 0) (b := -1 / 2)
    (top := false) (P := [([(1, 0)], i1WB2Gt6)])
    (Q := [([(2, 0)], 0, i1CorrPhiGtT0_1), ([(2, 0)], 1, i1CorrPhiGtT1_1)])
    (by decide +kernel) (by decide +kernel) V Z
  simp only [rayIdL, rayIdR, rayPoly, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at h
  push_cast at h
  linear_combination h

end QED.ThreeLoopE

end

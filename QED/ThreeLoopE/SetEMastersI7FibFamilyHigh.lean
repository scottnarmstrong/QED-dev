/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibData
public import QED.ThreeLoopE.SetEMastersI7FibKernel

/-!
# Moving letters of the last fibration of the I7 fiber, upper half
-/

@[expose] public section

open Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

/-- The moving letters. -/
noncomputable def i7FibCHigh : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | 2, y => y / (y + 1)
  | 3, y => 1 / (y + 1)
  | 4, y => y / (y + 1)^2
  | 5, y => y + 1
  | 6, y => (y + 1) / y
  | 7, y => (y + 1)^2 / y
  | 8, y => 1 / y
  | _, _ => 0

/-- Derivatives of the moving letters. -/
noncomputable def i7FibDHigh : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, y => 1 / (y + 1)^2
  | 3, y => -1 / (y + 1)^2
  | 4, y => (1 - y) / (y + 1)^3
  | 5, _ => 1
  | 6, y => -1 / y^2
  | 7, y => ((y - 1) * (y + 1)) / y^2
  | 8, y => -1 / y^2
  | _, _ => 0

/-- Limit letters at the base point. -/
noncomputable def i7FibLimHigh : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => 1

theorem i7Fib_familyHigh (s : ℝ) :
    MwordFamily i7FibTabHigh 1 s i7FibCHigh i7FibDHigh
      i7FibKerB i7FibLimHigh where
  zero _ := rfl
  zero' _ := rfl
  pos i h0 hi y hy := by
    have hy1 : 0 < y := hy.1
    simp only [i7FibTabHigh, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [i7FibCHigh] <;> positivity
  deriv i h0 hi y hy := by
    have hy1 : 0 < y := hy.1
    simp only [i7FibTabHigh, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact hasDerivAt_const y _
    · refine i7Fib_deriv_ratio (0) (1) (0) (0) (0)
        (1) (1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCHigh]
      · positivity
      · i7fib_ratio [i7FibDHigh]
    · refine i7Fib_deriv_ratio (1) (0) (0) (0) (0)
        (1) (1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCHigh]
      · positivity
      · i7fib_ratio [i7FibDHigh]
    · refine i7Fib_deriv_ratio (0) (1) (0) (0) (0)
        (1) (2) (1) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCHigh]
      · positivity
      · i7fib_ratio [i7FibDHigh]
    · refine i7Fib_deriv_ratio (1) (1) (0) (0) (0)
        (1) (0) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCHigh]
      · positivity
      · i7fib_ratio [i7FibDHigh]
    · refine i7Fib_deriv_ratio (1) (1) (0) (0) (0)
        (0) (1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCHigh]
      · positivity
      · i7fib_ratio [i7FibDHigh]
    · refine i7Fib_deriv_ratio (1) (2) (1) (0) (0)
        (0) (1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCHigh]
      · positivity
      · i7fib_ratio [i7FibDHigh]
    · refine i7Fib_deriv_ratio (1) (0) (0) (0) (0)
        (0) (1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCHigh]
      · positivity
      · i7fib_ratio [i7FibDHigh]
  cont i h0 hi := by
    simp only [i7FibTabHigh, List.length_cons, List.length_nil] at hi
    change ContinuousOn (fun y => i7FibDHigh i y) _
    interval_cases i <;> simp only [i7FibDHigh] <;> first
      | exact continuousOn_const
      | (refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
         have hy1 : 0 < y := hy.1
         positivity)
  good := i7FibKerB_good
  gap := by
    simp only [i7FibTabHigh, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro y hy <;> obtain ⟨hy1, hy2⟩ := hy <;>
      (simp only [i7FibCHigh, i7FibDHigh, i7FibKerB]
       push_cast
       have hy3 : 1 - y ≠ 0 := (sub_pos.2 hy2).ne'
       first
         | ring1
         | (field_simp; done)
         | (field_simp; ring1))
  lim_zero := rfl
  lim_pos i h0 hi := by
    simp only [i7FibTabHigh, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [i7FibTabHigh, MwordTable.leadOf, List.getD_cons_succ,
      List.getD_cons_zero, i7FibLimHigh] <;> positivity
  lead i h0 hi := by
    simp only [i7FibTabHigh, List.length_cons, List.length_nil] at hi
    interval_cases i
    · refine i7Fib_lead_ratio (0) (1) (0) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimHigh, i7FibTabHigh, MwordTable.leadOf]
      · i7fib_ratio [i7FibCHigh]
    · refine i7Fib_lead_ratio (1) (1) (0) (0) (0) (0)
        (1) (1) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimHigh, i7FibTabHigh, MwordTable.leadOf]
      · i7fib_ratio [i7FibCHigh]
    · refine i7Fib_lead_ratio (0) (1) (0) (0) (0) (0)
        (1) (1) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimHigh, i7FibTabHigh, MwordTable.leadOf]
      · i7fib_ratio [i7FibCHigh]
    · refine i7Fib_lead_ratio (1) (1) (0) (0) (0) (0)
        (1) (2) (1) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimHigh, i7FibTabHigh, MwordTable.leadOf]
      · i7fib_ratio [i7FibCHigh]
    · refine i7Fib_lead_ratio (0) (1) (1) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimHigh, i7FibTabHigh, MwordTable.leadOf]
      · i7fib_ratio [i7FibCHigh]
    · refine i7Fib_lead_ratio (-1) (1) (1) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimHigh, i7FibTabHigh, MwordTable.leadOf]
      · i7fib_ratio [i7FibCHigh]
    · refine i7Fib_lead_ratio (-1) (1) (2) (1) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimHigh, i7FibTabHigh, MwordTable.leadOf]
      · i7fib_ratio [i7FibCHigh]
    · refine i7Fib_lead_ratio (-1) (1) (0) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimHigh, i7FibTabHigh, MwordTable.leadOf]
      · i7fib_ratio [i7FibCHigh]
  atom := by
    simp only [i7FibTabHigh, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    i7fib_atom [i7FibLimHigh]

end QED.ThreeLoopE

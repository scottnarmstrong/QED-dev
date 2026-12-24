/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibData
public import QED.ThreeLoopE.SetEMastersI7FibKernel

/-!
# Moving letters of the third integration of the I7 fiber
-/

@[expose] public section

open Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

/-- The moving letters. -/
noncomputable def i7FibCA (s : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | 2, y => 1 / (y + 1)
  | 3, y => s / (s * y + s + y)
  | 4, y => (s * y + y + 1) / (y + 1)
  | 5, y => (s^2 * y + 2 * s * y + s + y) / (s * y + s + y)
  | 6, y => s / ((y + 1) * (s * y + s + y))
  | 7, y => (y * (s + 1)) / (s * y + s + y)
  | 8, y => (y * (s + 1)) / (s * y + y + 1)
  | 9, y => (y * (s + 1)^2) / (s^2 * y + 2 * s * y + s + y)
  | 10, y => (y^2 * (s + 1)) / s
  | 11, y => s / (y * (s + 1))
  | 12, y => (s^3 * (s + 1)) / (s * y + s + y)^4
  | 13, y => y
  | 14, _ => s + 1
  | 15, y => s * y + s + y
  | 16, y => s * y + y + 1
  | 17, y => s^2 * y + 2 * s * y + s + y
  | 18, _ => s
  | _, _ => 0

/-- Derivatives of the moving letters. -/
noncomputable def i7FibDA (s : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, y => -1 / (y + 1)^2
  | 3, y => (-s * (s + 1)) / (s * y + s + y)^2
  | 4, y => s / (y + 1)^2
  | 5, y => (s^2 * (s + 1)) / (s * y + s + y)^2
  | 6, y => (-s * (2 * s * y + 2 * s + 2 * y + 1)) / ((y + 1)^2 * (s * y + s + y)^2)
  | 7, y => (s * (s + 1)) / (s * y + s + y)^2
  | 8, y => (s + 1) / (s * y + y + 1)^2
  | 9, y => (s * (s + 1)^2) / (s^2 * y + 2 * s * y + s + y)^2
  | 10, y => (2 * y * (s + 1)) / s
  | 11, y => (-s) / (y^2 * (s + 1))
  | 12, y => (-4 * s^3 * (s + 1)^2) / (s * y + s + y)^5
  | 13, _ => 1
  | 14, _ => 0
  | 15, _ => s + 1
  | 16, _ => s + 1
  | 17, _ => (s + 1)^2
  | 18, _ => 0
  | _, _ => 0

/-- Limit letters at the base point. -/
noncomputable def i7FibLimA (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (s + 1) / s
  | 3 => s + 1
  | 4 => (s + 1)^2 / s
  | 5 => s / (s + 1)
  | 6 => s
  | _ => 1

/-- Letters of the current variable. -/
noncomputable def i7FibRA (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1 / (s + 1)
  | 3 => s / (s + 1)
  | 4 => s / (s + 1)^2
  | 5 => (2 * s + 1) / (s + 1)
  | 6 => (s * (s + 2)) / (s + 1)^2
  | 7 => (s^2 + s + 1) / (s + 1)^2
  | _ => 1

theorem i7FibRA_pos {s : ℝ} (hs : 0 < s) : ∀ k, 0 < i7FibRA s (k + 1)
  | 0 => by simp only [i7FibRA]; positivity
  | 1 => by simp only [i7FibRA]; positivity
  | 2 => by simp only [i7FibRA]; positivity
  | 3 => by simp only [i7FibRA]; positivity
  | 4 => by simp only [i7FibRA]; positivity
  | 5 => by simp only [i7FibRA]; positivity
  | 6 => by simp only [i7FibRA]; positivity
  | _ + 7 => by simp [i7FibRA]

theorem i7Fib_familyA {s : ℝ} (hs : 0 < s) (B : ℝ) :
    MwordFamily i7FibTabA B s (i7FibCA s) (i7FibDA s)
      (i7FibKernel (i7FibRA s)) (i7FibLimA s) where
  zero _ := rfl
  zero' _ := rfl
  pos i h0 hi y hy := by
    have hy1 : 0 < y := hy.1
    simp only [i7FibTabA, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [i7FibCA] <;> positivity
  deriv i h0 hi y hy := by
    have hy1 : 0 < y := hy.1
    simp only [i7FibTabA, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact hasDerivAt_const y _
    · refine i7Fib_deriv_ratio (1) (0) (0) (0) (0)
        (1) (1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (s) (0) (0) (0) (0)
        (s) (s + 1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (1) (s + 1) (0) (0) (0)
        (1) (1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (s) ((s + 1)^2) (0) (0) (0)
        (s) (s + 1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (s) (0) (0) (0) (0)
        (s) (2 * s + 1) (s + 1) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (0) (s + 1) (0) (0) (0)
        (s) (s + 1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (0) (s + 1) (0) (0) (0)
        (1) (s + 1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (0) ((s + 1)^2) (0) (0) (0)
        (s) ((s + 1)^2) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (0) (0) (s + 1) (0) (0)
        (s) (0) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (s) (0) (0) (0) (0)
        (0) (s + 1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (s^3 * (s + 1)) (0) (0) (0) (0)
        (s^4) (4 * s^3 * (s + 1)) (6 * s^2 * (s + 1)^2) (4 * s * (s + 1)^3) ((s +
      1)^4) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · exact hasDerivAt_id' y
    · exact hasDerivAt_const y _
    · refine i7Fib_deriv_ratio (s) (s + 1) (0) (0) (0)
        (1) (0) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (1) (s + 1) (0) (0) (0)
        (1) (0) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · refine i7Fib_deriv_ratio (s) ((s + 1)^2) (0) (0) (0)
        (1) (0) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCA]
      · positivity
      · i7fib_ratio [i7FibDA]
    · exact hasDerivAt_const y _
  cont i h0 hi := by
    simp only [i7FibTabA, List.length_cons, List.length_nil] at hi
    change ContinuousOn (fun y => i7FibDA s i y) _
    interval_cases i <;> simp only [i7FibDA] <;> first
      | exact continuousOn_const
      | (refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
         have hy1 : 0 < y := hy.1
         positivity)
  good := i7Fib_kernel_good rfl (i7FibRA_pos hs) B
  gap := by
    simp only [i7FibTabA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro y hy <;> obtain ⟨hy1, _⟩ := hy <;>
      (simp only [i7FibCA, i7FibDA, i7FibKernel, i7FibRA]
       push_cast
       first
         | ring1
         | (field_simp; done)
         | (field_simp; ring1))
  lim_zero := rfl
  lim_pos i h0 hi := by
    simp only [i7FibTabA, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [i7FibTabA, MwordTable.leadOf, List.getD_cons_succ,
      List.getD_cons_zero, i7FibLimA] <;> positivity
  lead i h0 hi := by
    simp only [i7FibTabA, List.length_cons, List.length_nil] at hi
    interval_cases i
    · refine i7Fib_lead_ratio (0) (1) (0) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (1) (0) (0) (0) (0)
        (1) (1) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (s) (0) (0) (0) (0)
        (s) (s + 1) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (1) (s + 1) (0) (0) (0)
        (1) (1) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (s) ((s + 1)^2) (0) (0) (0)
        (s) (s + 1) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (s) (0) (0) (0) (0)
        (s) (2 * s + 1) (s + 1) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (1) (s + 1) (0) (0) (0) (0)
        (s) (s + 1) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (1) (s + 1) (0) (0) (0) (0)
        (1) (s + 1) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (1) ((s + 1)^2) (0) (0) (0) (0)
        (s) ((s + 1)^2) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (2) (s + 1) (0) (0) (0) (0)
        (s) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (-1) (s) (0) (0) (0) (0)
        (s + 1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (s^3 * (s + 1)) (0) (0) (0) (0)
        (s^4) (4 * s^3 * (s + 1)) (6 * s^2 * (s + 1)^2) (4 * s * (s + 1)^3) ((s +
      1)^4) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (1) (1) (0) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (s + 1) (0) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (s) (s + 1) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (1) (s + 1) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (s) ((s + 1)^2) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
    · refine i7Fib_lead_ratio (0) (s) (0) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimA, i7FibTabA, MwordTable.leadOf]
      · i7fib_ratio [i7FibCA]
  atom := by
    simp only [i7FibTabA, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      i7fib_atom [i7FibLimA]

end QED.ThreeLoopE

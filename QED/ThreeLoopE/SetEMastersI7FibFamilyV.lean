/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7FibData
public import QED.ThreeLoopE.SetEMastersI7FibKernel

/-!
# Moving letters of the second integration of the I7 fiber
-/

@[expose] public section

open Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

/-- The moving letters. -/
noncomputable def i7FibCV (s : ℝ) (a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | 2, y => (a * (s + 1)) / ((y + 1) * (a * s + a + s))
  | 3, y => (a * (s + 1)) / (a * s + a * y + a + y + 1)
  | 4, y => (a * (s + 1)^2) / (a * s^2 + a * s * y + 2 * a * s + a * y + a + s * y + s)
  | 5, y => (a^2 * y * (s + 1)) / ((y + 1) * (a^2 * s * y + a^2 * y + 2 * a * s * y + a * y +
      s * y + s))
  | 6, y => (a * s * y + a * y + s * y + s) / (a * y * (s + 1))
  | 7, y => (s * (s + 1) * (a * s * y + a * y + s * y + s)^2) / (y^3 * (a * s + a + s)^4)
  | 8, _ => s / (a * (s + 1))
  | _, _ => 0

/-- Derivatives of the moving letters. -/
noncomputable def i7FibDV (s : ℝ) (a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, y => (-a * (s + 1)) / ((y + 1)^2 * (a * s + a + s))
  | 3, y => (-a * (a + 1) * (s + 1)) / (a * s + a * y + a + y + 1)^2
  | 4, y => (-a * (s + 1)^2 * (a * s + a + s)) / (a * s^2 + a * s * y + 2 * a * s + a * y + a +
      s * y + s)^2
  | 5, y => (-a^2 * (s + 1) * (a^2 * s * y^2 + a^2 * y^2 + 2 * a * s * y^2 + a * y^2 +
      s * y^2 - s)) / ((y + 1)^2 * (a^2 * s * y + a^2 * y + 2 * a * s * y + a * y + s * y + s)^2)
  | 6, y => (-s) / (a * y^2 * (s + 1))
  | 7, y => (-s * (s + 1) * (a * s * y + a * y + s * y + s) * (a * s * y + a * y + s * y +
      3 * s)) / (y^4 * (a * s + a + s)^4)
  | 8, _ => 0
  | _, _ => 0

/-- Limit letters at the base point. -/
noncomputable def i7FibLimV (s : ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (a * (s + 1)) / (a * s + a + s)
  | 3 => (a * (s + 1)) / (a * s + a + 1)
  | 4 => (a * (s + 1)^2) / (a * s^2 + 2 * a * s + a + s)
  | 5 => (a^2 * (s + 1)) / s
  | 6 => s / (a * (s + 1))
  | 7 => (s^3 * (s + 1)) / (a * s + a + s)^4
  | 8 => a
  | 9 => s + 1
  | 10 => a * s + a + s
  | 11 => a * s + a + 1
  | 12 => a * s^2 + 2 * a * s + a + s
  | 13 => s
  | _ => 1

/-- Letters of the current variable. -/
noncomputable def i7FibRV (s : ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1 / (a + 1)
  | 3 => s / (a * s + a + s)
  | 4 => (a * s + a + 1) / (a + 1)
  | 5 => (a * s^2 + 2 * a * s + a + s) / (a * s + a + s)
  | 6 => s / ((a + 1) * (a * s + a + s))
  | _ => 1

theorem i7FibRV_pos {s a : ℝ} (hs : 0 < s) (ha : 0 < a) : ∀ k, 0 < i7FibRV s a (k + 1)
  | 0 => by simp only [i7FibRV]; positivity
  | 1 => by simp only [i7FibRV]; positivity
  | 2 => by simp only [i7FibRV]; positivity
  | 3 => by simp only [i7FibRV]; positivity
  | 4 => by simp only [i7FibRV]; positivity
  | 5 => by simp only [i7FibRV]; positivity
  | _ + 6 => by simp [i7FibRV]

theorem i7Fib_familyV {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (B : ℝ) :
    MwordFamily i7FibTabV B s (i7FibCV s a) (i7FibDV s a)
      (i7FibKernel (i7FibRV s a)) (i7FibLimV s a) where
  zero _ := rfl
  zero' _ := rfl
  pos i h0 hi y hy := by
    have hy1 : 0 < y := hy.1
    simp only [i7FibTabV, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [i7FibCV] <;> positivity
  deriv i h0 hi y hy := by
    have hy1 : 0 < y := hy.1
    simp only [i7FibTabV, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact hasDerivAt_const y _
    · refine i7Fib_deriv_ratio (a * (s + 1)) (0) (0) (0) (0)
        (a * s + a + s) (a * s + a + s) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCV]
      · positivity
      · i7fib_ratio [i7FibDV]
    · refine i7Fib_deriv_ratio (a * (s + 1)) (0) (0) (0) (0)
        (a * s + a + 1) (a + 1) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCV]
      · positivity
      · i7fib_ratio [i7FibDV]
    · refine i7Fib_deriv_ratio (a * (s + 1)^2) (0) (0) (0) (0)
        (a * s^2 + 2 * a * s + a + s) (a * s + a + s) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCV]
      · positivity
      · i7fib_ratio [i7FibDV]
    · refine i7Fib_deriv_ratio (0) (a^2 * (s + 1)) (0) (0) (0)
        (s) (a^2 * s + a^2 + 2 * a * s + a + 2 * s) ((a + 1) * (a * s + a +
      s)) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCV]
      · positivity
      · i7fib_ratio [i7FibDV]
    · refine i7Fib_deriv_ratio (s) (a * s + a + s) (0) (0) (0)
        (0) (a * (s + 1)) (0) (0) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCV]
      · positivity
      · i7fib_ratio [i7FibDV]
    · refine i7Fib_deriv_ratio (s^3 * (s + 1)) (2 * s^2 * (s + 1) * (a * s + a + s)) (s * (s +
      1) * (a * s + a + s)^2) (0) (0)
        (0) (0) (0) ((a * s + a + s)^4) (0) (fun t => ?_) ?_ ?_
      · i7fib_quot [i7FibCV]
      · positivity
      · i7fib_ratio [i7FibDV]
    · exact hasDerivAt_const y _
  cont i h0 hi := by
    simp only [i7FibTabV, List.length_cons, List.length_nil] at hi
    change ContinuousOn (fun y => i7FibDV s a i y) _
    interval_cases i <;> simp only [i7FibDV] <;> first
      | exact continuousOn_const
      | (refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
         have hy1 : 0 < y := hy.1
         positivity)
  good := i7Fib_kernel_good rfl (i7FibRV_pos hs ha) B
  gap := by
    simp only [i7FibTabV, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro y hy <;> obtain ⟨hy1, _⟩ := hy <;>
      (simp only [i7FibCV, i7FibDV, i7FibKernel, i7FibRV]
       push_cast
       first
         | ring1
         | (field_simp; done)
         | (field_simp; ring1))
  lim_zero := rfl
  lim_pos i h0 hi := by
    simp only [i7FibTabV, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [i7FibTabV, MwordTable.leadOf, List.getD_cons_succ,
      List.getD_cons_zero, i7FibLimV] <;> positivity
  lead i h0 hi := by
    simp only [i7FibTabV, List.length_cons, List.length_nil] at hi
    interval_cases i
    · refine i7Fib_lead_ratio (0) (1) (0) (0) (0) (0)
        (1) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimV, i7FibTabV, MwordTable.leadOf]
      · i7fib_ratio [i7FibCV]
    · refine i7Fib_lead_ratio (0) (a * (s + 1)) (0) (0) (0) (0)
        (a * s + a + s) (a * s + a + s) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimV, i7FibTabV, MwordTable.leadOf]
      · i7fib_ratio [i7FibCV]
    · refine i7Fib_lead_ratio (0) (a * (s + 1)) (0) (0) (0) (0)
        (a * s + a + 1) (a + 1) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimV, i7FibTabV, MwordTable.leadOf]
      · i7fib_ratio [i7FibCV]
    · refine i7Fib_lead_ratio (0) (a * (s + 1)^2) (0) (0) (0) (0)
        (a * s^2 + 2 * a * s + a + s) (a * s + a +
      s) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimV, i7FibTabV, MwordTable.leadOf]
      · i7fib_ratio [i7FibCV]
    · refine i7Fib_lead_ratio (1) (a^2 * (s + 1)) (0) (0) (0) (0)
        (s) (a^2 * s + a^2 + 2 * a * s + a + 2 * s) ((a + 1) * (a * s + a +
      s)) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimV, i7FibTabV, MwordTable.leadOf]
      · i7fib_ratio [i7FibCV]
    · refine i7Fib_lead_ratio (-1) (s) (a * s + a + s) (0) (0) (0)
        (a * (s + 1)) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimV, i7FibTabV, MwordTable.leadOf]
      · i7fib_ratio [i7FibCV]
    · refine i7Fib_lead_ratio (-3) (s^3 * (s + 1)) (2 * s^2 * (s + 1) * (a * s + a +
      s)) (s * (s + 1) * (a * s + a + s)^2) (0) (0)
        ((a * s + a + s)^4) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimV, i7FibTabV, MwordTable.leadOf]
      · i7fib_ratio [i7FibCV]
    · refine i7Fib_lead_ratio (0) (s) (0) (0) (0) (0)
        (a * (s + 1)) (0) (0) (0) (0) (by positivity) ?_ fun y hy => ?_
      · i7fib_ratio [i7FibLimV, i7FibTabV, MwordTable.leadOf]
      · i7fib_ratio [i7FibCV]
  atom := by
    simp only [i7FibTabV, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      i7fib_atom [i7FibLimV]

end QED.ThreeLoopE

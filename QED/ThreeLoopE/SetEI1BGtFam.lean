/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BGtTab
public import QED.ThreeLoopE.SetEI1BPack
public import QED.ThreeLoopE.SetEI1BKer
public import QED.ThreeLoopE.SetEI1UStepFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The `s` step in the chart `gt`: the letters as a family in `g`

The letters `i1WB2SGt g` are quotients of polynomials of degree at most `2` in `g` with the limit
`1` for `g → 0`. `i1BGt_family` is the instance of `MwordFamily` for the table `i1BGtT`.
`i1BGtZ` lists the words that do not move and have the values of the constants of `WB2`.
-/

@[expose] public section

open Set Real QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H9Gt

/-- Products of the words `[0, 1]`, `[0, 1, 1]` (rows `1`, `2` of `i1BGtW`) with the values
`1, ζ(2), ζ(3), ζ(2)²`. -/
def i1BGtZ : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4097

/-- The kernels of the letters `i1WB2GGt` in `g`. -/
def i1BGtR : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- The letters in `s`, as quotients. -/
noncomputable def i1BGtRat : ℕ → I1URat
  | 0 => ((0, 0, 0), (1, 0, 0))
  | 1 => ((1, 0, 0), (1, 0, 0))
  | 2 => ((1, 2, 0), (1, 2, 1))
  | 3 => ((1, 2, 1), (1, 2, 2))
  | 4 => ((1, 0, 0), (1, 1, 0))
  | 5 => ((1, 2, 0), (1, 1, 0))
  | 6 => ((1, 2, 0), (1, 2, 2))
  | 7 => ((1, 1, 0), (1, 1, 1))
  | _ => ((1, 3, 2), (1, 3, 3))

theorem i1BGtRat_eq (g : ℝ) (k : ℕ) : i1uRat (i1BGtRat k) g = i1WB2SGt g k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [i1uRat, i1uQuad, i1BGtRat, i1WB2SGt] <;> congr 1 <;> ring

theorem i1BGt_gaps₁ {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1BGtT.gaps.take 18, I1UGap i1BKerX i1BGtRat y p := by
  simp only [i1BGtT, List.take_succ_cons, List.take_zero, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, I1UGap, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  and_intros <;> i1u_unfold [i1BGtRat, i1BKerX, i1BKer] <;> i1u_frac

theorem i1BGt_gaps₂ {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ i1BGtT.gaps.drop 18, I1UGap i1BKerX i1BGtRat y p := by
  simp only [i1BGtT, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, I1UGap, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  and_intros <;> i1u_unfold [i1BGtRat, i1BKerX, i1BKer] <;> i1u_frac

/-- **The family of the letters in `s`.** -/
theorem i1BGt_family (B : ℝ) : MwordFamily i1BGtT B 0 (fun i => i1uRat (i1BGtRat i))
    (fun i => i1uRat' (i1BGtRat i)) i1BKerX i1BLim := by
  refine i1u_family rfl (fun i hi h0 y hy => ?_) (i1BKerX_good B) (fun p hp y hy => ?_)
    (by simp [i1BLim]) (fun i hi h0 => ?_) (fun i hi h0 => ?_) (by simp [i1BGtT])
  · simp only [i1BGtT, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_unfold [i1BGtRat] <;> constructor <;> positivity
  · rcases List.mem_append.1 (show p ∈ i1BGtT.gaps.take 18 ++ i1BGtT.gaps.drop 18 by
      rwa [List.take_append_drop]) with h | h
    · exact i1BGt_gaps₁ hy p h
    · exact i1BGt_gaps₂ hy p h
  · simp only [i1BGtT, List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [i1BGtT, i1BLim, MwordTable.leadOf]
  · simp only [i1BGtT, List.length_cons, List.length_nil] at hi
    interval_cases i <;> i1u_lead [i1BGtT, i1BGtRat, i1BLim, ite_true, one_ne_zero, ite_false]

end QED.ThreeLoopE.H9Gt

end

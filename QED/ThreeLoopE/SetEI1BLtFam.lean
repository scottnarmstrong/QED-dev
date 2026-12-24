/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BKer
public import QED.ThreeLoopE.SetEI1BLtTab
public import QED.ThreeLoopE.SetEI1BPack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# The `s` step in the chart `lt`: the letters as a family in `g`

The letters `i1WB2SLt g` are `g ^ (-2)` times a quotient of polynomials with the limit `1` for
`g → 0`. Letter `9` is the constant `1`; it is needed for the constants `ζ(2)`, `ζ(3)` of `WB2`.
`i1BLt_family` is the instance of `MwordFamily` for the table `i1BLtT`.
-/

@[expose] public section

open Set Real Filter QED.Polylog QED.Polylog.MwordPacked

namespace QED.ThreeLoopE.H9Lt

/-- Products of the words `[0, 9]`, `[0, 9, 9]` (rows `1`, `2` of `i1BLtW`) with the values
`1, ζ(2), ζ(3), ζ(2)²`. -/
def i1BLtZ : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4097

/-- The kernels in `g` of the letters `i1WB2GLt`. -/
def i1BLtR : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | _ => 1

/-- Coefficients of the numerators. -/
noncomputable def i1BLtNum : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ
  | 0 => (0, 0, 0, 0, 0)
  | 1 => (1, 2, 0, 0, 0)
  | 2 => (1, 2, 1, 0, 0)
  | 3 => (1, 1, 0, 0, 0)
  | 4 => (1, 3, 2, 0, 0)
  | 5 => (1, 4, 6, 4, 1)
  | 6 => (1, 4, 5, 2, 0)
  | 7 => (1, 3, 3, 1, 0)
  | 8 => (1, 5, 9, 7, 2)
  | _ => (0, 0, 1, 0, 0)

/-- Coefficients of the denominators, without the factor `g ^ 2`. -/
noncomputable def i1BLtDen : ℕ → ℝ × ℝ × ℝ
  | 5 => (1, 2, 2)
  | 6 => (1, 2, 2)
  | 7 => (1, 1, 1)
  | 8 => (1, 3, 3)
  | _ => (1, 0, 0)

/-- The letters in `s`, as quotients. -/
noncomputable def i1BLtC (k : ℕ) (y : ℝ) : ℝ :=
  let n := i1BLtNum k; let d := i1BLtDen k
  (n.1 + n.2.1 * y + n.2.2.1 * y ^ 2 + n.2.2.2.1 * y ^ 3 + n.2.2.2.2 * y ^ 4) /
    (0 + 0 * y + d.1 * y ^ 2 + d.2.1 * y ^ 3 + d.2.2 * y ^ 4)

/-- Their derivatives. -/
noncomputable def i1BLtC' (k : ℕ) (y : ℝ) : ℝ :=
  let n := i1BLtNum k; let d := i1BLtDen k
  ((n.2.1 + 2 * n.2.2.1 * y + 3 * n.2.2.2.1 * y ^ 2 + 4 * n.2.2.2.2 * y ^ 3) *
      (0 + 0 * y + d.1 * y ^ 2 + d.2.1 * y ^ 3 + d.2.2 * y ^ 4) -
    (n.1 + n.2.1 * y + n.2.2.1 * y ^ 2 + n.2.2.2.1 * y ^ 3 + n.2.2.2.2 * y ^ 4) *
      (0 + 2 * d.1 * y + 3 * d.2.1 * y ^ 2 + 4 * d.2.2 * y ^ 3)) /
    (0 + 0 * y + d.1 * y ^ 2 + d.2.1 * y ^ 3 + d.2.2 * y ^ 4) ^ 2

theorem i1BLtC_eq {g : ℝ} (hg : 0 < g) {k : ℕ} (hk : k < 9) : i1BLtC k g = i1WB2SLt g k := by
  interval_cases k <;> simp only [i1BLtC, i1BLtNum, i1BLtDen, i1WB2SLt] <;> field_simp <;> ring

theorem i1BLtDen_pos (k : ℕ) {y : ℝ} (hy : 0 < y) :
    0 < 0 + 0 * y + (i1BLtDen k).1 * y ^ 2 + (i1BLtDen k).2.1 * y ^ 3 +
      (i1BLtDen k).2.2 * y ^ 4 := by
  unfold i1BLtDen
  split <;> simp only [] <;> positivity

/-- The relation for one gap of the table. -/
def I1BLtGap (y : ℝ) (p : ℕ × ℕ × List (ℕ × ℤ)) : Prop :=
  (p.2.2.map fun k => (k.2 : ℝ) * i1BKerX k.1 y).sum * (i1BLtC p.1 y - i1BLtC p.2.1 y) =
    i1BLtC' p.1 y - i1BLtC' p.2.1 y

/-- Prove a part of the relations. -/
macro "i1bLt_gaps" : tactic => `(tactic| (
  simp only [i1BLtT, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, I1BLtGap,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Int.cast_neg,
    Int.cast_ofNat]
  and_intros <;> simp only [i1BLtC, i1BLtC', i1BLtNum, i1BLtDen, i1BKerX, i1BKer, mul_zero,
    zero_mul, add_zero, zero_add, one_mul, mul_one, sub_zero, zero_sub, zero_div] <;>
    first | ring1 | (field_simp; done) | (field_simp; ring)))

theorem i1BLt_gaps₁ {y : ℝ} (hy : 0 < y) : ∀ p ∈ i1BLtT.gaps.take 12, I1BLtGap y p := by
  i1bLt_gaps

theorem i1BLt_gaps₂ {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ (i1BLtT.gaps.drop 12).take 12, I1BLtGap y p := by
  i1bLt_gaps

theorem i1BLt_gaps₃ {y : ℝ} (hy : 0 < y) :
    ∀ p ∈ (i1BLtT.gaps.drop 12).drop 12, I1BLtGap y p := by
  i1bLt_gaps

/-- **The family of the letters in `s`.** -/
theorem i1BLt_family (B : ℝ) : MwordFamily i1BLtT B 0 i1BLtC i1BLtC' i1BKerX i1BLim where
  zero y := by simp [i1BLtC, i1BLtNum]
  zero' y := by simp [i1BLtC', i1BLtNum]
  pos i hi hl y hy := by
    have h := hy.1
    refine div_pos ?_ (i1BLtDen_pos i h)
    simp only [i1BLtT, List.length_cons, List.length_nil] at hl
    interval_cases i <;> simp only [i1BLtNum] <;> positivity
  deriv i _ _ y hy := by
    refine i7Fib_deriv_ratio (i1BLtNum i).1 (i1BLtNum i).2.1 (i1BLtNum i).2.2.1
      (i1BLtNum i).2.2.2.1 (i1BLtNum i).2.2.2.2 0 0 (i1BLtDen i).1 (i1BLtDen i).2.1
      (i1BLtDen i).2.2 (fun t => rfl) (i1BLtDen_pos i hy.1).ne' rfl
  cont i _ _ := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
    exact pow_ne_zero 2 (i1BLtDen_pos i hy.1).ne'
  good := i1BKerX_good B
  gap p hp y hy := by
    rcases List.mem_append.1 (show p ∈ i1BLtT.gaps.take 12 ++ i1BLtT.gaps.drop 12 by
      rwa [List.take_append_drop]) with h | h
    · exact i1BLt_gaps₁ hy.1 p h
    · rcases List.mem_append.1 (show p ∈ (i1BLtT.gaps.drop 12).take 12 ++
        (i1BLtT.gaps.drop 12).drop 12 by rwa [List.take_append_drop]) with h | h
      · exact i1BLt_gaps₂ hy.1 p h
      · exact i1BLt_gaps₃ hy.1 p h
  lim_zero := by simp [i1BLim]
  lim_pos i hi hl := by
    simp only [i1BLtT, List.length_cons, List.length_nil] at hl
    interval_cases i <;> simp [i1BLtT, i1BLim, MwordTable.leadOf]
  lead i hi hl := by
    have hl' : i < 9 ∨ i = 9 := by
      simp only [i1BLtT, List.length_cons, List.length_nil] at hl
      omega
    rcases hl' with h | rfl
    · have h1 : i1BLtT.leadOf i = (-2, 1) := by interval_cases i <;> rfl
      have h2 : (i1BLtNum i).1 = 1 ∧ (i1BLtDen i).1 = 1 := by
        interval_cases i <;> exact ⟨rfl, rfl⟩
      rw [h1]
      refine i7Fib_lead_ratio (-2) (i1BLtNum i).1 (i1BLtNum i).2.1 (i1BLtNum i).2.2.1
        (i1BLtNum i).2.2.2.1 (i1BLtNum i).2.2.2.2 (i1BLtDen i).1 (i1BLtDen i).2.1
        (i1BLtDen i).2.2 0 0 (by simp [h2.2]) (by simp [h2, i1BLim]) fun y hy => ?_
      rw [zpow_neg, ← div_eq_inv_mul, div_div, i1BLtC]
      norm_cast
      congr 1
      ring
    · refine i7Fib_lead_ratio 0 1 0 0 0 0 1 0 0 0 0 one_ne_zero (by simp [i1BLtT,
        MwordTable.leadOf, i1BLim]) fun y hy => ?_
      simp only [i1BLtC, i1BLtNum, i1BLtDen]
      field_simp
  atom := by simp [i1BLtT]

end QED.ThreeLoopE.H9Lt

end

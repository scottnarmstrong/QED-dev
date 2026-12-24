/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1H8Table
public import QED.ThreeLoopE.SetEI1TabWB1

/-!
# The principal value over `u` of the table `WB1` in the two charts

The rows of `i1B1Gt` and `i1B1Lt` as lists, and `h8_table` for them. The numbers and orders of the
poles are checked for all 42 rows against the definition of the table. The vanishing of the rows
`i1BGt13`, `i1BGt14`, `i1BLt13`, `i1BLt18`, `i1BLt19` at their second root is a hypothesis;
`h8_table_root` reduces it to an identity between values at the root.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog

namespace QED.ThreeLoopE

variable {s g : ℝ}

/-- The rows of `i1B1Gt`: coefficient, number and order of the pole, words. -/
noncomputable def i1BRowsGt (s g : ℝ) : List (ℝ × ℕ × ℕ × List I1B1Term) :=
  [(i1BNGt s g 1 / i1BDGt s g 1, 0, 1, i1BGt1),
    (i1BNGt s g 2 / i1BDGt s g 2, 14, 1, i1BGt2),
    (i1BNGt s g 3 / i1BDGt s g 3, 3, 1, i1BGt3),
    (i1BNGt s g 4 / i1BDGt s g 4, 3, 1, i1BGt4),
    (i1BNGt s g 5 / i1BDGt s g 5, 3, 1, i1BGt5),
    (i1BNGt s g 6 / i1BDGt s g 6, 3, 1, i1BGt6),
    (i1BNGt s g 7 / i1BDGt s g 7, 3, 1, i1BGt7),
    (i1BNGt s g 8 / i1BDGt s g 8, 3, 1, i1BGt8),
    (i1BNGt s g 9 / i1BDGt s g 9, 3, 1, i1BGt9),
    (i1BNGt s g 10 / i1BDGt s g 10, 3, 1, i1BGt10),
    (i1BNGt s g 11 / i1BDGt s g 11, 3, 2, i1BGt11),
    (i1BNGt s g 12 / i1BDGt s g 12, 3, 2, i1BGt12),
    (i1BNGt s g 13 / i1BDGt s g 13, 4, 1, i1BGt13),
    (i1BNGt s g 14 / i1BDGt s g 14, 4, 1, i1BGt14),
    (i1BNGt s g 15 / i1BDGt s g 15, 5, 1, i1BGt15),
    (i1BNGt s g 16 / i1BDGt s g 16, 5, 1, i1BGt16),
    (i1BNGt s g 17 / i1BDGt s g 17, 5, 1, i1BGt17),
    (i1BNGt s g 18 / i1BDGt s g 18, 5, 1, i1BGt18),
    (i1BNGt s g 19 / i1BDGt s g 19, 7, 1, i1BGt19),
    (i1BNGt s g 20 / i1BDGt s g 20, 12, 1, i1BGt20),
    (i1BNGt s g 21 / i1BDGt s g 21, 13, 1, i1BGt21)]

theorem i1BGt_eq_rows (u : ℝ) : i1B1Gt s g u = ((i1BRowsGt s g).map fun ρ =>
    ρ.1 / (u + i1BUGt s g ρ.2.1) ^ ρ.2.2.1 *
      i1B1Sum (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt ρ.2.2.2 u s g).sum := by
  simp only [i1B1Gt, i1BRowGt, i1BRowsGt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, add_assoc]

/-- **The principal value of the table in the chart `gt`**, without the factor `p * q`. The pole is
the root of the letter 5. -/
theorem h8_i1BGt (hs : 0 < s) (hg : 0 < g)
    (h13 : Tendsto (fun u => i1B1Sum (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt i1BGt13 u s g)
      (𝓝[≠] (-i1BUGt s g 4)) (𝓝 0))
    (h14 : Tendsto (fun u => i1B1Sum (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt i1BGt14 u s g)
      (𝓝[≠] (-i1BUGt s g 4)) (𝓝 0)) :
    HasPVFP (fun u => u * i1B1Gt s g u) (-i1BUGt s g 5) ((i1BRowsGt s g).map fun ρ =>
      ρ.1 * h8TabV (i1BZGt s g) (i1BUGt s g) (i1BSGt g) i1BGGt ρ.2.1 ρ.2.2.1 ρ.2.2.2 s g).sum := by
  simp only [i1BGt_eq_rows]
  refine h8_table (i1BUGt_ok hs hg) (ia := 5) (by simp) _ ?_ ?_
  · simp [i1BRowsGt, h8Ok]
  · simp only [i1BRowsGt, List.forall_mem_cons]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, fun _ _ => h13, fun _ _ => h14, fun _ h => absurd rfl h,
      fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h, by simp,
      by simp, by simp, by simp⟩

/-- The rows of `i1B1Lt`: coefficient, number and order of the pole, words. -/
noncomputable def i1BRowsLt (s g : ℝ) : List (ℝ × ℕ × ℕ × List I1B1Term) :=
  [(i1BNLt s g 1 / i1BDLt s g 1, 0, 1, i1BLt1),
    (i1BNLt s g 2 / i1BDLt s g 2, 3, 1, i1BLt2),
    (i1BNLt s g 3 / i1BDLt s g 3, 3, 1, i1BLt3),
    (i1BNLt s g 4 / i1BDLt s g 4, 3, 1, i1BLt4),
    (i1BNLt s g 5 / i1BDLt s g 5, 3, 1, i1BLt5),
    (i1BNLt s g 6 / i1BDLt s g 6, 3, 1, i1BLt6),
    (i1BNLt s g 7 / i1BDLt s g 7, 3, 1, i1BLt7),
    (i1BNLt s g 8 / i1BDLt s g 8, 3, 1, i1BLt8),
    (i1BNLt s g 9 / i1BDLt s g 9, 3, 1, i1BLt9),
    (i1BNLt s g 10 / i1BDLt s g 10, 3, 2, i1BLt10),
    (i1BNLt s g 11 / i1BDLt s g 11, 3, 2, i1BLt11),
    (i1BNLt s g 12 / i1BDLt s g 12, 14, 1, i1BLt12),
    (i1BNLt s g 13 / i1BDLt s g 13, 5, 1, i1BLt13),
    (i1BNLt s g 14 / i1BDLt s g 14, 8, 1, i1BLt14),
    (i1BNLt s g 15 / i1BDLt s g 15, 8, 1, i1BLt15),
    (i1BNLt s g 16 / i1BDLt s g 16, 8, 1, i1BLt16),
    (i1BNLt s g 17 / i1BDLt s g 17, 8, 1, i1BLt17),
    (i1BNLt s g 18 / i1BDLt s g 18, 9, 1, i1BLt18),
    (i1BNLt s g 19 / i1BDLt s g 19, 9, 1, i1BLt19),
    (i1BNLt s g 20 / i1BDLt s g 20, 10, 1, i1BLt20),
    (i1BNLt s g 21 / i1BDLt s g 21, 12, 1, i1BLt21)]

theorem i1BLt_eq_rows (u : ℝ) : i1B1Lt s g u = ((i1BRowsLt s g).map fun ρ =>
    ρ.1 / (u + i1BULt s g ρ.2.1) ^ ρ.2.2.1 *
      i1B1Sum (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt ρ.2.2.2 u s g).sum := by
  simp only [i1B1Lt, i1BRowLt, i1BRowsLt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, add_assoc]

/-- **The principal value of the table in the chart `lt`**, without the factor `p * q`. The pole is
the root of the letter 8. -/
theorem h8_i1BLt (hs : 0 < s) (hg : 0 < g)
    (h13 : Tendsto (fun u => i1B1Sum (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt i1BLt13 u s g)
      (𝓝[≠] (-i1BULt s g 5)) (𝓝 0))
    (h18 : Tendsto (fun u => i1B1Sum (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt i1BLt18 u s g)
      (𝓝[≠] (-i1BULt s g 9)) (𝓝 0))
    (h19 : Tendsto (fun u => i1B1Sum (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt i1BLt19 u s g)
      (𝓝[≠] (-i1BULt s g 9)) (𝓝 0)) :
    HasPVFP (fun u => u * i1B1Lt s g u) (-i1BULt s g 8) ((i1BRowsLt s g).map fun ρ =>
      ρ.1 * h8TabV (i1BZLt s g) (i1BULt s g) (i1BSLt g) i1BGLt ρ.2.1 ρ.2.2.1 ρ.2.2.2 s g).sum := by
  simp only [i1BLt_eq_rows]
  refine h8_table (i1BULt_ok hs hg) (ia := 8) (by simp) _ ?_ ?_
  · simp [i1BRowsLt, h8Ok]
  · simp only [i1BRowsLt, List.forall_mem_cons]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, fun _ _ => h13, fun _ h => absurd rfl h,
      fun _ h => absurd rfl h, fun _ h => absurd rfl h, fun _ h => absurd rfl h,
      fun _ _ => h18, fun _ _ => h19, by simp, by simp, by simp⟩

end QED.ThreeLoopE

end

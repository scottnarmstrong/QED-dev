/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BGt1
public import QED.ThreeLoopE.SetEI1BGt2
public import QED.ThreeLoopE.SetEI1BGt3
public import QED.ThreeLoopE.SetEI1BPack
public import QED.ThreeLoopE.SetEI1Final
public import QED.ThreeLoopE.SetEI1TabWB2
public import QED.ThreeLoopE.SetEI1TabWB3
import Mathlib.Tactic.FieldSimp

/-!
# The finite part over `s` in the chart `gt`

The density `i1fKGt` with the table `WB2` is a combination of the poles `s / (s + c)` with
`c = 0, 1, (2 g + 1) / (g + 1) ^ 2` (`i1BGt_frac`). Every pole times a word in `s` has the word with
the letter `c` in front as its finite part (`pack_hasFP`). `i1B_gt_of_rows` takes as hypotheses that
the sums of these values are the three rows of `WB3gt`.
-/

@[expose] public section

open Real QED.Polylog

namespace QED.ThreeLoopE

namespace H9Gt

/-- The lists `P` with the poles `s / (s + c)`. -/
noncomputable def i1BGtPole (P : List (ℤ × ℕ × List I1TabTerm)) (s g : ℝ) : ℝ :=
  (P.map fun p => (p.1 : ℝ) * (s * (s + i1WB2SGt g p.2.1)⁻¹) *
    i1TabSum (i1WB2SGt g) i1WB2GGt p.2.2 s g).sum

theorem i1WB2SGt_nonneg {g : ℝ} (hg : 0 < g) (k : ℕ) : 0 ≤ i1WB2SGt g k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [i1WB2SGt] <;> positivity

/-- The density without the square roots. -/
theorem i1fKGt_eq {s g : ℝ} (hs : 0 < s) (hg : 0 < g) :
    i1fKGt i1TabWB2 s g = 2 * (1 + g) * (1 + s) * s / g ^ 2 * i1WB2Gt s g := by
  have hp : 0 < (1 + g) ^ 2 * (1 + s) / g ^ 2 - 1 := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hg hs]
  rw [i1fKGt, i1fGtP, i1TabWB2_gt hs hg]
  generalize (1 + g) ^ 2 * (1 + s) / g ^ 2 - 1 = p at hp
  field_simp

/-- **Partial fractions in `s`.** -/
theorem i1BGt_frac {s g : ℝ} (hs : 0 < s) (hg : 0 < g) :
    i1fKGt i1TabWB2 s g =
      g ^ 2 / (2 * (g + 1) * (2 * g + 1)) / 5 * i1BGtPole i1BGt1P s g +
      g ^ 4 / (2 * (g + 1) * (2 * g + 1) ^ 2) / 5 * i1BGtPole i1BGt2P s g +
      (-4 * g ^ 2 + 2 * g + 1) / (2 * (g + 1) * (2 * g + 1)) * i1BGtPole i1BGt3P s g := by
  have e0 : s * (s + 0)⁻¹ = 1 := by rw [add_zero, mul_inv_cancel₀ hs.ne']
  have hD : 0 < g ^ 2 * s + 2 * g * s + 2 * g + s + 1 := by positivity
  have e2 : (s + (2 * g + 1) / (g + 1) ^ 2)⁻¹ =
      (g + 1) ^ 2 / (g ^ 2 * s + 2 * g * s + 2 * g + s + 1) := by
    rw [inv_eq_iff_eq_inv, inv_div]
    field_simp
    ring
  rw [i1fKGt_eq hs hg, i1WB2Gt]
  simp only [i1BGtPole, i1BGt1P, i1BGt2P, i1BGt3P, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, i1WB2SGt, e0, e2]
  generalize i1TabSum _ _ i1WB2Gt1 s g = T1
  generalize i1TabSum _ _ i1WB2Gt2 s g = T2
  generalize i1TabSum _ _ i1WB2Gt3 s g = T3
  generalize i1TabSum _ _ i1WB2Gt4 s g = T4
  generalize i1TabSum _ _ i1WB2Gt5 s g = T5
  generalize i1TabSum _ _ i1WB2Gt6 s g = T6
  push_cast
  field_simp
  ring

end H9Gt

open H9Gt in
/-- **The finite part over `s` in the chart `gt`, from the three rows.** -/
theorem i1B_gt_of_rows {g : ℝ} (hg : 0 < g)
    (h1 : packVal (fun w => mwordInf (w.map (i1WB2SGt g))) (fun w => mword (w.map i1WB2GGt) g)
      i1BGt1P = ((5 : ℤ) : ℝ) * i1BSum i1BWB3Gt1 g)
    (h2 : packVal (fun w => mwordInf (w.map (i1WB2SGt g))) (fun w => mword (w.map i1WB2GGt) g)
      i1BGt2P = ((5 : ℤ) : ℝ) * i1BSum i1BWB3Gt2 g)
    (h3 : packVal (fun w => mwordInf (w.map (i1WB2SGt g))) (fun w => mword (w.map i1WB2GGt) g)
      i1BGt3P = ((1 : ℤ) : ℝ) * i1BSum i1BWB3Gt3 g) :
    HasFP (fun s => i1fKGt i1TabWB2 s g) (i1BTabWB3gt g) := by
  have H (P : List (ℤ × ℕ × List I1TabTerm)) := pack_hasFP (L := i1WB2GGt) (i1WB2SGt_nonneg hg) g P
  refine ((((H i1BGt1P).const_mul (g ^ 2 / (2 * (g + 1) * (2 * g + 1)) / 5)).add
    ((H i1BGt2P).const_mul (g ^ 4 / (2 * (g + 1) * (2 * g + 1) ^ 2) / 5))).add
    ((H i1BGt3P).const_mul ((-4 * g ^ 2 + 2 * g + 1) / (2 * (g + 1) * (2 * g + 1))))).congr
      (fun s hs => (i1BGt_frac hs hg).symm) |>.congr_val ?_
  rw [h1, h2, h3, i1BTabWB3gt]
  push_cast
  ring

end QED.ThreeLoopE

end

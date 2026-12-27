/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Statement
import QED.FourLoop.SetFourA.Num.ClosedBubble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The factors of the electron line in closed form

The electron mass is `1`.

* `root_closed`: `√(1 + 4 / Q²) - 1 = 2 decay Q / Q`;
* `angle_closed`: the angle term of the two photons other than `i` is `angleClosed x r w i`;
* `angle_swap`: the angle term is symmetric in the two lengths.
-/

@[expose] public section

open Set
open QED.TotalProof.Lbl (root angleZ angleTerm)

namespace QED.FourLoop.SetFourA.Num

/-- The root of the electron line in terms of `decay Q`. -/
theorem root_closed {Q : ℝ} (hQ : 0 < Q) : root Q 1 - 1 = 2 * decay Q / Q := by
  have e : 1 + 4 * 1 ^ 2 / Q ^ 2 = (Q ^ 2 + 4) / Q ^ 2 := by
    field_simp
  have h := length_decay hQ.le
  rw [root, e, Real.sqrt_div' _ (sq_nonneg Q), Real.sqrt_sq hQ.le, root_decay hQ.le,
    div_sub_one hQ.ne']
  congr 1
  linear_combination -h

/-- The product of the angular averages is the product of the two values of `decay`. -/
theorem angleZ_closed {Q₁ Q₂ : ℝ} (h₁ : 0 < Q₁) (h₂ : 0 < Q₂) :
    angleZ Q₁ Q₂ 1 = decay Q₁ * decay Q₂ := by
  rw [angleZ, root_closed h₁, root_closed h₂]
  field_simp
  norm_num

/-- The angle term is symmetric in the two lengths. -/
theorem angle_swap (Q₁ Q₂ t : ℝ) : angleTerm Q₁ Q₂ t 1 = angleTerm Q₂ Q₁ t 1 := by
  have h : angleZ Q₁ Q₂ 1 = angleZ Q₂ Q₁ 1 := by
    rw [angleZ, angleZ]
    ring
  rw [angleTerm, angleTerm, h, mul_comm Q₁ Q₂]

/-- The cosine between two of the momenta is minus the cosine of the angle of the triangle. -/
theorem outerCos_sideLen (x : ℝ) {r w : ℝ} (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1) (i : Fin 3) :
    outerCos (sideLen x r w (i + 1)) (sideLen x r w (i + 2)) (sideLen x r w i) =
      -shapeCos r w i := by
  have hM := Real.exp_pos x
  have h0 := hr.1
  have h2 : 0 < 1 + r * w := by nlinarith [mul_pos hr.1 hw.1]
  have hl : ∀ i, 0 < ratioLen r w i := by
    intro i
    fin_cases i
    exacts [h0, one_pos, h2]
  have := hl (i + 1)
  have := hl (i + 2)
  simp only [outerCos, shapeCos, sideLen]
  field_simp
  ring

/-- Twice the area is the product of two sides and the sine of the angle between them. -/
theorem sides_mul_sin (x : ℝ) {r w : ℝ} (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1) (i : Fin 3) :
    sideLen x r w (i + 1) * sideLen x r w (i + 2) * √(1 - shapeCos r w i ^ 2) =
      doubleArea x r w := by
  have hM := Real.exp_pos x
  have h0 := hr.1
  have h2 : 0 < 1 + r * w := by nlinarith [mul_pos hr.1 hw.1]
  have hl : ∀ i, 0 < ratioLen r w i := by
    intro i
    fin_cases i
    exacts [h0, one_pos, h2]
  have hj := hl (i + 1)
  have hk := hl (i + 2)
  have hP : 0 < sideLen x r w (i + 1) * sideLen x r w (i + 2) :=
    mul_pos (mul_pos hM hj) (mul_pos hM hk)
  have hc : 0 ≤ Real.exp x ^ 2 * r / 2 := by positivity
  have e : (sideLen x r w (i + 1) * sideLen x r w (i + 2)) ^ 2 * (1 - shapeCos r w i ^ 2) =
      (Real.exp x ^ 2 * r / 2) ^ 2 * areaFactor r w := by
    simp only [shapeCos, sideLen]
    field_simp
    fin_cases i <;> simp [ratioLen, areaFactor] <;> ring
  calc _ = √((sideLen x r w (i + 1) * sideLen x r w (i + 2)) ^ 2 * (1 - shapeCos r w i ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP.le]
    _ = doubleArea x r w := by
        rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc, doubleArea]
        ring

/-- **The angle term of the two photons other than `i` in closed form.** -/
theorem angle_closed {x r w : ℝ} (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1) (i : Fin 3) :
    angleTerm (sideLen x r w (i + 1)) (sideLen x r w (i + 2))
      (outerCos (sideLen x r w (i + 1)) (sideLen x r w (i + 2)) (sideLen x r w i)) 1 =
        angleClosed x r w i := by
  have h2 : 0 < 1 + r * w := by nlinarith [mul_pos hr.1 hw.1]
  have hs : ∀ i, 0 < sideLen x r w i := by
    intro i
    refine mul_pos (Real.exp_pos x) ?_
    fin_cases i
    exacts [hr.1, one_pos, h2]
  rw [outerCos_sideLen x hr hw, angleTerm, angleZ_closed (hs _) (hs _), neg_sq,
    sides_mul_sin x hr hw, mul_neg, sub_neg_eq_add, angleClosed]

end QED.FourLoop.SetFourA.Num

end

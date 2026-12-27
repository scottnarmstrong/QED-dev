/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The closed form with bounded factors

In `closed` the factors grow or vanish with powers of the scale. Here the powers are collected:
`closed_eq` writes it with factors `electronPart` and `loopPart` which stay bounded for all scales,
coefficients which depend on the shape only (`shapeFactor`, `rowFactor`, `columnFactor` and the
polynomials of the table), and the powers `t ^ e`, `0 ≤ e ≤ 4`, of `t = exp (-2 x)`.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeForm
open Real

noncomputable section

/-- The part of the electron line: `2 Q decay Q` for the three photons, and the three angles. -/
def electronPart (x r w : ℝ) : Fin 6 → ℝ :=
  let Q := sideLen x r w
  let angle (i : Fin 3) := exp x ^ 2 * (2 * (ratioLen r w (i + 1) * ratioLen r w (i + 2)) ^ 2 /
    (r * √(areaFactor r w))) * arctan (decay (Q (i + 1)) * decay (Q (i + 2)) *
      √(1 - shapeCos r w i ^ 2) / (1 + decay (Q (i + 1)) * decay (Q (i + 2)) * shapeCos r w i))
  ![2 * Q 0 * decay (Q 0), 2 * Q 1 * decay (Q 1), 2 * Q 2 * decay (Q 2), angle 0, angle 1, angle 2]

/-- The sum of the dilogarithms, twice the area times the scalar triangle. -/
def dilogPart (x r w : ℝ) : ℝ := ∑ i, (dilogAngle 1 (2 * shapeAngle r w i) -
  dilogAngle (decay (sideLen x r w i) ^ 2) (2 * shapeAngle r w i))

/-- The part of the loop: the dilogarithms, the three logarithms, and one. -/
def loopPart (x r w : ℝ) : Fin 5 → ℝ :=
  let L (i : Fin 3) := -4 * log (decay (sideLen x r w i)) * sideLen x r w i /
    √(sideLen x r w i ^ 2 + 4)
  ![dilogPart x r w, L 0, L 1, L 2, 1]

/-- The factor of the rows of the table. -/
def rowFactor (r w : ℝ) : Fin 6 → ℝ :=
  ![1 / ratioLen r w 0 ^ 2, 1 / ratioLen r w 1 ^ 2, 1 / ratioLen r w 2 ^ 2,
    1 / (ratioLen r w 1 * ratioLen r w 2) ^ 2, 1 / (ratioLen r w 2 * ratioLen r w 0) ^ 2,
    1 / (ratioLen r w 0 * ratioLen r w 1) ^ 2]

/-- The factor of the columns of the table. -/
def columnFactor (r w : ℝ) : Fin 5 → ℝ :=
  ![2 / (r * √(areaFactor r w)), 1 / ratioLen r w 0 ^ 4, 1 / ratioLen r w 1 ^ 4,
    1 / ratioLen r w 2 ^ 4, 1 / (r * (1 + r * w)) ^ 2]

/-- The common factor of a shape. -/
def shapeFactor (r w : ℝ) : ℝ :=
  1 / (48 * π * r * (1 + r * w) * areaFactor r w * √(areaFactor r w))

/-- The largest power of `t` which belongs to an entry of the table. -/
def topPower (i : Fin 6) (j : Fin 5) : ℕ :=
  if (j : ℕ) < 4 then (if (i : ℕ) < 3 then 3 else 4) else 2

/-- The value of an entry with the powers of `t` in decreasing order, from `t ^ n` on. -/
def evalTop (r h t : ℝ) : ℕ → List Terms → ℝ
  | _, [] => 0
  | n, c :: p => evalTerms c r h * t ^ n + evalTop r h t (n - 1) p

theorem evalEntry_eq {r h s t : ℝ} (hst : s * t = 1) : ∀ (p : List Terms) (n : ℕ),
    p.length ≤ n + 1 → evalEntry p r h s = s ^ n * evalTop r h t n p
  | [], n, _ => by simp [evalEntry, evalTop]
  | c :: p, 0, hn => by
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hn)
    subst hp
    simp [evalEntry, evalTop]
  | c :: p, n + 1, hn => by
    have ih := evalEntry_eq (r := r) (h := h) hst p n (by simpa using hn)
    have e : evalEntry (c :: p) r h s = evalTerms c r h + s * evalEntry p r h s := rfl
    have e' : evalTop r h t (n + 1) (c :: p) = evalTerms c r h * t ^ (n + 1) + evalTop r h t n p :=
      rfl
    have hp : s ^ (n + 1) * t ^ (n + 1) = 1 := by rw [← mul_pow, hst, one_pow]
    rw [e, e', ih]
    linear_combination (-evalTerms c r h) * hp

theorem table_length : ∀ i j, (table i j).length ≤ topPower i j + 1 := by decide +kernel

theorem areaFactor_pos {r w : ℝ} (hr : r ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1) :
    0 < areaFactor r w := by
  obtain ⟨h₁, h₂⟩ := hr
  obtain ⟨h₃, h₄⟩ := hw
  have h₅ : 0 < r * w := mul_pos h₁ h₃
  exact mul_pos (by nlinarith) (by nlinarith)

variable {x r w : ℝ}

theorem electronClosed_eq (hr : r ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1) (i : Fin 6) :
    electronClosed x r w i = electronPart x r w i * rowFactor r w i *
      exp (-2 * x) ^ (if (i : ℕ) < 3 then 1 else 2) := by
  have hg : 0 < √(areaFactor r w) := sqrt_pos.mpr (areaFactor_pos hr hw)
  have hr₀ := hr.1
  have hc : 0 < 1 + r * w := by have := mul_pos hr.1 hw.1; linarith
  have hx := exp_pos x
  have ht : exp (-2 * x) = 1 / exp x ^ 2 := by
    rw [← exp_nat_mul, one_div, ← exp_neg]; congr 1; push_cast; ring
  rw [ht]
  fin_cases i
  · simp [electronClosed, electronPart, rowFactor, sideLen, ratioLen]; field_simp
  · simp [electronClosed, electronPart, rowFactor, sideLen, ratioLen]; field_simp
  · simp [electronClosed, electronPart, rowFactor, sideLen, ratioLen]; field_simp
  · simp only [electronClosed, electronPart, rowFactor, angleClosed, doubleArea]
    generalize arctan _ = a
    simp [ratioLen]; field_simp
  · simp only [electronClosed, electronPart, rowFactor, angleClosed, doubleArea]
    generalize arctan _ = a
    simp [ratioLen]; field_simp
  · simp only [electronClosed, electronPart, rowFactor, angleClosed, doubleArea]
    generalize arctan _ = a
    simp [ratioLen]; field_simp

theorem loopClosed_eq (hr : r ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1) (i : Fin 6) (j : Fin 5) :
    loopClosed x r w i j = loopPart x r w j * columnFactor r w j *
      if (j : ℕ) < 4 then exp (-2 * x) else if (i : ℕ) < 3 then 1 else exp x ^ 2 := by
  have hg : 0 < √(areaFactor r w) := sqrt_pos.mpr (areaFactor_pos hr hw)
  have hr₀ := hr.1
  have hc : 0 < 1 + r * w := by have := mul_pos hr.1 hw.1; linarith
  have hx := exp_pos x
  have ht : exp (-2 * x) = 1 / exp x ^ 2 := by
    rw [← exp_nat_mul, one_div, ← exp_neg]; congr 1; push_cast; ring
  have hs (Q : ℝ) : 0 < √(Q ^ 2 + 4) := sqrt_pos.mpr (by positivity)
  rw [ht]
  fin_cases j
  · have e : triangleClosed x r w = dilogPart x r w / doubleArea x r w := rfl
    simp only [loopClosed, loopPart, columnFactor, e, doubleArea]
    generalize dilogPart x r w = G
    simp; field_simp
  · have := hs (sideLen x r w 0)
    simp only [loopClosed, loopPart, columnFactor, bubble]
    generalize log _ = l
    generalize √(sideLen x r w 0 ^ 2 + 4) = q at *
    simp [sideLen, ratioLen]; field_simp
  · have := hs (sideLen x r w 1)
    simp only [loopClosed, loopPart, columnFactor, bubble]
    generalize log _ = l
    generalize √(sideLen x r w 1 ^ 2 + 4) = q at *
    simp [sideLen, ratioLen]; field_simp
  · have := hs (sideLen x r w 2)
    simp only [loopClosed, loopPart, columnFactor, bubble]
    generalize log _ = l
    generalize √(sideLen x r w 2 ^ 2 + 4) = q at *
    simp [sideLen, ratioLen]; field_simp
  · simp only [loopClosed, loopPart, columnFactor]
    split_ifs <;> simp_all [div_eq_inv_mul]

/-- **The closed form with bounded factors.** -/
theorem closed_eq (hr : r ∈ Set.Ioo 0 1) (hw : w ∈ Set.Ioo 0 1) :
    closed x r w = (∑ i, photonClosed (sideLen x r w i)) * shapeFactor r w /
      (exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2) ^ 2 *
        ∑ i, ∑ j, electronPart x r w i * loopPart x r w j *
          (rowFactor r w i * columnFactor r w j *
            evalTop r (w * (2 + r * w)) (exp (-2 * x)) (topPower i j) (table i j)) := by
  have hd := areaFactor_pos hr hw
  have hg : 0 < √(areaFactor r w) := sqrt_pos.mpr hd
  have hr₀ := hr.1
  have hc : 0 < 1 + r * w := by have := mul_pos hr.1 hw.1; linarith
  have hs : 0 < exp x ^ 2 := by positivity
  have ht₀ : 0 < exp (-2 * x) := exp_pos _
  have hst : exp x ^ 2 * exp (-2 * x) = 1 := by
    rw [← exp_nat_mul, ← exp_add, exp_eq_one_iff]; push_cast; ring
  have hf : tableFactor x r w = exp (-2 * x) * (shapeFactor r w /
      (exp (-2 * x) * areaFactor r w + (1 + r * w) ^ 2) ^ 2) := by
    rw [tableFactor, shapeFactor, mul_pow]
    generalize exp x ^ 2 = s at *
    generalize exp (-2 * x) = t at *
    have e : areaFactor r w + s * (1 + r * w) ^ 2 =
        s * (t * areaFactor r w + (1 + r * w) ^ 2) := by linear_combination (-areaFactor r w) * hst
    have hp := pi_pos
    have h₀ : 0 < t * areaFactor r w + (1 + r * w) ^ 2 := by positivity
    rw [e]
    generalize t * areaFactor r w + (1 + r * w) ^ 2 = D at *
    have ht : t = 1 / s := by field_simp; linarith
    rw [ht]
    field_simp
  rw [closed, tableSum, hf]
  have key (i : Fin 6) (j : Fin 5) : exp (-2 * x) * (electronClosed x r w i *
      evalEntry (table i j) r (w * (2 + r * w)) (exp x ^ 2) * loopClosed x r w i j) =
        electronPart x r w i * loopPart x r w j * (rowFactor r w i * columnFactor r w j *
          evalTop r (w * (2 + r * w)) (exp (-2 * x)) (topPower i j) (table i j)) := by
    rw [electronClosed_eq hr hw, loopClosed_eq hr hw, evalEntry_eq hst _ _ (table_length i j)]
    generalize evalTop r (w * (2 + r * w)) (exp (-2 * x)) (topPower i j) (table i j) = V
    generalize exp x ^ 2 = s at *
    generalize exp (-2 * x) = t at *
    have h₂ : s ^ 2 * t ^ 2 = 1 := by rw [← mul_pow, hst, one_pow]
    have h₃ : s ^ 3 * t ^ 3 = 1 := by rw [← mul_pow, hst, one_pow]
    have h₄ : s ^ 4 * t ^ 4 = 1 := by rw [← mul_pow, hst, one_pow]
    rw [topPower]
    split_ifs
    · linear_combination (electronPart x r w i * loopPart x r w j * rowFactor r w i *
        columnFactor r w j * V) * h₃
    · linear_combination (electronPart x r w i * loopPart x r w j * rowFactor r w i *
        columnFactor r w j * V) * h₂
    · linear_combination (electronPart x r w i * loopPart x r w j * rowFactor r w i *
        columnFactor r w j * V) * h₄
    · linear_combination (electronPart x r w i * loopPart x r w j * rowFactor r w i *
        columnFactor r w j * V) * h₃
  have total : exp (-2 * x) * ∑ i, ∑ j, electronClosed x r w i *
      evalEntry (table i j) r (w * (2 + r * w)) (exp x ^ 2) * loopClosed x r w i j =
        ∑ i, ∑ j, electronPart x r w i * loopPart x r w j * (rowFactor r w i * columnFactor r w j *
          evalTop r (w * (2 + r * w)) (exp (-2 * x)) (topPower i j) (table i j)) := by
    simp only [Finset.mul_sum, key]
  rw [← total]
  ring

end
end QED.FourLoop.SetFourA.Num.NodeForm
end

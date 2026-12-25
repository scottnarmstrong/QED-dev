/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemFour
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The root and the angle term of the light-by-light kernels at small electron mass

With `A = shrink Q₁ m = 2 / (1 + root Q₁ m)` and `B = shrink Q₂ m`, both in `(0, 1)`:

* `root Q m = 1 + 2 m² A / Q²` and `m² A² = Q² (1 - A)`;
* `angleZ = m² A B / (Q₁ Q₂) ∈ (0, 1)`;
* `Q₁ Q₂ angleTerm = z + t z² + z³ ω / (A B)` with `|ω| ≤ 1`, where `ω = angleRem Q₁ Q₂ t m`.
-/

@[expose] public section

open Set

namespace QED.TotalProof.Lbl

/-- The factor `A = 2 / (1 + √(1 + 4 m²/Q²))`, which tends to `1` as `m → 0`. -/
noncomputable def shrink (Q m : ℝ) : ℝ := 2 / (1 + root Q m)

theorem one_lt_root {Q m : ℝ} (hQ : 0 < Q) (hm : 0 < m) : 1 < root Q m := by
  have : (0 : ℝ) < 4 * m ^ 2 / Q ^ 2 := by positivity
  rw [root, Real.lt_sqrt (by norm_num)]
  linarith

theorem shrink_pos (Q m : ℝ) : 0 < shrink Q m := by
  have : 0 ≤ root Q m := Real.sqrt_nonneg _
  unfold shrink
  positivity

theorem shrink_lt_one {Q m : ℝ} (hQ : 0 < Q) (hm : 0 < m) : shrink Q m < 1 := by
  have := one_lt_root hQ hm
  rw [shrink, div_lt_one (by linarith)]
  linarith

/-- The algebraic equation of `shrink`. -/
theorem sq_mul_shrink_sq {Q m : ℝ} (hQ : 0 < Q) :
    m ^ 2 * shrink Q m ^ 2 = Q ^ 2 * (1 - shrink Q m) := by
  have h0 : 0 ≤ root Q m := Real.sqrt_nonneg _
  have h1 : 1 + root Q m ≠ 0 := by positivity
  have h2 : root Q m ^ 2 * Q ^ 2 = Q ^ 2 + 4 * m ^ 2 := by
    rw [root_sq]
    field_simp
  unfold shrink
  field_simp
  linear_combination -h2

theorem root_eq_shrink {Q m : ℝ} (hQ : 0 < Q) :
    root Q m = 1 + 2 * m ^ 2 * shrink Q m / Q ^ 2 := by
  have h0 : 0 ≤ root Q m := Real.sqrt_nonneg _
  have h1 : 1 + root Q m ≠ 0 := by positivity
  have h2 : root Q m ^ 2 * Q ^ 2 = Q ^ 2 + 4 * m ^ 2 := by
    rw [root_sq]
    field_simp
  unfold shrink
  field_simp
  linear_combination h2

/-- The variable `1 - A` is at most `m² / (m² + Q²)`. -/
theorem one_sub_shrink_le {Q m : ℝ} (hQ : 0 < Q) (hm : 0 < m) :
    1 - shrink Q m ≤ m ^ 2 / (m ^ 2 + Q ^ 2) := by
  have h := sq_mul_shrink_sq (m := m) hQ
  have h0 := shrink_pos Q m
  have h1 := shrink_lt_one hQ hm
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_pos (sq_pos_of_pos hm) h0, sq_nonneg (1 - shrink Q m), sq_nonneg m]

theorem angleZ_eq {Q₁ Q₂ m : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (hm : 0 < m) :
    angleZ Q₁ Q₂ m = m ^ 2 * (shrink Q₁ m * shrink Q₂ m) / (Q₁ * Q₂) := by
  rw [angleZ, root_eq_shrink h1, root_eq_shrink h2]
  field_simp
  ring

theorem angleZ_pos {Q₁ Q₂ m : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (hm : 0 < m) :
    0 < angleZ Q₁ Q₂ m := by
  have := shrink_pos Q₁ m
  have := shrink_pos Q₂ m
  rw [angleZ_eq h1 h2 hm]
  positivity

theorem angleZ_sq {Q₁ Q₂ m : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (hm : 0 < m) :
    angleZ Q₁ Q₂ m ^ 2 = (1 - shrink Q₁ m) * (1 - shrink Q₂ m) := by
  have e1 := sq_mul_shrink_sq (m := m) h1
  have e2 := sq_mul_shrink_sq (m := m) h2
  rw [angleZ_eq h1 h2 hm, div_pow, div_eq_iff (by positivity)]
  linear_combination m ^ 2 * shrink Q₂ m ^ 2 * e1 + Q₁ ^ 2 * (1 - shrink Q₁ m) * e2

/-- `z ≤ 1 - (A + B)/2`. -/
theorem angleZ_le {Q₁ Q₂ m : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (hm : 0 < m) :
    angleZ Q₁ Q₂ m ≤ 1 - (shrink Q₁ m + shrink Q₂ m) / 2 := by
  have hz := angleZ_sq h1 h2 hm
  have a1 := shrink_lt_one h1 hm
  have b1 := shrink_lt_one h2 hm
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  rw [hz]
  nlinarith [sq_nonneg (shrink Q₁ m - shrink Q₂ m)]

theorem angleZ_lt_one {Q₁ Q₂ m : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (hm : 0 < m) :
    angleZ Q₁ Q₂ m < 1 := by
  have := angleZ_le h1 h2 hm
  have := shrink_pos Q₁ m
  have := shrink_pos Q₂ m
  linarith

/-! ### The arctangent -/

theorem hasDerivAt_angle {t z : ℝ} (ht : t ^ 2 < 1) (hz0 : 0 ≤ z) (hz : z < 1) :
    HasDerivAt (fun z => Real.arctan (z * √(1 - t ^ 2) / (1 - z * t)) / √(1 - t ^ 2))
      (1 / (1 - 2 * z * t + z ^ 2)) z := by
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have ht1 : t < 1 := (abs_lt_of_sq_lt_sq' (by simpa using ht) zero_le_one).2
  have hd : 0 < 1 - z * t := by nlinarith
  have hD : 0 < 1 - 2 * z * t + z ^ 2 := by nlinarith [sq_nonneg (z * t), sq_nonneg z]
  have hu : HasDerivAt (fun z => z * √(1 - t ^ 2) / (1 - z * t))
      (√(1 - t ^ 2) / (1 - z * t) ^ 2) z := by
    have h1 : HasDerivAt (fun z : ℝ => z * √(1 - t ^ 2)) (1 * √(1 - t ^ 2)) z :=
      (hasDerivAt_id z).mul_const _
    have h2 : HasDerivAt (fun z : ℝ => 1 - z * t) (-(1 * t)) z :=
      ((hasDerivAt_id z).mul_const _).const_sub 1
    convert h1.div h2 hd.ne' using 1
    field_simp
    ring
  convert (hu.arctan).div_const √(1 - t ^ 2) using 1
  have : 1 + (z * √(1 - t ^ 2) / (1 - z * t)) ^ 2 =
      (1 - 2 * z * t + z ^ 2) / (1 - z * t) ^ 2 := by
    rw [div_pow, mul_pow, hs2]
    field_simp
    ring
  rw [this]
  field_simp

/-- The second-order remainder of the angle function. -/
theorem abs_angle_sub_le {t z : ℝ} (ht : t ^ 2 < 1) (hz0 : 0 ≤ z) (hz : z < 1) :
    |Real.arctan (z * √(1 - t ^ 2) / (1 - z * t)) / √(1 - t ^ 2) - z - t * z ^ 2| ≤
      z ^ 3 / (1 - z) := by
  have ht1 := abs_lt_of_sq_lt_sq' (a := t) (b := 1) (by simpa using ht) zero_le_one
  set F : ℝ → ℝ := fun z => Real.arctan (z * √(1 - t ^ 2) / (1 - z * t)) / √(1 - t ^ 2)
  have hF : ∀ x ∈ Icc 0 z, HasDerivAt (fun x => F x - x - t * x ^ 2)
      (1 / (1 - 2 * x * t + x ^ 2) - 1 - t * (2 * x)) x := by
    intro x hx
    have h1 := hasDerivAt_angle ht hx.1 (hx.2.trans_lt hz)
    have h2 : HasDerivAt (fun x : ℝ => t * x ^ 2) (t * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul t
    exact (h1.sub (hasDerivAt_id x)).sub h2
  have hG : ∀ x ∈ Icc 0 z, HasDerivAt (fun x : ℝ => x ^ 3 / (1 - x))
      ((3 * x ^ 2 - 2 * x ^ 3) / (1 - x) ^ 2) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by have := hx.2; intro h; linarith
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    convert h1.div h2 hx1 using 1
    ring
  have key : ∀ x ∈ Icc 0 z, |1 / (1 - 2 * x * t + x ^ 2) - 1 - t * (2 * x)| ≤
      (3 * x ^ 2 - 2 * x ^ 3) / (1 - x) ^ 2 := by
    intro x hx
    have hx1 : 0 < 1 - x := by have := hx.2; linarith
    have hx0 := hx.1
    have hD : (1 - x) ^ 2 ≤ 1 - 2 * x * t + x ^ 2 := by nlinarith
    have hD0 : 0 < 1 - 2 * x * t + x ^ 2 := lt_of_lt_of_le (by positivity) hD
    have e : 1 / (1 - 2 * x * t + x ^ 2) - 1 - t * (2 * x) =
        x ^ 2 * (4 * t ^ 2 - 1 - 2 * t * x) / (1 - 2 * x * t + x ^ 2) := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hD0, abs_mul, abs_of_nonneg (sq_nonneg x)]
    rcases abs_cases (4 * t ^ 2 - 1 - 2 * t * x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · -- the extremal value is at `t = -1`
      rw [div_le_div_iff₀ hD0 (by positivity)]
      have h3 : 0 ≤ x ^ 2 := sq_nonneg x
      have : (4 * t ^ 2 - 1 - 2 * t * x) * (1 - x) ^ 2 ≤
          (3 - 2 * x) * (1 - 2 * x * t + x ^ 2) := by
        nlinarith [mul_nonneg hx0 (sub_nonneg.2 ht1.2.le), mul_nonneg hx0 (sub_nonneg.2 ht1.1.le),
          mul_pos hx1 hx1, mul_nonneg (sub_nonneg.2 ht1.2.le) (sq_nonneg (1 - x)),
          mul_nonneg (mul_nonneg (sub_nonneg.2 ht1.2.le) (neg_le_iff_add_nonneg'.1 ht1.1.le))
            (sq_nonneg (1 - x)), mul_nonneg hx0 hx1.le]
      nlinarith
    · rw [div_le_div_iff₀ hD0 (by positivity)]
      have h3 : 0 ≤ x ^ 2 := sq_nonneg x
      have : -(4 * t ^ 2 - 1 - 2 * t * x) * (1 - x) ^ 2 ≤
          (3 - 2 * x) * (1 - 2 * x * t + x ^ 2) := by
        rcases le_total t (1 / 2) with h4 | h4
        · nlinarith [sq_nonneg (2 * t - x / 2), mul_nonneg hx0 (sub_nonneg.2 h4),
            mul_nonneg hx0 hx1.le, mul_nonneg (mul_nonneg hx0 hx1.le) (sub_nonneg.2 h4),
            mul_nonneg (sq_nonneg (1 - x)) (sq_nonneg (2 * t - x / 2)), pow_pos hx1 3,
            mul_nonneg hx0 (sq_nonneg (1 - x)), mul_nonneg (sq_nonneg x) (sq_nonneg (1 - x)),
            mul_nonneg (mul_nonneg hx0 hx0) hx1.le]
        · nlinarith [mul_nonneg (sq_nonneg (1 - x)) (mul_nonneg (by linarith : 0 ≤ 2 * t)
            (by linarith : 0 ≤ 2 * t - x)), pow_pos hx1 3, mul_nonneg hx0 (sub_nonneg.2 ht1.2.le),
            mul_nonneg (mul_nonneg hx0 (sub_nonneg.2 ht1.2.le)) hx1.le]
      nlinarith
  have h00 : F 0 - 0 - t * 0 ^ 2 = 0 := by simp [F]
  have m1 : MonotoneOn (fun x => x ^ 3 / (1 - x) - (F x - x - t * x ^ 2)) (Icc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      (fun x hx => ((hG x hx).sub (hF x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((hG x (interior_subset hx)).sub (hF x (interior_subset hx)))
        |>.differentiableAt.differentiableWithinAt) fun x hx => ?_
    refine le_of_le_of_eq ?_
      ((hG x (interior_subset hx)).sub (hF x (interior_subset hx))).deriv.symm
    linarith [(abs_le.1 (key x (interior_subset hx))).2]
  have m2 : MonotoneOn (fun x => x ^ 3 / (1 - x) + (F x - x - t * x ^ 2)) (Icc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      (fun x hx => ((hG x hx).add (hF x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((hG x (interior_subset hx)).add (hF x (interior_subset hx)))
        |>.differentiableAt.differentiableWithinAt) fun x hx => ?_
    refine le_of_le_of_eq ?_
      ((hG x (interior_subset hx)).add (hF x (interior_subset hx))).deriv.symm
    linarith [(abs_le.1 (key x (interior_subset hx))).1]
  have r1 := m1 (left_mem_Icc.2 hz0) (right_mem_Icc.2 hz0) hz0
  have r2 := m2 (left_mem_Icc.2 hz0) (right_mem_Icc.2 hz0) hz0
  simp only [h00] at r1 r2
  norm_num at r1 r2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The normalized remainder `ω` of the angle term. -/
noncomputable def angleRem (Q₁ Q₂ t m : ℝ) : ℝ :=
  (Q₁ * Q₂ * angleTerm Q₁ Q₂ t m - angleZ Q₁ Q₂ m - t * angleZ Q₁ Q₂ m ^ 2) *
    (shrink Q₁ m * shrink Q₂ m) / angleZ Q₁ Q₂ m ^ 3

theorem angleTerm_eq {Q₁ Q₂ t m : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (hm : 0 < m) :
    angleTerm Q₁ Q₂ t m = m ^ 2 / (Q₁ * Q₂) ^ 2 * (shrink Q₁ m * shrink Q₂ m +
      m ^ 2 / (Q₁ * Q₂) * (shrink Q₁ m * shrink Q₂ m *
        (t * shrink Q₁ m * shrink Q₂ m + angleZ Q₁ Q₂ m * angleRem Q₁ Q₂ t m))) := by
  have hz := angleZ_pos h1 h2 hm
  have a0 := shrink_pos Q₁ m
  have b0 := shrink_pos Q₂ m
  have e := angleZ_eq h1 h2 hm
  have e' : angleZ Q₁ Q₂ m * (Q₁ * Q₂) = m ^ 2 * (shrink Q₁ m * shrink Q₂ m) := by
    rw [e]; field_simp
  have h : Q₁ * Q₂ * angleTerm Q₁ Q₂ t m = angleZ Q₁ Q₂ m + t * angleZ Q₁ Q₂ m ^ 2 +
      angleRem Q₁ Q₂ t m * angleZ Q₁ Q₂ m ^ 3 / (shrink Q₁ m * shrink Q₂ m) := by
    unfold angleRem
    field_simp
    ring
  have h' : angleTerm Q₁ Q₂ t m = (Q₁ * Q₂ * angleTerm Q₁ Q₂ t m) / (Q₁ * Q₂) := by field_simp
  rw [h', h]
  generalize angleRem Q₁ Q₂ t m = w
  rw [e]
  field_simp
  ring

theorem abs_angleRem_le {Q₁ Q₂ t m : ℝ} (h1 : 0 < Q₁) (h2 : 0 < Q₂) (hm : 0 < m)
    (ht : t ^ 2 < 1) : |angleRem Q₁ Q₂ t m| ≤ 1 := by
  have hz := angleZ_pos h1 h2 hm
  have hz1 := angleZ_lt_one h1 h2 hm
  have hz2 := angleZ_le h1 h2 hm
  have a0 := shrink_pos Q₁ m
  have b0 := shrink_pos Q₂ m
  have a1 := shrink_lt_one h1 hm
  have b1 := shrink_lt_one h2 hm
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h := abs_angle_sub_le ht hz.le hz1
  have e : Real.arctan (angleZ Q₁ Q₂ m * √(1 - t ^ 2) / (1 - angleZ Q₁ Q₂ m * t)) / √(1 - t ^ 2) =
      Q₁ * Q₂ * angleTerm Q₁ Q₂ t m := by
    unfold angleTerm
    field_simp
  rw [e] at h
  have hz3 : 0 < angleZ Q₁ Q₂ m ^ 3 := by positivity
  rw [angleRem, abs_div, abs_mul, abs_of_pos (mul_pos a0 b0), abs_of_pos hz3, div_le_one hz3]
  calc _ ≤ angleZ Q₁ Q₂ m ^ 3 / (1 - angleZ Q₁ Q₂ m) * (shrink Q₁ m * shrink Q₂ m) := by gcongr
    _ = angleZ Q₁ Q₂ m ^ 3 * ((shrink Q₁ m * shrink Q₂ m) / (1 - angleZ Q₁ Q₂ m)) := by ring
    _ ≤ angleZ Q₁ Q₂ m ^ 3 * 1 := by
        gcongr
        rw [div_le_one (by linarith)]
        nlinarith [mul_pos a0 (sub_pos.2 b1), mul_pos b0 (sub_pos.2 a1)]
    _ = _ := mul_one _

end QED.TotalProof.Lbl

end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendPole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inner integral along the full rectangle of complex rotations
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

def innerCost (U b ε : ℝ) := 2 * (8 + 6 * (1 + 8 * (b^2 + U + ε)) / ε)

theorem innerCost_pos {U b ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) : 0 < innerCost U b ε := by
  unfold innerCost
  positivity

theorem inverse_rule {R K : ℝ} {D : ℂ} (hr : 0 < R) (h : R^2 ≤ K * ‖D‖) :
    ‖D⁻¹‖ ≤ K * (R^2)⁻¹ := by
  rw [norm_inv]
  by_cases hd : D = 0
  · rw [hd,norm_zero,mul_zero] at h
    exact (not_lt_of_ge h (sq_pos_of_pos hr)).elim
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hd),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  exact h

theorem time_bound {z : ℂ} {U b ε : ℝ} (hz : z ∈ rotRect 1)
    (hε : 0 < ε) (hU : b^2 < U) (t : ℝ) :
    (1 + |t|)^2 ≤ innerCost U b ε * ‖pole U b ε z t‖ := by
  have h₁ := re_sq_sub_le_norm_den (z*t+b) (le_trans (sq_nonneg _) hU.le) hε.le
  rw [show -(z*t+b)^2 + U - ε * I = pole U b ε z t by unfold pole; ring] at h₁
  rw [show (z*t+b).re = z.re*t+b by simp] at h₁
  have h₂ : (1/4:ℝ) * t^2 ≤ (z.re*t)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hz.1]) (sq_nonneg _)
  have h₃ : t^2 ≤ 8*(‖pole U b ε z t‖+b^2+U+ε) := by
    nlinarith [sq_nonneg (z.re*t + 2*b)]
  have h₄ := inner_bound hz hε hU t
  let W := 1 + 8 * (b^2 + U + ε)
  have hw : 0 ≤ W := by
    have := (sq_nonneg b).trans hU.le
    unfold W
    positivity
  have h₅ : W ≤ 6 * W / ε * ‖pole U b ε z t‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hε]
    linarith only [mul_le_mul_of_nonneg_left h₄ hw]
  unfold innerCost
  rw [show 1 + 8 * (b ^ 2 + U + ε) = W from rfl,mul_assoc,add_mul]
  unfold W at *
  linarith only [one_add_abs_sq_le t,h₃,h₅]

theorem linear_inner {z : ℂ} (hz : z ∈ rotRect 1) (t b : ℝ) (y : Space) :
    1 + ‖mk (z*t+b) y‖ ≤ 1 + (3 * |t| + |b|) + ‖y‖ := by
  have h : ‖z*t+b‖ ≤ 3*|t|+|b| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (norm_le_three_of_mem_rotRect hz le_rfl) (abs_nonneg _)) _
  linarith [QED.ChainProof.SetALinkV.norm_mk_le (z*t+b) y]

end
end QED.PowerCounting
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.FoldIdentity
public import QED.DimReg.LPLiftAnalytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Resolvent bounds in a half-plane containing the deformed virtualities
-/

@[expose] public section
open Set MeasureTheory Filter Topology Complex QFT.Corner
namespace QFT.Fold.Extension
noncomputable section
variable {q : ℂ} {x A : ℝ} {f : ℝ → ℝ}

def height (q : ℂ) := q.re - 2*q.im
def region := {q : ℂ | -1 < height q}

theorem opened : IsOpen region := isOpen_lt continuous_const (by unfold height; fun_prop)
theorem convex : Convex ℝ region := by
  rintro z (hz : -1 < height z) w (hw : -1 < height w) a b ha hb hab
  change -1 < height _
  have he : height (a • z + b • w) = a * height z + b * height w := by
    simp only [height,add_re,add_im,smul_re,smul_im,smul_eq_mul]
    ring
  rw [he]
  exact convex_Ioi (-1:ℝ) hz hw ha hb hab

theorem real {t : ℝ} (ht : 0 ≤ t) : (t:ℂ) ∈ region := by
  change -1 < height _
  simpa [height] using neg_one_lt_zero.trans_le ht

theorem gap (hq : q ∈ region) (hx : x ∈ J) : 1 ≤ ‖q * (x:ℂ)^4 + 4‖ := by
  have hi : (-1:ℝ) ≤ height q * x^4 :=
    le_trans (by linarith only [pow_le_one₀ hx.1.le hx.2.le (n:=4)] : -1 ≤ -1 * x^4)
      (mul_le_mul_of_nonneg_right (le_of_lt hq) (pow_nonneg hx.1.le 4))
  have he : height (q * (x:ℂ)^4 + 4) = height q * x^4 + 4 := by
    simp [height,← ofReal_pow]
    ring
  let v := q * (x:ℂ)^4 + 4
  have hl : height v ≤ 3*‖v‖ := by
    unfold height
    linarith only [re_le_norm v,neg_le_abs (im v),abs_im_le_norm v]
  rw [show height v = _ from he] at hl
  change 1 ≤ ‖v‖
  linarith

def frac (q : ℂ) (x : ℝ) := q / (q * (x:ℂ)^4 + 4)

theorem frac_le (hq : q ∈ region) (hx : x ∈ J) : ‖frac q x‖ ≤ ‖q‖ := by
  rw [frac,norm_div]
  exact div_le_self (norm_nonneg _) (gap hq hx)

theorem safe (hq : q ∈ region) (hx : x ∈ J) : q * (x:ℂ)^4 + 4 ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (gap hq hx))

theorem frac_diff (hx : x ∈ J) : AnalyticOnNhd ℂ (fun q => frac q x) region :=
  fun _ hq => analyticAt_id.div ((analyticAt_id.mul analyticAt_const).add analyticAt_const) (safe hq hx)
end
end QFT.Fold.Extension
end

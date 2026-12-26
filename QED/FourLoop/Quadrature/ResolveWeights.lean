/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.ResolveAnalytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The original and the once-folded measures give analytic functions
-/

@[expose] public section
open Set MeasureTheory Filter Topology Complex QFT.Corner
namespace QFT.Fold.Extension
noncomputable section
variable {q : ℂ} {x A : ℝ} {f : ℝ → ℝ}

def simple (f : ℝ → ℝ) (x : ℝ) := 4*x^3*f x
def doubled (f : ℝ → ℝ) (u : ℝ × ℝ) := weight f u * u.1^2

def one (f : ℝ → ℝ) := sum μ (simple f) id
def two (f : ℝ → ℝ) := sum square (doubled f) Prod.fst

theorem simple_meas (h : Suitable f A) : Measurable (simple f) :=
  (measurable_const.mul (measurable_id.pow_const _)).mul h.measurable
theorem double_meas (h : Suitable f A) : Measurable (doubled f) :=
  (weight_meas h).mul (measurable_fst.pow_const _)

theorem simple_int (h : Suitable f A) : Integrable (simple f) μ := by
  refine (one_has.1.const_mul (4*A)).mono' (simple_meas h).aestronglyMeasurable ?_
  filter_upwards [inside] with x hx
  rw [simple,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (pow_pos hx.1 3),
    abs_of_pos (by norm_num : (0:ℝ) < 4),mul_one]
  exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hx.1.le hx.2.le))
    (h.bound _ hx.1) (abs_nonneg _) (by norm_num)

theorem double_int (h : Suitable f A) : Integrable (doubled f) square := by
  refine (total h).1.abs.mono' (double_meas h).aestronglyMeasurable ?_
  filter_upwards [both] with u hu
  rw [doubled,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg u.1)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu.1.1.le hu.1.2.le)

theorem analytic_one (h : Suitable f A) : AnalyticOnNhd ℂ (one f) region :=
  holomorphic (simple_meas h) measurable_id (simple_int h) inside

theorem analytic_two (h : Suitable f A) : AnalyticOnNhd ℂ (two f) region :=
  holomorphic (double_meas h) measurable_fst (double_int h) (both.mono fun _ k => k.1)

theorem one_real (f : ℝ → ℝ) (t : ℝ) : one f t = (transform f t:ℂ) := by
  rw [one,sum,transform,← integral_complex_ofReal]
  simp only [integrand,simple,frac,ofReal_mul,ofReal_div,ofReal_add,ofReal_pow,id_eq,
    ofReal_ofNat]

theorem two_real (f : ℝ → ℝ) (t : ℝ) : two f t = (fold f (resolvent t):ℂ) := by
  rw [two,sum,fold,← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [applyTo,resolvent,doubled,frac,ofReal_mul,ofReal_div,ofReal_add,ofReal_pow,
    ofReal_ofNat]
  ring
end
end QFT.Fold.Extension
end

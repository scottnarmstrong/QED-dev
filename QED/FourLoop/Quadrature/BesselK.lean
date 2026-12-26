/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.BesselI
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second modified Bessel function in logarithmic Schwinger coordinates -/

@[expose] public section
open MeasureTheory Real Set Filter Topology
namespace QFT.FiveMass

noncomputable def scale (u : ℝ) := 80 * exp (-u)
noncomputable def E (u : ℝ) := exp (-scale u)
noncomputable def line (r u : ℝ) := E u * exp (-(r/scale u))
noncomputable def K (r : ℝ) := ∫ u, line r u

theorem line_pos (r u : ℝ) : 0 < line r u := mul_pos (exp_pos _) (exp_pos _)
theorem K_nonneg (r : ℝ) : 0 ≤ K r := integral_nonneg fun _ => (line_pos _ _).le
theorem scale_pos (u : ℝ) : 0 < scale u := by unfold scale; positivity

theorem line_cont (r : ℝ) : Continuous (line r) := by
  have h := fun u => (scale_pos u).ne'
  unfold line E
  have h' : Continuous scale := by unfold scale; fun_prop
  fun_prop

theorem K_measurable : Measurable K := by
  exact (show Measurable (Function.uncurry line) by
    unfold Function.uncurry line E scale; fun_prop).stronglyMeasurable.integral_prod_right.measurable

theorem exp_pair (x : ℝ) : 2 + x^2/2 ≤ exp x + exp (-x) := by
  have h (t : ℝ) (ht : 0 ≤ t) : 2 + t^2/2 ≤ exp t + exp (-t) := by
    have hb := sum_le_exp_of_nonneg ht 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hb
    linarith [Real.add_one_le_exp (-t)]
  rcases le_total 0 x with hx|hx
  · exact h x hx
  · simpa [add_comm] using h (-x) (neg_nonneg.2 hx)

theorem shifted {r : ℝ} (hr : 0 < r) (u : ℝ) :
    line r (u + log (80/√r)) = exp (-(√r * (exp u + exp (-u)))) := by
  have hs := sqrt_pos.mpr hr
  have hsc : scale (u+log (80/√r)) = √r * exp (-u) := by
    rw [scale,neg_add,exp_add,exp_neg (log _),exp_log (by positivity)]
    field_simp
  have hq : r/scale (u+log (80/√r)) = √r * exp u := by
    rw [hsc,exp_neg]
    field_simp
    nlinarith [Real.sq_sqrt hr.le]
  rw [line,E,hq,hsc,←exp_add]
  ring_nf

theorem major {r : ℝ} (hr : 0 < r) (u : ℝ) :
    line r (u + log (80/√r)) ≤ exp (-(2*√r)) * exp (-(√r/2)*u^2) := by
  rw [shifted hr,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (exp_pair u) (sqrt_nonneg r)]

theorem K_finite {r : ℝ} (hr : 0 < r) : Integrable (line r) ∧
    K r ≤ exp (-(2*√r)) * √(π/(√r/2)) := by
  have hb := sqrt_pos.mpr hr
  have hg : 0 < ∫ u : ℝ, exp (-(√r/2)*u^2) := by rw [integral_gaussian]; positivity
  have hi := (Integrable.of_integral_ne_zero hg.ne').const_mul (exp (-(2*√r)))
  have h : Integrable (fun u : ℝ => line r (u + log (80/√r))) := by
    apply hi.mono' (by exact ((line_cont _).comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (line_pos _ _).le]; exact major hr u
  have hm := integral_mono h hi (fun u => major hr u)
  rw [integral_add_right_eq_self,integral_const_mul,integral_gaussian] at hm
  refine ⟨?_,hm⟩
  simpa using h.comp_add_right (-log (80/√r))

theorem K_tail {r : ℝ} (hr : 25 ≤ r) : K r ≤ 2*exp (-(2*√r)) := by
  have ht : 5 ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hp : 0 < √r/2 := by linarith
  have h : √(π/(√r/2)) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hp).mpr (by linarith [Real.pi_lt_four])⟩
  rw [mul_comm]
  exact (K_finite (r := r) (by linarith)).2.trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)

noncomputable def density (r : ℝ) := J r * (K r)^5
theorem density_measurable : Measurable density := J_measurable.mul (K_measurable.pow_const _)

theorem big {r : ℝ} (hr : 25 ≤ r) : density r ≤ 32 * exp (-(8 * √r)) := by
  calc
    density r ≤ exp (2*√r) * (2*exp (-(2*√r)))^5 :=
      mul_le_mul (J_le (by linarith)) (pow_le_pow_left₀ (K_nonneg _) (K_tail hr) _)
        (by have := K_nonneg r; positivity) (exp_pos _).le
    _ = 32 * exp (-(8*√r)) := by
      rw [mul_pow,← exp_nat_mul,←mul_assoc,mul_comm (exp _),mul_assoc,← exp_add]
      ring_nf

end QFT.FiveMass
end

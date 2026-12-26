/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite Lipschitz bound on the unit circle from Parseval
-/

@[expose] public section
open Polynomial Complex Set
namespace QFT.Slopes
noncomputable section

variable {p : ℂ[X]} {d : ℕ} {M : ℝ} {z w : ℂ}

theorem circle_coeff (hm : 0 ≤ M) (h : ∀ x : ℂ, ‖x‖ = 1 → ‖p.eval x‖ ≤ M) (i : ℕ) :
    ‖p.coeff i‖ ≤ M := by
  by_cases hi : i ∈ p.support
  · have hs := Finset.single_le_sum (s:=p.support)
      (f:=fun j => ‖p.coeff j‖^2) (fun _ _ => sq_nonneg _) hi
    rw [sum_sq_norm_coeff_eq_circleAverage] at hs
    have hc : Continuous (fun θ => ‖p.eval θ‖^2) := p.continuous.norm.pow 2
    have hp : ‖p.coeff i‖^2 ≤ M^2 := by
      refine hs.trans (Real.circleAverage_mono_on_of_le_circle hc.continuousOn.circleIntegrable' ?_)
      intro x hx
      rw [Metric.mem_sphere,dist_zero_right,abs_one] at hx
      exact pow_le_pow_left₀ (norm_nonneg _) (h _ hx) _
    nlinarith only [hp,hm]
  · simpa [notMem_support_iff.mp hi] using hm

theorem chord (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (i : ℕ) :
    ‖z^i-w^i‖ ≤ i * ‖z-w‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ,show z^i*z-w^i*w = (z^i-w^i)*z + w^i*(z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,hz,hw,one_pow,one_mul,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

theorem circle_variation (hd : p.natDegree ≤ d) (hm : 0 ≤ M)
    (h : ∀ x : ℂ, ‖x‖ = 1 → ‖p.eval x‖ ≤ M) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖p.eval z-p.eval w‖ ≤ (d+1:ℝ) * (M * (d * ‖z-w‖)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have ht : ∀ i ∈ Finset.range (d+1),
      ‖p.coeff i * z^i - p.coeff i * w^i‖ ≤ M * (d * ‖z-w‖) := by
    intro i hi
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (circle_coeff hm h i) ((chord hz hw i).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (norm_nonneg _))) (norm_nonneg _) hm
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
    (Finset.sum_le_sum ht)

end
end QFT.Slopes
end

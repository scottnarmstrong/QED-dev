/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeCircle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lift an interval polynomial to a polynomial on the unit circle
-/

@[expose] public section
open Polynomial Complex Set
namespace QFT.Slopes
noncomputable section

def twist : ℂ[X] := C (1/2:ℂ) * (X^2+1)

def lift (p : ℂ[X]) (d : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (d+1), C (p.coeff i) * X^(d-i) * twist^i

variable {p : ℂ[X]} {d : ℕ} {M t : ℝ} {z : ℂ}

theorem twist_degree : twist.natDegree ≤ 2 := by
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  refine (natDegree_add_le _ _).trans ?_
  simp

theorem lift_degree : (lift p d).natDegree ≤ 2*d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply natDegree_mul_le.trans
  refine (Nat.add_le_add natDegree_mul_le (natDegree_pow_le)).trans ?_
  rw [natDegree_C,natDegree_X_pow,zero_add]
  have ht := Nat.mul_le_mul_left i twist_degree
  omega

theorem twist_eq (hz : ‖z‖ = 1) : twist.eval z = z * (z.re:ℂ) := by
  have h : z * ((starRingEnd ℂ) z) = 1 := by
    rw [Complex.mul_conj,normSq_eq_norm_sq,hz]; simp
  have hv := Complex.add_conj z
  push_cast at hv
  simp only [twist,eval_mul,eval_add,eval_C,eval_pow,eval_X,eval_one]
  linear_combination (z/2)*hv - h/2

theorem lift_eq (hp : p.natDegree ≤ d) (hz : ‖z‖ = 1) :
    (lift p d).eval z = z^d * p.eval (z.re:ℂ) := by
  rw [lift,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [eval_mul,eval_C,eval_pow,eval_X,twist_eq hz,mul_pow]
  have h : z^(d-i) * z^i = z^d := by
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  linear_combination p.coeff i * (z.re:ℂ)^i * h

theorem lift_le (hp : p.natDegree ≤ d)
    (h : ∀ x : ℝ, |x| ≤ 1 → ‖p.eval (x:ℂ)‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖(lift p d).eval z‖ ≤ M := by
  rw [lift_eq hp hz,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact h _ ((abs_re_le_norm _).trans_eq hz)

def up (t : ℝ) := (t:ℂ) + ((√(1-t^2):ℝ):ℂ) * I

theorem up_unit (ht : |t| ≤ 1) : ‖up t‖ = 1 := by
  have h1 : 0 ≤ 1-t^2 := sub_nonneg.mpr (by
    simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2)
  have h : ‖up t‖^2 = 1 := by
    simp [Complex.sq_norm,Complex.normSq_apply,up,←sq,Real.sq_sqrt h1]
  nlinarith [norm_nonneg (up t)]

theorem up_re (t : ℝ) : (up t).re = t := by simp [up]

theorem up_dist (ht : |t| ≤ 1) : ‖up t-I‖ ≤ 2*|t| := by
  have hh := Real.sqrt_nonneg (1-t^2)
  have h1 := Real.sq_sqrt (show 0 ≤ 1-t^2 from sub_nonneg.mpr (by
    simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2))
  have h2 : √(1-t^2) ≤ 1 := by nlinarith
  have h3 : 1-|t| ≤ √(1-t^2) := by
    nlinarith [sq_abs t,abs_nonneg t,mul_nonneg (sub_nonneg.mpr ht) (abs_nonneg t)]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp [up,abs_of_nonpos (sub_nonpos.mpr h2)]
  linarith

end
end QFT.Slopes
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceRotations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The elementary averages

The averages of the reciprocals of one line are one-dimensional integrals. The average of the
reciprocal of `(k + l)²` is found by comparing its moments with those of one component of `k`; it
is the reciprocal of the larger square. A rotation of both momenta in their common plane, applied
to a logarithm, relates it to the averages of `A/C` and `B/C`.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace AverageMean
open RotMean

/-! ### One-dimensional integrals -/

/-- The integral of `sin² / (1 + q² + 2 q cos)` does not depend on `q` in the unit disc. -/
theorem disc_integral {q : ℂ} (hq : ‖q‖ < 1) (h₀ : q ≠ 0) :
    ∫ a in Icc (0 : ℝ) π, ((sin a : ℝ) : ℂ) ^ 2 * (1 + q ^ 2 + 2 * q * ((cos a : ℝ) : ℂ))⁻¹ =
      (π : ℂ) / 2 := by
  have hu (z : ℂ) (hz : ‖z‖ = 1) : 1 + q * z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rwa [norm_mul, hz, mul_one]
  have hn₁ (a : ℝ) : ‖Complex.exp (a * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I a
  have hn₂ (a : ℝ) : ‖Complex.exp (-(a * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _
  have hp (a : ℝ) : Complex.exp (a * Complex.I) * Complex.exp (-(a * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc (a : ℝ) : 2 * ((cos a : ℝ) : ℂ) =
      Complex.exp (a * Complex.I) + Complex.exp (-(a * Complex.I)) := by
    rw [Complex.ofReal_cos, Complex.two_cos, neg_mul]
  have hf (a : ℝ) : 1 + q ^ 2 + 2 * q * ((cos a : ℝ) : ℂ) =
      (1 + q * Complex.exp (a * Complex.I)) * (1 + q * Complex.exp (-(a * Complex.I))) := by
    linear_combination q * hc a - q ^ 2 * hp a
  have hz (a : ℝ) : 1 + q ^ 2 + 2 * q * ((cos a : ℝ) : ℂ) ≠ 0 := by
    rw [hf]
    exact mul_ne_zero (Complex.slitPlane_ne_zero (hu _ (hn₁ a)))
      (Complex.slitPlane_ne_zero (hu _ (hn₂ a)))
  let G : ℝ → ℂ := fun a => (4 * q ^ 2)⁻¹ * ((1 + q ^ 2) * (a : ℂ) - 2 * q * ((sin a : ℝ) : ℂ) -
    (1 - q ^ 2) * ((a : ℂ) + Complex.I * (Complex.log (1 + q * Complex.exp (a * Complex.I)) -
      Complex.log (1 + q * Complex.exp (-(a * Complex.I))))))
  have hd (a : ℝ) : HasDerivAt G
      (((sin a : ℝ) : ℂ) ^ 2 * (1 + q ^ 2 + 2 * q * ((cos a : ℝ) : ℂ))⁻¹) a := by
    have hi : HasDerivAt (fun a : ℝ => (a : ℂ)) 1 a := by
      simpa using (hasDerivAt_id a).ofReal_comp
    have he₁ := (((hi.mul_const Complex.I).cexp.const_mul q).const_add 1).clog_real
      (hu _ (hn₁ a))
    have he₂ := (((hi.mul_const Complex.I).fun_neg.cexp.const_mul q).const_add 1).clog_real
      (hu _ (hn₂ a))
    refine ((((hi.const_mul (1 + q ^ 2)).fun_sub
      ((hasDerivAt_sin a).ofReal_comp.const_mul (2 * q))).fun_sub
      ((hi.fun_add ((he₁.fun_sub he₂).const_mul Complex.I)).const_mul (1 - q ^ 2))).const_mul
        (4 * q ^ 2)⁻¹).congr_deriv ?_
    have hs : ((sin a : ℝ) : ℂ) ^ 2 = 1 - ((cos a : ℝ) : ℂ) ^ 2 := by
      linear_combination unit a
    have z₁ := Complex.slitPlane_ne_zero (hu _ (hn₁ a))
    have z₂ := Complex.slitPlane_ne_zero (hu _ (hn₂ a))
    have hI := Complex.I_sq
    have hp' := hp a
    have hk : 1 + Complex.I * (q * (Complex.exp (a * Complex.I) * (1 * Complex.I)) /
        (1 + q * Complex.exp (a * Complex.I)) - q * (Complex.exp (-(a * Complex.I)) *
          -(1 * Complex.I)) / (1 + q * Complex.exp (-(a * Complex.I)))) =
        (1 - q ^ 2) * (1 + q ^ 2 + 2 * q * ((cos a : ℝ) : ℂ))⁻¹ := by
      rw [hf]
      generalize Complex.exp (a * Complex.I) = E at *
      generalize Complex.exp (-(a * Complex.I)) = E' at *
      have hl : Complex.I * (q * (E * (1 * Complex.I)) / (1 + q * E) -
          q * (E' * -(1 * Complex.I)) / (1 + q * E')) =
            -(q * E / (1 + q * E) + q * E' / (1 + q * E')) := by
        linear_combination (q * E / (1 + q * E) + q * E' / (1 + q * E')) * hI
      rw [hl]
      field_simp
      linear_combination -q ^ 2 * hp'
    have h₁ := inv_mul_cancel₀ (hz a)
    have h₂ : (4 * q ^ 2)⁻¹ * (4 * q ^ 2) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 h₀))
    rw [hk, hs, eq_mul_inv_iff_mul_eq₀ (hz a)]
    linear_combination (-(4 * q ^ 2)⁻¹ * (1 - q ^ 2) ^ 2) * h₁ + (1 - ((cos a : ℝ) : ℂ) ^ 2) * h₂
  have hcont : Continuous fun a : ℝ =>
      ((sin a : ℝ) : ℂ) ^ 2 * (1 + q ^ 2 + 2 * q * ((cos a : ℝ) : ℂ))⁻¹ :=
    Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) hz)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a)
      (hcont.intervalIntegrable _ _)]
  have h₂ : Complex.exp (-((π : ℂ) * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  simp only [G, Complex.exp_pi_mul_I, h₂, sin_pi, sin_zero, Complex.ofReal_zero, zero_mul,
    neg_zero, sub_self, mul_zero, sub_zero, add_zero]
  field_simp
  ring

theorem square_integral : ∫ a in Icc (0 : ℝ) π, ((sin a : ℝ) : ℂ) ^ 2 = (π : ℂ) / 2 := by
  have h : ∫ a in Icc (0 : ℝ) π, sin a ^ 2 = π / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
      integral_sin_sq]
    simp
  have := congrArg (fun r : ℝ => (r : ℂ)) h
  simp only [← integral_complex_ofReal, Complex.ofReal_pow] at this
  rw [this]
  push_cast
  rfl

theorem sine_integral : ∫ a in Icc (0 : ℝ) π, ((sin a : ℝ) : ℂ) = 2 := by
  rw [integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le pi_pos.le, integral_sin]
  norm_num

/-- The average of a product of functions of the two components along the fixed direction. -/
theorem mean_pair (f g : ℂ → ℂ) (s t : ℝ) : mean (fun x => f (x 3) * g (x 4)) s t =
    ((4 / π ^ 2 : ℝ) : ℂ) *
      ((∫ a in Icc (0 : ℝ) π, ((sin a : ℝ) : ℂ) ^ 2 *
          f (2 * Complex.I * ((√s * cos a : ℝ) : ℂ))) *
        ∫ b in Icc (0 : ℝ) π, ((sin b : ℝ) : ℂ) ^ 2 *
          g (2 * Complex.I * ((√t * cos b : ℝ) : ℂ))) := by
  have h (w : ℝ × ℝ × ℝ) : (jacobian w : ℂ) * (f (point s t w 3) * g (point s t w 4)) =
      (((sin w.1 : ℝ) : ℂ) ^ 2 * f (2 * Complex.I * ((√s * cos w.1 : ℝ) : ℂ))) *
        ((fun v : ℝ × ℝ => (((sin v.1 : ℝ) : ℂ) ^ 2 *
          g (2 * Complex.I * ((√t * cos v.1 : ℝ) : ℂ))) * ((sin v.2 : ℝ) : ℂ)) w.2) := by
    simp only [jacobian, point, Fin.isValue, Matrix.cons_val, Complex.ofReal_mul,
      Complex.ofReal_pow]
    ring
  simp only [mean, h]
  have h₁ := setIntegral_prod_mul (μ := volume) (ν := volume) (fun a : ℝ =>
      ((sin a : ℝ) : ℂ) ^ 2 * f (2 * Complex.I * ((√s * cos a : ℝ) : ℂ)))
    (fun v : ℝ × ℝ => (((sin v.1 : ℝ) : ℂ) ^ 2 *
      g (2 * Complex.I * ((√t * cos v.1 : ℝ) : ℂ))) * ((sin v.2 : ℝ) : ℂ))
    (Icc 0 π) (Icc 0 π ×ˢ Icc 0 π)
  have h₂ := setIntegral_prod_mul (μ := volume) (ν := volume) (fun b : ℝ =>
      ((sin b : ℝ) : ℂ) ^ 2 * g (2 * Complex.I * ((√t * cos b : ℝ) : ℂ)))
    (fun c : ℝ => ((sin c : ℝ) : ℂ)) (Icc 0 π) (Icc 0 π)
  rw [← Measure.volume_eq_prod] at h₁ h₂
  rw [h₂, sine_integral] at h₁
  rw [angles, h₁]
  push_cast
  ring

/-! ### One electron line -/

theorem disc_pos {s : ℝ} (hs : 0 < s) : 0 < disc s := sqrt_pos.mpr (by positivity)

theorem phi_pos {s : ℝ} (hs : 0 < s) : 0 < phi s := by
  have := disc_pos hs
  unfold phi
  positivity

theorem phi_eq {s : ℝ} (hs : 0 < s) : s * phi s + s * phi s ^ 2 = 1 := by
  have h := disc_pos hs
  have h₂ : disc s ^ 2 = s ^ 2 + 4 * s := sq_sqrt (by positivity)
  have h₃ : s + disc s ≠ 0 := by positivity
  unfold phi
  field_simp
  linear_combination -h₂

theorem line_integral {s : ℝ} (hs : 0 < s) :
    ∫ a in Icc (0 : ℝ) π, ((sin a : ℝ) : ℂ) ^ 2 *
      ((s : ℂ) + 2 * Complex.I * ((√s * cos a : ℝ) : ℂ))⁻¹ = (π : ℂ) / 2 * (phi s : ℂ) := by
  have hp := phi_pos hs
  have he := phi_eq hs
  have hr := sqrt_pos.mpr hs
  have hq : ‖Complex.I * ((√s * phi s : ℝ) : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_of_nonneg (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [mul_pow, sq_sqrt hs.le]
    nlinarith [mul_pos hs hp]
  have h₀ : Complex.I * ((√s * phi s : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [← disc_integral hq h₀, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have hf : (phi s : ℂ) * ((s : ℂ) + 2 * Complex.I * ((√s * cos a : ℝ) : ℂ)) =
      1 + (Complex.I * ((√s * phi s : ℝ) : ℂ)) ^ 2 +
        2 * (Complex.I * ((√s * phi s : ℝ) : ℂ)) * ((cos a : ℝ) : ℂ) := by
    have h₁ : (s : ℂ) * phi s + s * (phi s : ℂ) ^ 2 = 1 := by exact_mod_cast he
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_pow, sq_sqrt hs.le]
    push_cast
    linear_combination h₁
  have hn : (phi s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  simp only
  rw [← hf, mul_inv]
  field_simp

theorem power_one (x : Letters) : power 0 0 0 x = 1 := by simp [power]

theorem mean_one (s t : ℝ) : mean (fun _ => 1) s t = 1 := by
  have h := mean_pair (fun _ => 1) (fun _ => 1) s t
  simp only [mul_one, square_integral] at h
  rw [h]
  have := Complex.ofReal_ne_zero.mpr pi_ne_zero
  push_cast
  field_simp
  norm_num

/-! ### Moments -/

variable {s t : ℝ}

/-- The multiple of `2 i k.n` with the same moments as `2 k.l`. -/
def side (t : ℝ) (x : Letters) : ℂ := -(Complex.I * (√t : ℂ)) * x 3

theorem inner_chain (s t : ℝ) (n : ℕ) :
    Chain s t (fun x => x 2 ^ n) (fun _ => 0) (fun x => n * x 2 ^ (n - 1)) := by
  have h := point_cont s t 2
  refine ⟨h.pow _, continuous_const, continuous_const.mul (h.pow _), fun a b c => ?_,
    fun a b c => (inner_last s t a b c).fun_pow n⟩
  exact ((inner_first s t a b c).fun_pow n).congr_deriv (by ring)

theorem side_chain (s t : ℝ) (n : ℕ) : Chain s t (fun x => side t x ^ n)
    (fun x => n * side t x ^ (n - 1) * -(Complex.I * (√t : ℂ))) (fun _ => 0) := by
  have h : Continuous fun w => side t (point s t w) := continuous_const.mul (point_cont s t 3)
  refine ⟨h.pow _, (continuous_const.mul (h.pow _)).mul continuous_const, continuous_const,
    fun a b c => ?_, fun a b c => ?_⟩
  · exact (((letter_first s t a b c).const_mul _).fun_pow n).congr_deriv (by simp only [side]; ring)
  · rw [zero_mul]
    exact hasDerivAt_const c (side t (point s t (a, b, 0)) ^ n)

theorem inner_step (hs : 0 < s) (ht : 0 < t) (n : ℕ) : ((n : ℂ) + 4) *
    mean (fun x => x 2 ^ (n + 2)) s t = (n + 1) * (4 * s * t) * mean (fun x => x 2 ^ n) s t := by
  have h := plane₂ hs ht (inner_chain s t (n + 1))
  have c (m : ℕ) := (point_cont s t 2).pow m
  have e : mean (fun x => (2 * x 0 * x 4 - x 3 * x 2) * 0 + (4 * x 0 * x 1 - x 2 ^ 2) *
      (((n + 1 : ℕ) : ℂ) * x 2 ^ (n + 1 - 1)) - 3 * x 2 * x 2 ^ (n + 1)) s t =
      mean (fun x => (n + 1) * (4 * s * t) * x 2 ^ n + -((n : ℂ) + 4) * x 2 ^ (n + 2)) s t := by
    refine mean_congr fun w => ?_
    simp only [point_zero, point_one, Nat.add_sub_cancel]
    push_cast
    ring
  rw [e, mean_add (continuous_const.mul (c n)) (continuous_const.mul (c (n + 2))), mean_mul,
    mean_mul] at h
  linear_combination -h

theorem inner_mean (hs : 0 < s) (ht : 0 < t) : mean (fun x => x 2 ^ 1) s t = 0 := by
  have h := plane₂ hs ht (inner_chain s t 0)
  have e : mean (fun x => (2 * x 0 * x 4 - x 3 * x 2) * 0 + (4 * x 0 * x 1 - x 2 ^ 2) *
      (((0 : ℕ) : ℂ) * x 2 ^ (0 - 1)) - 3 * x 2 * x 2 ^ 0) s t =
      mean (fun x => -3 * x 2 ^ 1) s t := mean_congr fun w => by
    push_cast
    ring
  rw [e, mean_mul] at h
  simpa using h

theorem side_step (hs : 0 < s) (ht : 0 < t) (n : ℕ) : ((n : ℂ) + 4) *
    mean (fun x => side t x ^ (n + 2)) s t =
      (n + 1) * (4 * s * t) * mean (fun x => side t x ^ n) s t := by
  have h := congrArg (fun z => -(Complex.I * (√t : ℂ)) * z) (plane₁ hs (side_chain s t (n + 1)))
  have c (m : ℕ) : Continuous fun w => side t (point s t w) ^ m :=
    (continuous_const.mul (point_cont s t 3)).pow m
  simp only [mul_zero] at h
  rw [← mean_mul] at h
  have e : mean (fun x => -(Complex.I * (√t : ℂ)) * ((4 * x 0 + x 3 ^ 2) *
      (((n + 1 : ℕ) : ℂ) * side t x ^ (n + 1 - 1) * -(Complex.I * (√t : ℂ))) -
        0 + 3 * x 3 * side t x ^ (n + 1))) s t =
      mean (fun x => -((n + 1) * (4 * s * t)) * side t x ^ n +
        ((n : ℂ) + 4) * side t x ^ (n + 2)) s t := by
    refine mean_congr fun w => ?_
    simp only [point_zero, Nat.add_sub_cancel, root ht, pow_succ (side t _)]
    simp only [side]
    generalize (-(Complex.I * (√t : ℂ)) * point s t w 3) ^ n = z
    push_cast
    linear_combination (((n : ℂ) + 1) * 4 * s * (√t : ℂ) ^ 2 * z) * Complex.I_sq
  rw [e, mean_add (continuous_const.mul (c n)) (continuous_const.mul (c (n + 2))), mean_mul,
    mean_mul] at h
  linear_combination h

theorem side_mean (hs : 0 < s) : mean (fun x => side t x ^ 1) s t = 0 := by
  have h := plane₁ hs (side_chain s t 0)
  have e : mean (fun x => side t x ^ 1) s t = mean (fun x => -(Complex.I * (√t : ℂ)) / 3 *
      ((4 * x 0 + x 3 ^ 2) * (((0 : ℕ) : ℂ) * side t x ^ (0 - 1) * -(Complex.I * (√t : ℂ))) -
        (2 * x 0 * x 4 - x 3 * x 2) * 0 + 3 * x 3 * side t x ^ 0)) s t := mean_congr fun w => by
    simp only [side]
    push_cast
    ring
  rw [e, mean_mul, h, mul_zero]

/-- The moments of `2 k.l` agree with those of one component. -/
theorem moments (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    mean (fun x => x 2 ^ n) s t = mean (fun x => side t x ^ n) s t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [pow_zero]
    | 1 => rw [inner_mean hs ht, side_mean hs]
    | n + 2 =>
      have hn : (n : ℂ) + 4 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 3))
      refine mul_left_cancel₀ hn ?_
      rw [inner_step hs ht, side_step hs ht, ih n (by omega)]

/-- The average of a reciprocal as a series of moments. -/
theorem reciprocal_series {F : Letters → ℂ} {r ρ : ℝ} (hc : Continuous fun w => F (point s t w))
    (h₀ : 0 ≤ ρ) (hr : ρ < r) (hb : ∀ w, ‖F (point s t w)‖ ≤ ρ) :
    HasSum (fun n : ℕ => (r : ℂ)⁻¹ * (-(r : ℂ)⁻¹) ^ n * mean (fun x => F x ^ n) s t)
      (mean (fun x => ((r : ℂ) + F x)⁻¹) s t) := by
  have hp : 0 < r := h₀.trans_lt hr
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hq : ρ / r < 1 := (div_lt_one hp).mpr hr
  have hq₀ : 0 ≤ ρ / r := by positivity
  have hx (w : ℝ × ℝ × ℝ) : ‖-(r : ℂ)⁻¹ * F (point s t w)‖ ≤ ρ / r := by
    rw [norm_mul, norm_neg, norm_inv, Complex.norm_real, norm_of_nonneg hp.le,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb w) (by positivity)
  have hj (w : ℝ × ℝ × ℝ) : ‖(jacobian w : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, jacobian, norm_mul, norm_mul, norm_pow, norm_pow]
    have h₁ := abs_sin_le_one w.1
    have h₂ := abs_sin_le_one w.2.1
    have h₃ := abs_sin_le_one w.2.2
    simp only [Real.norm_eq_abs]
    have h₄ := mul_le_mul (pow_le_one₀ (n := 2) (abs_nonneg _) h₁)
      (pow_le_one₀ (n := 2) (abs_nonneg _) h₂) (by positivity) zero_le_one
    have h₅ := mul_le_mul h₄ h₃ (abs_nonneg _) (by norm_num)
    linarith
  have hfin : volume angles ≠ ⊤ := angles_compact.measure_lt_top.ne
  have key : HasSum (fun n : ℕ => ∫ w in angles, (jacobian w : ℂ) *
      ((r : ℂ)⁻¹ * (-(r : ℂ)⁻¹ * F (point s t w)) ^ n))
      (∫ w in angles, (jacobian w : ℂ) * ((r : ℂ) + F (point s t w))⁻¹) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ => r⁻¹ * (ρ / r) ^ n)
      (fun n => ?_) (fun n => Eventually.of_forall fun w => ?_)
      (Eventually.of_forall fun _ => (summable_geometric_of_lt_one hq₀ hq).mul_left _)
      (integrableOn_const hfin) (Eventually.of_forall fun w => ?_)
    · exact ((Complex.continuous_ofReal.comp jacobian_cont).mul (continuous_const.mul
        ((continuous_const.mul hc).pow n))).aestronglyMeasurable
    · have hi : ‖(r : ℂ)⁻¹‖ = r⁻¹ := by
        rw [norm_inv, Complex.norm_real, norm_of_nonneg hp.le]
      rw [norm_mul, norm_mul, norm_pow, hi]
      refine (mul_le_of_le_one_left (by positivity) (hj w)).trans ?_
      gcongr
      exact hx w
    · have hg := hasSum_geometric_of_norm_lt_one ((hx w).trans_lt hq)
      have he : ((r : ℂ) + F (point s t w))⁻¹ =
          (r : ℂ)⁻¹ * (1 - -(r : ℂ)⁻¹ * F (point s t w))⁻¹ := by
        rw [← mul_inv]
        congr 1
        field_simp
        ring
      rw [he]
      exact (hg.mul_left _).mul_left _
  have h₂ := key.mul_left (((2 / π ^ 2 : ℝ) : ℂ))
  refine h₂.congr_fun ?_
  intro n
  rw [← mean_mul]
  simp only [mean]
  congr 2
  refine funext fun w => ?_
  rw [mul_pow, mul_assoc]

theorem square_real (s t : ℝ) (w : ℝ × ℝ × ℝ) :
    point s t w 0 + point s t w 1 + point s t w 2 = ((lineC (point s t w)).re : ℂ) := by
  rw [lineC_re]
  simp only [point, Fin.isValue, Matrix.cons_val]
  push_cast
  ring

theorem square_ne (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) (w : ℝ × ℝ × ℝ) :
    point s t w 0 + point s t w 1 + point s t w 2 ≠ 0 := by
  rw [square_real]
  exact Complex.ofReal_ne_zero.mpr (lineC_pos hs ht h w).ne'

theorem direction_abs (w : ℝ × ℝ × ℝ) :
    |cos w.1 * cos w.2.1 + sin w.1 * sin w.2.1 * cos w.2.2| ≤ 1 := by
  have h := direction_le (π - w.1, w.2.1, π - w.2.2)
  simp only [cos_pi_sub, sin_pi_sub] at h
  exact abs_le.mpr ⟨direction_le w, by linarith⟩

/-- The average of `1/(k + l)²` when `k` is longer. -/
theorem square_larger (ht : 0 < t) (h : t < s) :
    mean (fun x => (x 0 + x 1 + x 2)⁻¹) s t = ((1 / s : ℝ) : ℂ) := by
  have hs := ht.trans h
  have ps := sqrt_pos.mpr hs
  have pt := sqrt_pos.mpr ht
  have es := sq_sqrt hs.le
  have et := sq_sqrt ht.le
  have hl : √t < √s := sqrt_lt_sqrt ht.le h
  have hr : 2 * (√s * √t) < s + t := by nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hl)]
  have h₀ : 0 ≤ 2 * (√s * √t) := by positivity
  have b₁ (w : ℝ × ℝ × ℝ) : ‖point s t w 2‖ ≤ 2 * (√s * √t) := by
    simp only [point, Fin.isValue, Matrix.cons_val]
    rw [Complex.norm_real, norm_mul, norm_of_nonneg h₀]
    exact mul_le_of_le_one_right h₀ (direction_abs w)
  have e₂ (w : ℝ × ℝ × ℝ) : side t (point s t w) = ((2 * (√s * √t) * cos w.1 : ℝ) : ℂ) := by
    simp only [side, point, Fin.isValue, Matrix.cons_val]
    push_cast
    linear_combination (-2 * (√s : ℂ) * √t * Complex.cos w.1) * Complex.I_sq
  have b₂ (w : ℝ × ℝ × ℝ) : ‖side t (point s t w)‖ ≤ 2 * (√s * √t) := by
    rw [e₂, Complex.norm_real, norm_mul, norm_of_nonneg h₀]
    exact mul_le_of_le_one_right h₀ (abs_cos_le_one _)
  have s₁ := reciprocal_series (F := fun x => x 2) (point_cont s t 2) h₀ hr b₁
  have s₂ := reciprocal_series (F := side t) (s := s)
    (continuous_const.mul (point_cont s t 3)) h₀ hr b₂
  simp only [moments hs ht] at s₁
  have e₁ : mean (fun x => (x 0 + x 1 + x 2)⁻¹) s t =
      mean (fun x => (((s + t : ℝ) : ℂ) + x 2)⁻¹) s t := mean_congr fun w => by
    simp only [point_zero, point_one, Complex.ofReal_add]
  rw [e₁, s₁.unique s₂]
  have hq : ‖((√t / √s : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, norm_of_nonneg (by positivity)]
    exact (div_lt_one ps).mpr hl
  have hd := disc_integral hq (Complex.ofReal_ne_zero.mpr (by positivity))
  have hm := mean_pair (fun z => (((s + t : ℝ) : ℂ) + -(Complex.I * (√t : ℂ)) * z)⁻¹)
    (fun _ => 1) s t
  simp only [mul_one, square_integral] at hm
  have hi : ∫ a in Icc (0 : ℝ) π, ((sin a : ℝ) : ℂ) ^ 2 * (((s + t : ℝ) : ℂ) +
      -(Complex.I * (√t : ℂ)) * (2 * Complex.I * ((√s * cos a : ℝ) : ℂ)))⁻¹ =
      (π : ℂ) / 2 * (s : ℂ)⁻¹ := by
    rw [← hd, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only
    rw [mul_assoc (((sin a : ℝ) : ℂ) ^ 2), ← mul_inv]
    congr 2
    have hn : (√s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ps.ne'
    push_cast
    rw [root hs, root ht]
    field_simp
    linear_combination (-2 * (√s : ℂ) * √t * Complex.cos a) * Complex.I_sq
  rw [hi] at hm
  simp only [side]
  rw [hm]
  have := Complex.ofReal_ne_zero.mpr pi_ne_zero
  push_cast
  field_simp
  norm_num

/-- The average of `1/(k + l)²` is the reciprocal of the larger square. -/
theorem square_mean (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    mean (fun x => (x 0 + x 1 + x 2)⁻¹) s t = ((1 / max s t : ℝ) : ℂ) := by
  rcases h.lt_or_gt with h | h
  · rw [max_eq_right h.le, ← square_larger hs h, mean_flip]
    refine mean_congr fun w => ?_
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val]
    rw [add_comm (point t s w 1)]
  · rw [max_eq_left h.le, square_larger ht h]

/-! ### The rotation of both momenta in their common plane -/

/-- The logarithm of the common line over the square of the sum. -/
def bend (x : Letters) : ℂ := Complex.log (lineC x) * (x 0 + x 1 + x 2)⁻¹

theorem bend_chain (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) : Chain s t bend
    (fun x => (lineC x)⁻¹ * (x 0 + x 1 + x 2)⁻¹)
    (fun x => (lineC x)⁻¹ * (x 0 + x 1 + x 2)⁻¹ -
      Complex.log (lineC x) * ((x 0 + x 1 + x 2) ^ 2)⁻¹) := by
  have hC (w : ℝ × ℝ × ℝ) : lineC (point s t w) ∈ Complex.slitPlane := .inl (lineC_pos hs ht h w)
  have cC := lineC_cont s t
  have cl : Continuous fun w => Complex.log (lineC (point s t w)) := cC.clog hC
  have ci : Continuous fun w => (lineC (point s t w))⁻¹ := cC.inv₀ (lineC_ne hs ht h)
  have cr : Continuous fun w => point s t w 0 + point s t w 1 + point s t w 2 :=
    ((point_cont s t 0).add (point_cont s t 1)).add (point_cont s t 2)
  have cj := cr.inv₀ (square_ne hs ht h)
  have ck := (cr.pow 2).inv₀ fun w => pow_ne_zero 2 (square_ne hs ht h w)
  refine ⟨cl.mul cj, ci.mul cj, (ci.mul cj).sub (cl.mul ck), fun a b c => ?_, fun a b c => ?_⟩
  · have h₁ := (lineC_first s t a b c).clog_real (hC _)
    have h₂ := ((inner_first s t a b c).const_add ((s : ℂ) + t)).fun_inv (square_ne hs ht h _)
    refine (h₁.fun_mul h₂).congr_deriv ?_
    simp only [point_zero, point_one]
    ring
  · have h₁ := (lineC_last s t a b c).clog_real (hC _)
    have h₂ := ((inner_last s t a b c).const_add ((s : ℂ) + t)).fun_inv (square_ne hs ht h _)
    refine (h₁.fun_mul h₂).congr_deriv ?_
    simp only [point_zero, point_one]
    ring

theorem over_cont (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) {F : Letters → ℂ}
    (hF : Continuous fun w => F (point s t w)) :
    Continuous fun w => F (point s t w) / lineC (point s t w) :=
  hF.div (lineC_cont s t) (lineC_ne hs ht h)

/-- The rotation of both momenta in their common plane, applied to the logarithm. -/
theorem difference (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    mean (fun x => lineA x / lineC x) s t - mean (fun x => lineB x / lineC x) s t =
      (((s - t) / max s t : ℝ) : ℂ) := by
  have b := bend_chain hs ht h
  have h₁ := plane₂ hs ht b
  have h₂ := plane₂ ht hs (bend_chain ht hs h.symm)
  rw [mean_flip] at h₂
  have x₀ := point_cont s t 0
  have x₁ := point_cont s t 1
  have x₂ := point_cont s t 2
  have x₃ := point_cont s t 3
  have x₄ := point_cont s t 4
  have cA := over_cont hs ht h (lineA_cont s t)
  have cB := over_cont hs ht h (lineB_cont s t)
  have cr := ((x₀.add x₁).add x₂).inv₀ (square_ne hs ht h)
  have fC (x : Letters) : lineC (flip x) = lineC x := by
    simp only [lineC, RotMean.flip, Fin.isValue, Matrix.cons_val]; ring
  have fr (x : Letters) : flip x 0 + flip x 1 + flip x 2 = x 0 + x 1 + x 2 := by
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val]; ring
  have hU := (((by fun_prop : Continuous fun w => 2 * point s t w 0 * point s t w 4 -
    point s t w 3 * point s t w 2).mul b.contP).add ((by fun_prop : Continuous fun w =>
      4 * point s t w 0 * point s t w 1 - point s t w 2 ^ 2).mul b.contQ)).sub
        ((by fun_prop : Continuous fun w => 3 * point s t w 2).mul b.cont)
  have hV := (((by fun_prop : Continuous fun w => 2 * point s t w 1 * point s t w 3 -
    point s t w 4 * point s t w 2).mul b.contP).add ((by fun_prop : Continuous fun w =>
      4 * point s t w 0 * point s t w 1 - point s t w 2 ^ 2).mul b.contQ)).sub
        ((by fun_prop : Continuous fun w => 3 * point s t w 2).mul b.cont)
  have h₃ : mean (fun x => (2 * x 1 * x 3 - x 4 * x 2) * ((lineC x)⁻¹ * (x 0 + x 1 + x 2)⁻¹) +
      (4 * x 0 * x 1 - x 2 ^ 2) * ((lineC x)⁻¹ * (x 0 + x 1 + x 2)⁻¹ -
        Complex.log (lineC x) * ((x 0 + x 1 + x 2) ^ 2)⁻¹) - 3 * x 2 * bend x) s t = 0 := by
    rw [← h₂]
    refine mean_congr fun w => ?_
    simp only [bend, fC, fr]
    simp only [RotMean.flip, Fin.isValue, Matrix.cons_val]
    ring
  have hr := square_mean hs ht h
  have e₁ := mean_add (F := fun x => lineA x / lineC x) (G := fun x =>
      (2 * x 0 * x 4 - x 3 * x 2) * ((lineC x)⁻¹ * (x 0 + x 1 + x 2)⁻¹) +
      (4 * x 0 * x 1 - x 2 ^ 2) * ((lineC x)⁻¹ * (x 0 + x 1 + x 2)⁻¹ -
        Complex.log (lineC x) * ((x 0 + x 1 + x 2) ^ 2)⁻¹) - 3 * x 2 * bend x) cA hU
  have cS : Continuous fun w => ((s : ℂ) - t) *
      (point s t w 0 + point s t w 1 + point s t w 2)⁻¹ := continuous_const.mul cr
  have e₂ := mean_add (F := fun x => lineB x / lineC x + ((s : ℂ) - t) *
      (x 0 + x 1 + x 2)⁻¹) (G := fun x =>
      (2 * x 1 * x 3 - x 4 * x 2) * ((lineC x)⁻¹ * (x 0 + x 1 + x 2)⁻¹) +
      (4 * x 0 * x 1 - x 2 ^ 2) * ((lineC x)⁻¹ * (x 0 + x 1 + x 2)⁻¹ -
        Complex.log (lineC x) * ((x 0 + x 1 + x 2) ^ 2)⁻¹) - 3 * x 2 * bend x) (cB.add cS) hV
  have e₃ := mean_add (F := fun x => lineB x / lineC x)
    (G := fun x => ((s : ℂ) - t) * (x 0 + x 1 + x 2)⁻¹) cB cS
  rw [h₁, add_zero] at e₁
  rw [h₃, add_zero, e₃, mean_mul, hr] at e₂
  rw [← e₁, sub_eq_iff_eq_add']
  refine Eq.trans (mean_congr fun w => ?_) (e₂.trans (by push_cast; ring))
  have n₁ := lineC_ne hs ht h w
  have n₂ := square_ne hs ht h w
  have hA : lineA (point s t w) - lineB (point s t w) =
      s - t + point s t w 3 - point s t w 4 := by
    simp only [lineA, lineB, point_zero, point_one]; ring
  have hC : lineC (point s t w) = point s t w 0 + point s t w 1 + point s t w 2 +
      point s t w 3 + point s t w 4 := rfl
  have key : lineA (point s t w) / lineC (point s t w) - lineB (point s t w) / lineC (point s t w) =
      (s - t) * (point s t w 0 + point s t w 1 + point s t w 2)⁻¹ +
        ((2 * point s t w 1 * point s t w 3 - point s t w 4 * point s t w 2) -
          (2 * point s t w 0 * point s t w 4 - point s t w 3 * point s t w 2)) *
            ((lineC (point s t w))⁻¹ * (point s t w 0 + point s t w 1 + point s t w 2)⁻¹) := by
    rw [← sub_div, hA]
    field_simp
    rw [hC]
    simp only [point_zero, point_one]
    ring
  linear_combination key

theorem total (hs : 0 < s) (ht : 0 < t) (h : s ≠ t) :
    mean (fun x => lineA x / lineC x) s t + mean (fun x => lineB x / lineC x) s t +
      mean (fun x => x 2 / lineC x) s t = 1 := by
  have cA := over_cont hs ht h (lineA_cont s t)
  have cB := over_cont hs ht h (lineB_cont s t)
  have cc := over_cont hs ht h (F := fun x => x 2) (point_cont s t 2)
  rw [← mean_add cA cB, ← mean_add (cA.add cB) cc, ← mean_one s t]
  refine mean_congr fun w => ?_
  have hn := lineC_ne hs ht h w
  rw [← add_div, ← add_div, div_eq_one_iff_eq hn]
  simp only [lineA, lineB, lineC]
  ring

end AverageMean

open RotMean AverageMean in
/-- The elementary averages, the exchange of the two momenta and the averages of `A/C`, `B/C`. -/
theorem averages : Averages where
  one s t _ _ := by
    have h : power 0 0 0 = fun _ => 1 := funext power_one
    rw [average, h, mean_one, Complex.one_re]
  first s t hs _ := by
    have h := mean_pair (fun z => ((s : ℂ) + z)⁻¹) (fun _ => 1) s t
    simp only [mul_one, square_integral, line_integral hs] at h
    have e : mean (power 1 0 0) s t = mean (fun x => ((s : ℂ) + x 3)⁻¹) s t :=
      mean_congr fun w => by simp [power, lineA, point_zero]
    have := Complex.ofReal_ne_zero.mpr pi_ne_zero
    rw [average, e, h, ← Complex.ofReal_re (phi s)]
    congr 1
    push_cast
    field_simp
    norm_num
  second s t _ ht := by
    have h := mean_pair (fun _ => 1) (fun z => ((t : ℂ) + z)⁻¹) s t
    simp only [mul_one, one_mul, square_integral, line_integral ht] at h
    have e : mean (power 0 1 0) s t = mean (fun x => ((t : ℂ) + x 4)⁻¹) s t :=
      mean_congr fun w => by simp [power, lineB, point_one]
    have := Complex.ofReal_ne_zero.mpr pi_ne_zero
    rw [average, e, h, ← Complex.ofReal_re (phi t)]
    congr 1
    push_cast
    field_simp
    norm_num
  both s t hs ht := by
    have h := mean_pair (fun z => ((s : ℂ) + z)⁻¹) (fun z => ((t : ℂ) + z)⁻¹) s t
    simp only [line_integral hs, line_integral ht] at h
    have e : mean (power 1 1 0) s t =
        mean (fun x => ((s : ℂ) + x 3)⁻¹ * ((t : ℂ) + x 4)⁻¹) s t :=
      mean_congr fun w => by simp [power, lineA, lineB, point_zero, point_one]
    have := Complex.ofReal_ne_zero.mpr pi_ne_zero
    rw [average, e, h, ← Complex.ofReal_re (phi s * phi t)]
    congr 1
    push_cast
    field_simp
    norm_num
  swap i j k s t _ _ := by
    rw [average, average, mean_flip]
    simp only [power_flip]
  left s t hs ht h := by
    have e : mean (power (-1) 0 1) s t = mean (fun x => lineA x / lineC x) s t :=
      mean_congr fun w => by simp [power, div_eq_mul_inv]
    have h₁ := congrArg Complex.re (difference hs ht h)
    have h₂ := congrArg Complex.re (total hs ht h)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re] at h₁ h₂
    rw [average, tilted, e]
    linarith
  right s t hs ht h := by
    have e : mean (power 0 (-1) 1) s t = mean (fun x => lineB x / lineC x) s t :=
      mean_congr fun w => by simp [power, div_eq_mul_inv]
    have h₁ := congrArg Complex.re (difference hs ht h)
    have h₂ := congrArg Complex.re (total hs ht h)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re] at h₁ h₂
    rw [average, tilted, e]
    linarith
end
end QED.ChainPilot.Twin.Space
end

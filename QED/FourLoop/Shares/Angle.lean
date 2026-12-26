/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The angular average of an electron denominator

`∫₀^π sin² θ / (a + i b cos θ) dθ = π / (a + √(a² + b²))` for `a > 0`.
-/

@[expose] public section
open MeasureTheory Set Real
namespace QED.FourLoop.Shares

variable {a b : ℝ}

/-- `√(a² + b²)`. -/
noncomputable def root (a b : ℝ) := √(a^2+b^2)

theorem root_sq (a b : ℝ) : root a b^2 = a^2+b^2 := sq_sqrt (by positivity)
theorem root_nonneg (a b : ℝ) : 0 ≤ root a b := sqrt_nonneg _

theorem root_gt (ha : 0 < a) (hb : b ≠ 0) : a < root a b := by
  have := root_sq a b
  have := root_nonneg a b
  have : 0 < b^2 := by positivity
  nlinarith

theorem denominator_pos (ha : 0 < a) (b t : ℝ) : 0 < a^2+b^2*cos t^2 := by positivity

/-- The even part. -/
theorem even_average (ha : 0 < a) (b : ℝ) :
    ∫ t in (0:ℝ)..π, sin t^2 * (a/(a^2+b^2*cos t^2)) = π/(a+root a b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · have hr : root a 0 = a := by simp [root,ha.le]
    rw [hr]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero]
    rw [intervalIntegral.integral_mul_const,integral_sin_sq]
    simp only [sin_zero,cos_zero,sin_pi,cos_pi]
    field_simp
    ring
  have hs := root_gt ha hb
  have hq := root_sq a b
  set s := root a b
  have hs0 : 0 < s := ha.trans hs
  set r := (s-a)/(s+a) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set β := -(a/((a+s)^2*r)) - 1/(a+s) with hβ
  have hc (t : ℝ) : 0 < 1+r*cos (2*t) := by nlinarith [neg_one_le_cos (2*t)]
  have hd (t : ℝ) : HasDerivAt (fun t => 1/(a+s)*t + β*arctan (r*sin (2*t)/(1+r*cos (2*t))))
      (sin t^2 * (a/(a^2+b^2*cos t^2))) t := by
    have h2 : HasDerivAt (fun t : ℝ => 2*t) 2 t := by simpa using (hasDerivAt_id t).const_mul (2:ℝ)
    have hu := ((hasDerivAt_sin (2*t)).comp t h2).const_mul r
    have hv := (((hasDerivAt_cos (2*t)).comp t h2).const_mul r).const_add 1
    have hw := (hu.div hv (hc t).ne').arctan.const_mul β
    have hx := ((hasDerivAt_id t).const_mul (1/(a+s))).add hw
    refine (hx.congr_deriv ?_)
    have hcs := sin_sq_add_cos_sq (2*t)
    have h3 := cos_two_mul t
    have h4 := sin_sq_add_cos_sq t
    have hbb : b^2 = s^2-a^2 := by linarith
    have hps : sin t^2 = (1-cos (2*t))/2 := by linarith
    have hpc : cos t^2 = (1+cos (2*t))/2 := by linarith
    rw [hps,hpc]
    simp only [Function.comp_apply,Pi.div_apply]
    set c := cos (2*t)
    set σ := sin (2*t)
    have hQ : 0 < 1+2*r*c+r^2 := by nlinarith [neg_one_le_cos (2*t),sq_nonneg (1-r)]
    have hn : (1+r*c)^2+(r*σ)^2 = 1+2*r*c+r^2 := by linear_combination r^2*hcs
    have hD : a^2+b^2*((1+c)/2) = (a+s)^2/4*(1+2*r*c+r^2) := by
      rw [hbb,hr]
      field_simp
      ring
    rw [hD]
    have e1 : 1/(1+(r*σ/(1+r*c))^2)*((r*(c*2)*(1+r*c)-r*σ*(r*(-σ*2)))/(1+r*c)^2) =
        2*(r*c+r^2)/(1+2*r*c+r^2) := by
      have h1 : 1+r*c ≠ 0 := (hc t).ne'
      have hi : 1+(r*σ/(1+r*c))^2 = (1+2*r*c+r^2)/(1+r*c)^2 := by
        rw [← hn]
        field_simp
      rw [hi]
      field_simp
      linear_combination r*hcs
    have hτ : 0 < a+s := by positivity
    have hra : r*(a+s) = s-a := by rw [hr,add_comm s a]; field_simp
    clear_value β r s
    have hb' : β = -((1+r)/(2*r*(a+s))) := by
      have h1 : 2*a = (a+s)*(1-r) := by linear_combination hra
      have h2 : a/((a+s)^2*r) = (1-r)/(2*r*(a+s)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (r*(a+s))*h1
      rw [hβ,h2]
      field_simp
      ring
    have hh : (1-c)/2*(a/((a+s)^2/4*(1+2*r*c+r^2))) =
        (1-c)*(1-r)/((a+s)*(1+2*r*c+r^2)) := by
      have h1 : 2*a = (a+s)*(1-r) := by linear_combination hra
      rw [show a = (a+s)*(1-r)/2 by linarith,show (a+s)*(1-r)/2+s = a+s by linarith]
      field_simp
      ring
    rw [e1,hb',hh]
    generalize a+s = τ at hτ
    generalize hq : 1+2*r*c+r^2 = Q at hQ
    rw [← sub_eq_zero]
    trans (Q-(1+2*r*c+r^2))/(τ*Q)
    · field_simp
      ring
    · rw [hq,sub_self,zero_div]
  have hcont : Continuous fun t : ℝ => sin t^2 * (a/(a^2+b^2*cos t^2)) :=
    (continuous_sin.pow 2).mul (continuous_const.div (by fun_prop)
      fun t => (denominator_pos ha b t).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _)]
  have h2 : sin (2*π) = 0 := by simp
  simp only [h2,mul_zero,sin_zero,zero_div,arctan_zero]
  ring

/-- The odd part. -/
theorem odd_average (a b : ℝ) :
    ∫ t in (0:ℝ)..π, sin t^2 * (b*cos t/(a^2+b^2*cos t^2)) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t => sin t^2 * (b*cos t/(a^2+b^2*cos t^2))) (a:=0) (b:=π) π
  simp only [sin_pi_sub,cos_pi_sub,sub_self,sub_zero,neg_sq,mul_neg,neg_div,
    intervalIntegral.integral_neg] at h
  linarith

theorem reciprocal (ha : 0 < a) (b t : ℝ) :
    ((a:ℂ) + Complex.I*((b*cos t:ℝ):ℂ))⁻¹ =
      ((a/(a^2+b^2*cos t^2):ℝ):ℂ) - Complex.I*((b*cos t/(a^2+b^2*cos t^2):ℝ):ℂ) := by
  have h := denominator_pos ha b t
  have hz : (a:ℂ) + Complex.I*((b*cos t:ℝ):ℂ) ≠ 0 := by
    intro hh
    have := congrArg Complex.re hh
    simp at this
    exact ha.ne' this
  have hd : ((a^2+b^2*cos t^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  rw [inv_eq_iff_eq_inv,eq_comm,inv_eq_iff_eq_inv,eq_comm,inv_eq_one_div,div_eq_iff hz]
  push_cast at hd ⊢
  field_simp
  linear_combination ((b:ℂ)^2*Complex.cos t^2)*Complex.I_sq

/-- **The angular average.** -/
theorem average (ha : 0 < a) (b : ℝ) :
    ∫ t in (0:ℝ)..π, ((sin t^2:ℝ):ℂ) * ((a:ℂ) + Complex.I*((b*cos t:ℝ):ℂ))⁻¹ =
      ((π/(a+root a b):ℝ):ℂ) := by
  have hc : Continuous fun t : ℝ => (a^2+b^2*cos t^2) := by fun_prop
  have hn (t : ℝ) := (denominator_pos ha b t).ne'
  have h1 : Continuous fun t : ℝ => sin t^2 * (a/(a^2+b^2*cos t^2)) :=
    (continuous_sin.pow 2).mul (continuous_const.div hc hn)
  have h2 : Continuous fun t : ℝ => sin t^2 * (b*cos t/(a^2+b^2*cos t^2)) :=
    (continuous_sin.pow 2).mul ((continuous_const.mul continuous_cos).div hc hn)
  have he (t : ℝ) : ((sin t^2:ℝ):ℂ) * ((a:ℂ) + Complex.I*((b*cos t:ℝ):ℂ))⁻¹ =
      ((sin t^2 * (a/(a^2+b^2*cos t^2)):ℝ):ℂ) -
        Complex.I*((sin t^2 * (b*cos t/(a^2+b^2*cos t^2)):ℝ):ℂ) := by
    rw [reciprocal ha]
    push_cast
    ring
  have hi : Continuous fun t : ℝ => ((sin t^2 * (a/(a^2+b^2*cos t^2)):ℝ):ℂ) :=
    Complex.continuous_ofReal.comp h1
  have hj : Continuous fun t : ℝ => Complex.I*((sin t^2 * (b*cos t/(a^2+b^2*cos t^2)):ℝ):ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp h2)
  simp only [he]
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal,even_average ha,odd_average]
  simp

end QED.FourLoop.Shares
end

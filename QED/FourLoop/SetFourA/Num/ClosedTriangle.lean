/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ClosedBubble
public import QED.FourLoop.SetFourA.Num.ClosedMoment
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The scalar triangle in closed form

`triangle_closed`: the integral of `1 / D` over the triangle is `triangleClosed`, a sum of six
values of `dilogAngle`. Both sides, multiplied by the square of the scale of the lengths, vanish at
scale zero and have the same derivative: the integral of `1 / D²` is a sum of three bubbles, and
each of them is the derivative of one term with `dilogAngle`.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num

/-! ### The function `dilogAngle` -/

/-- The denominator of `dilogAngle` is positive if `sin θ ≠ 0`. -/
theorem angleDen_pos {θ : ℝ} (hθ : Real.sin θ ≠ 0) (s : ℝ) :
    0 < 1 - 2 * s * Real.cos θ + s ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  have h1 : 0 < Real.sin θ ^ 2 := by positivity
  nlinarith [sq_nonneg (s - Real.cos θ)]

theorem dilogAngle_integrable (θ x y : ℝ) : IntervalIntegrable
    (fun s => -Real.log s * Real.sin θ / (1 - 2 * s * Real.cos θ + s ^ 2)) volume x y := by
  by_cases hθ : Real.sin θ = 0
  · simp [hθ]
  · have h : Continuous fun s : ℝ => -Real.sin θ / (1 - 2 * s * Real.cos θ + s ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun s => (angleDen_pos hθ s).ne'
    refine (intervalIntegral.intervalIntegrable_log'.mul_continuousOn h.continuousOn).congr ?_
    intro s _
    ring

theorem continuous_dilogAngle (θ : ℝ) : Continuous fun v => dilogAngle v θ :=
  intervalIntegral.continuous_primitive (dilogAngle_integrable θ) 0

theorem hasDerivAt_dilogAngle (θ : ℝ) {v : ℝ} (hv : 0 < v) : HasDerivAt (fun v => dilogAngle v θ)
    (-Real.log v * Real.sin θ / (1 - 2 * v * Real.cos θ + v ^ 2)) v := by
  by_cases hθ : Real.sin θ = 0
  · simpa [dilogAngle, hθ] using hasDerivAt_const v (0 : ℝ)
  · have hc : ContinuousOn (fun s => -Real.log s * Real.sin θ / (1 - 2 * s * Real.cos θ + s ^ 2))
        (Ioi 0) := ContinuousOn.div ((Real.continuousOn_log.mono fun s hs => (ne_of_gt hs)).neg.mul
          continuousOn_const) (by fun_prop) fun s _ => (angleDen_pos hθ s).ne'
    exact intervalIntegral.integral_hasDerivAt_right (dilogAngle_integrable θ 0 v)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi v hv) (hc.continuousAt (Ioi_mem_nhds hv))

/-! ### One side of the triangle -/

theorem continuous_decay : ContinuousOn decay (Ici 0) := by
  refine continuousOn_const.div (by fun_prop) fun Q hQ => ?_
  have : 0 < √(Q ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have := mem_Ici.1 hQ
  positivity

theorem hasDerivAt_decay {Q : ℝ} (hQ : 0 ≤ Q) :
    HasDerivAt decay (-decay Q / √(Q ^ 2 + 4)) Q := by
  have h : 0 < √(Q ^ 2 + 4) := Real.sqrt_pos.2 (by positivity)
  have h1 : Q + √(Q ^ 2 + 4) ≠ 0 := by positivity
  have h3 := (hasDerivAt_id' Q).fun_add (((hasDerivAt_pow 2 Q).add_const 4).sqrt (by positivity))
  refine ((hasDerivAt_const Q (2 : ℝ)).fun_div h3 h1).congr_deriv ?_
  rw [decay]
  field_simp
  push_cast
  ring

/-- The term of one side of length `Q` with the opposite angle `α`, at the scale `σ`. -/
noncomputable def sideTerm (Q α σ : ℝ) : ℝ :=
  dilogAngle 1 (2 * α) - dilogAngle (decay (σ * Q) ^ 2) (2 * α)

theorem sideTerm_zero (Q α : ℝ) : sideTerm Q α 0 = 0 := by
  have h : decay 0 = 1 := by
    rw [decay, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [sideTerm, zero_mul, h, one_pow, sub_self]

theorem continuousOn_sideTerm {Q : ℝ} (hQ : 0 < Q) (α : ℝ) :
    ContinuousOn (sideTerm Q α) (Icc 0 1) := by
  refine continuousOn_const.sub ((continuous_dilogAngle _).comp_continuousOn
    ((continuous_decay.comp (by fun_prop) fun σ hσ => ?_).pow 2))
  exact mul_nonneg hσ.1 hQ.le

/-- **The derivative of the term of one side is a bubble.** -/
theorem hasDerivAt_sideTerm {Q α σ : ℝ} (hQ : 0 < Q) (hσ : 0 < σ) (hα : 0 < Real.sin α) :
    HasDerivAt (sideTerm Q α) (2 * σ * Q ^ 2 * Real.sin α * Real.cos α * bubble (σ * Q) /
      (σ ^ 2 * Q ^ 2 + 4 * Real.sin α ^ 2)) σ := by
  have hq := mul_pos hσ hQ
  have hv := decay_pos hq.le
  have hv1 := decay_lt_one hq
  have h1 := ((hasDerivAt_decay hq.le).comp σ ((hasDerivAt_id' σ).mul_const Q)).pow 2
  have h2 := ((hasDerivAt_dilogAngle (2 * α) (pow_pos hv 2)).comp σ h1).const_sub
    (dilogAngle 1 (2 * α))
  refine h2.congr_deriv ?_
  have e2 : √((σ * Q) ^ 2 + 4) = (1 + decay (σ * Q) ^ 2) / decay (σ * Q) := by
    rw [root_decay hq.le]
    field_simp
  have e1 : σ ^ 2 * Q ^ 2 = (1 - decay (σ * Q) ^ 2) ^ 2 / decay (σ * Q) ^ 2 := by
    rw [← sq_decay hq.le]
    ring
  have hcos : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq α
  have hl : σ * Q * decay (σ * Q) = 1 - decay (σ * Q) ^ 2 := by
    nth_rw 1 [length_decay hq.le]
    field_simp
  simp only [Function.comp_apply]
  rw [bubble_decay hq, e2, e1, Real.log_pow, Real.sin_two_mul, Real.cos_two_mul, hcos]
  generalize decay (σ * Q) = v at hv hv1 hl
  generalize Real.sin α = s at hα
  have k1 : 0 < 1 - v ^ 2 := by nlinarith
  have k2 : 1 - v ^ 4 = (1 - v ^ 2) * (1 + v ^ 2) := by ring
  have k3 : 1 - 2 * v ^ 2 * (2 * (1 - s ^ 2) - 1) + (v ^ 2) ^ 2 =
      (1 - v ^ 2) ^ 2 + 4 * s ^ 2 * v ^ 2 := by ring
  rw [k2, k3]
  field_simp
  push_cast
  linear_combination 4 * Real.log v * Real.cos α * v * hl

/-! ### The triangle -/

/-- The derivative of the term of one side is the term of this side in `secondMoment`. -/
private theorem side_match {p q r d σ E s c : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hd : 0 < d) (hσ : 0 < σ) (hs : s = d / (q * r))
    (hc : c = (q ^ 2 + r ^ 2 - p ^ 2) / (2 * q * r)) :
    2 * σ * p ^ 2 * s * c * E / (σ ^ 2 * p ^ 2 + 4 * s ^ 2) =
      d * σ * (p ^ 2 * (q ^ 2 + r ^ 2 - p ^ 2) * E) / (4 * d ^ 2 + σ ^ 2 * (p * q * r) ^ 2) := by
  rw [hs, hc]
  field_simp
  ring

/-- The sine and the cosine of an angle of the triangle. -/
theorem angle_values {p q r d : ℝ} (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)
    (hg : gram (p ^ 2) (q ^ 2) (r ^ 2) = 4 * d ^ 2) :
    Real.sin (Real.arccos ((q ^ 2 + r ^ 2 - p ^ 2) / (2 * q * r))) = d / (q * r) ∧
      Real.cos (Real.arccos ((q ^ 2 + r ^ 2 - p ^ 2) / (2 * q * r))) =
        (q ^ 2 + r ^ 2 - p ^ 2) / (2 * q * r) := by
  have e : 1 - ((q ^ 2 + r ^ 2 - p ^ 2) / (2 * q * r)) ^ 2 = (d / (q * r)) ^ 2 := by
    rw [gram] at hg
    field_simp
    linear_combination hg
  have h : 0 < (d / (q * r)) ^ 2 := by positivity
  refine ⟨by rw [Real.sin_arccos, e, Real.sqrt_sq (by positivity)], ?_⟩
  exact Real.cos_arccos (by nlinarith) (by nlinarith)

/-- **The scalar triangle in terms of the lengths and the angles.** Here `d` is twice the area. -/
theorem triangle_sides {p q r d α β γ : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hd : 0 < d)
    (hg : gram (p ^ 2) (q ^ 2) (r ^ 2) = 4 * d ^ 2)
    (hα : Real.sin α = d / (q * r) ∧ Real.cos α = (q ^ 2 + r ^ 2 - p ^ 2) / (2 * q * r))
    (hβ : Real.sin β = d / (r * p) ∧ Real.cos β = (r ^ 2 + p ^ 2 - q ^ 2) / (2 * r * p))
    (hγ : Real.sin γ = d / (p * q) ∧ Real.cos γ = (p ^ 2 + q ^ 2 - r ^ 2) / (2 * p * q)) :
    ∫ z in tri, 1 / denA (p ^ 2) (q ^ 2) (r ^ 2) z.1 z.2 =
      (sideTerm p α 1 + sideTerm q β 1 + sideTerm r γ 1) / d := by
  let I : ℝ → ℝ := fun σ => ∫ z in tri,
    σ ^ 2 / denA (σ ^ 2 * p ^ 2) (σ ^ 2 * q ^ 2) (σ ^ 2 * r ^ 2) z.1 z.2
  let F : ℝ → ℝ := fun σ => d * I σ - (sideTerm p α σ + sideTerm q β σ + sideTerm r γ σ)
  have hI (σ : ℝ) := hasDerivAt_scale (sq_nonneg p) (sq_nonneg q) (sq_nonneg r) σ
  have hF : ContinuousOn F (Icc 0 1) := by
    refine ContinuousOn.sub (fun σ _ => ((hI σ).continuousAt.continuousWithinAt).const_mul d) ?_
    exact ((continuousOn_sideTerm hp α).add (continuousOn_sideTerm hq β)).add
      (continuousOn_sideTerm hr γ)
  have hd' : ∀ σ ∈ Ioo (0 : ℝ) 1, HasDerivAt F 0 σ := by
    intro σ hσ
    have h0 := hσ.1
    have h1 := hasDerivAt_sideTerm hp h0 (by rw [hα.1]; positivity : 0 < Real.sin α)
    have h2 := hasDerivAt_sideTerm hq h0 (by rw [hβ.1]; positivity : 0 < Real.sin β)
    have h3 := hasDerivAt_sideTerm hr h0 (by rw [hγ.1]; positivity : 0 < Real.sin γ)
    refine (((hI σ).const_mul d).sub ((h1.add h2).add h3)).congr_deriv ?_
    have eg : gram (σ ^ 2 * p ^ 2) (σ ^ 2 * q ^ 2) (σ ^ 2 * r ^ 2) = σ ^ 4 * (4 * d ^ 2) := by
      rw [← hg, gram, gram]
      ring
    have m := secondMoment (a := σ ^ 2 * p ^ 2) (b := σ ^ 2 * q ^ 2) (c := σ ^ 2 * r ^ 2)
      (by positivity) (by positivity) (by positivity) (by rw [eg]; positivity)
    have ed (t : ℝ) (ht : 0 < t) : edgeInt (σ ^ 2 * t ^ 2) = bubble (σ * t) := by
      rw [← bubble_closed (mul_pos h0 ht), edgeInt, mul_pow]
    rw [eg, ed p hp, ed q hq, ed r hr] at m
    have e : ∫ z in tri, 2 * σ /
        denA (σ ^ 2 * p ^ 2) (σ ^ 2 * q ^ 2) (σ ^ 2 * r ^ 2) z.1 z.2 ^ 2 =
        2 * σ * ∫ z in tri, 1 /
          denA (σ ^ 2 * p ^ 2) (σ ^ 2 * q ^ 2) (σ ^ 2 * r ^ 2) z.1 z.2 ^ 2 := by
      rw [← integral_const_mul]
      simp only [mul_one_div]
    rw [e, m, side_match hp hq hr hd h0 hα.1 hα.2, side_match hq hr hp hd h0 hβ.1 hβ.2,
      side_match hr hp hq hd h0 hγ.1 hγ.2, show q * r * p = p * q * r by ring,
      show r * p * q = p * q * r by ring]
    have k : 0 < 4 * d ^ 2 + σ ^ 2 * (p * q * r) ^ 2 := by positivity
    have k1 : 2 * (σ ^ 4 * (4 * d ^ 2) + σ ^ 2 * p ^ 2 * (σ ^ 2 * q ^ 2) * (σ ^ 2 * r ^ 2)) =
        2 * σ ^ 4 * (4 * d ^ 2 + σ ^ 2 * (p * q * r) ^ 2) := by ring
    rw [k1]
    field_simp
    ring
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) one_pos hF hd'
  have h0 : F 0 = 0 := by simp [F, I, sideTerm_zero]
  rw [h0, sub_zero, sub_zero, div_one] at ht
  have h1 : I 1 = ∫ z in tri, 1 / denA (p ^ 2) (q ^ 2) (r ^ 2) z.1 z.2 := by
    simp only [I, one_pow, one_mul]
  rw [eq_div_iff hd.ne', ← h1]
  simp only [F] at ht
  linear_combination -ht

/-- **The scalar triangle in closed form.** -/
theorem triangle_closed {x r w : ℝ} (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1) :
    ∫ p in tri, 1 / denA (sideLen x r w 2 ^ 2) (sideLen x r w 0 ^ 2) (sideLen x r w 1 ^ 2)
      p.1 p.2 = triangleClosed x r w := by
  have hM := Real.exp_pos x
  have h2 : 0 < 1 + r * w := by nlinarith [mul_pos hr.1 hw.1]
  have hr0 := hr.1
  have hl : ∀ i, 0 < ratioLen r w i := by
    intro i
    fin_cases i
    exacts [hr0, one_pos, h2]
  have hA : 0 < areaFactor r w := by
    rw [areaFactor]
    refine mul_pos (by nlinarith [hw.1, hw.2]) ?_
    nlinarith [hr.1, hr.2, mul_pos hr.1 hw.1]
  have hd : 0 < doubleArea x r w := by
    rw [doubleArea]
    positivity
  have hs : ∀ i, 0 < sideLen x r w i := fun i => mul_pos hM (hl i)
  have ec : ∀ i, shapeCos r w i = (sideLen x r w (i + 1) ^ 2 + sideLen x r w (i + 2) ^ 2 -
      sideLen x r w i ^ 2) / (2 * sideLen x r w (i + 1) * sideLen x r w (i + 2)) := by
    intro i
    have := hl i
    have := hl (i + 1)
    have := hl (i + 2)
    simp only [shapeCos, sideLen]
    field_simp
  have hg : gram (sideLen x r w 2 ^ 2) (sideLen x r w 0 ^ 2) (sideLen x r w 1 ^ 2) =
      4 * doubleArea x r w ^ 2 := by
    rw [doubleArea, div_pow, mul_pow, Real.sq_sqrt hA.le]
    simp only [gram, sideLen, ratioLen, areaFactor, Matrix.cons_val]
    ring
  have hg0 : gram (sideLen x r w 0 ^ 2) (sideLen x r w 1 ^ 2) (sideLen x r w 2 ^ 2) =
      4 * doubleArea x r w ^ 2 := by
    rw [← hg, gram, gram]
    ring
  have hg1 : gram (sideLen x r w 1 ^ 2) (sideLen x r w 2 ^ 2) (sideLen x r w 0 ^ 2) =
      4 * doubleArea x r w ^ 2 := by
    rw [← hg, gram, gram]
    ring
  have a2 := angle_values (hs 0) (hs 1) hd hg
  have a0 := angle_values (hs 1) (hs 2) hd hg0
  have a1 := angle_values (hs 2) (hs 0) hd hg1
  rw [triangle_sides (hs 2) (hs 0) (hs 1) hd hg a2 a0 a1, triangleClosed]
  simp only [Fin.sum_univ_three, sideTerm, shapeAngle, ec, one_mul]
  simp only [Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

end QED.FourLoop.SetFourA.Num

end

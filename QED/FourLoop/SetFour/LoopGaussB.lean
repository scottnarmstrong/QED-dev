/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopTensorB
public import QED.TotalProof.LblEuclidSoft
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Group IV(b): Gaussian integrals for the inner photon

At the parameter `s` the inner photon has the propagator `gaussE s l = exp (-s l²)`.

* `integral_gaussE`: its integral is `(π / s)²`;
* `gauss_pow`: with a power `‖p + l‖ ^ (-γ)`, `0 ≤ γ < 4`, the integral is at most
  `C s ^ (γ / 2 - 2)`, uniformly in `p`;
* `radWeight`: the weight `min (s ^ (-3/4)) (s ^ (-3/2))`, integrable on the positive axis;
* `gauss_five`, `gauss_eleven`: the two integrals which bound the pieces of the loop with the inner
  photon.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

/-- The propagator of the inner photon at the parameter `s`. -/
noncomputable def gaussE (s : ℝ) (l : E4) : ℝ := Real.exp (-s * sqE l)

theorem gaussE_pos (s : ℝ) (l : E4) : 0 < gaussE s l := Real.exp_pos _

theorem measurable_gaussE : Measurable fun x : ℝ × E4 => gaussE x.1 x.2 := by
  unfold gaussE sqE; fun_prop

theorem gaussE_neg (s : ℝ) (l : E4) : gaussE s (-l) = gaussE s l := by simp [gaussE, sqE]

private theorem gaussE_prod (s : ℝ) (l : E4) : gaussE s l = ∏ μ, Real.exp (-s * l μ ^ 2) := by
  rw [gaussE, sqE, Finset.mul_sum, Real.exp_sum]

theorem integrable_gaussE {s : ℝ} (hs : 0 < s) : Integrable (gaussE s) := by
  have h : Integrable fun l : E4 => ∏ μ, Real.exp (-s * l μ ^ 2) :=
    Integrable.fintype_prod (f := fun (_ : Fin 4) (x : ℝ) => Real.exp (-s * x ^ 2)) fun _ =>
      integrable_exp_neg_mul_sq hs
  exact h.congr (.of_forall fun l => (gaussE_prod s l).symm)

theorem integral_gaussE {s : ℝ} (hs : 0 < s) : ∫ l, gaussE s l = Real.pi ^ 2 * s ^ (-2 : ℝ) := by
  simp only [gaussE_prod]
  rw [integral_fintype_prod_volume_eq_prod (fun _ (x : ℝ) => Real.exp (-s * x ^ 2))]
  simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity),
    Real.rpow_neg hs.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-! ### A power in the integral -/

/-- The power on the ball of radius `1`. -/
private noncomputable def core (γ : ℝ) (x : E4) : ℝ :=
  (Metric.ball (0 : E4) 1).indicator (fun x => ‖x‖ ^ (-γ)) x

private theorem integrable_core {γ : ℝ} (h4 : γ < 4) : Integrable (core γ) := by
  refine (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 ?_
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := γ) (by simp) (by simpa) ?_
    (by fun_prop : Measurable fun x : E4 => ‖x‖ ^ (-γ)).aestronglyMeasurable
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (by positivity), one_mul]

private theorem core_nonneg (γ : ℝ) (x : E4) : 0 ≤ core γ x :=
  indicator_nonneg (fun _ _ => by positivity) x

/-- **The Gaussian integral of a power**, uniformly in the shift. -/
theorem gauss_pow {γ : ℝ} (h0 : 0 ≤ γ) (h4 : γ < 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ p : E4,
    Integrable (fun l => gaussE s l * ‖p + l‖ ^ (-γ)) ∧
      ∫ l, gaussE s l * ‖p + l‖ ^ (-γ) ≤ C * s ^ (γ / 2 - 2) := by
  have hC : 0 ≤ ∫ x, core γ x := integral_nonneg (core_nonneg γ)
  refine ⟨Real.pi ^ 2 + ∫ x, core γ x, by positivity, fun s hs p => ?_⟩
  set r : ℝ := s ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs _
  have pw (e : ℝ) : r ^ e = s ^ (e / 2) := by
    rw [hr, ← Real.rpow_mul hs.le]; congr 1; ring
  have hcomp : Integrable fun l => core γ (r • (p + l)) :=
    ((integrable_core h4).comp_smul hr0.ne').comp_add_left p
  have hmaj : Integrable fun l => r ^ γ * gaussE s l + r ^ γ * core γ (r • (p + l)) :=
    ((integrable_gaussE hs).const_mul _).add (hcomp.const_mul _)
  have hle (l : E4) : gaussE s l * ‖p + l‖ ^ (-γ) ≤
      r ^ γ * gaussE s l + r ^ γ * core γ (r • (p + l)) := by
    have g1 : gaussE s l ≤ 1 := Real.exp_le_one_iff.2 (by
      have := (sq_nonneg _).trans (norm_sq_le_sqE l); nlinarith)
    have g0 := (gaussE_pos s l).le
    have hrγ : 0 ≤ r ^ γ := by positivity
    have scale : ‖p + l‖ ^ (-γ) = r ^ γ * ‖r • (p + l)‖ ^ (-γ) := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, Real.mul_rpow hr0.le (norm_nonneg _), ← mul_assoc,
        ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [scale]
    by_cases hb : r • (p + l) ∈ Metric.ball (0 : E4) 1
    · rw [core, indicator_of_mem hb]
      have : 0 ≤ r ^ γ * ‖r • (p + l)‖ ^ (-γ) := by positivity
      nlinarith [mul_nonneg hrγ g0]
    · rw [core, indicator_of_notMem hb, mul_zero, add_zero]
      have h1 : ‖r • (p + l)‖ ^ (-γ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by simpa using hb) (by linarith)
      calc _ = r ^ γ * gaussE s l * ‖r • (p + l)‖ ^ (-γ) := by ring
        _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hrγ g0) h1
  have hm : Measurable fun l => gaussE s l * ‖p + l‖ ^ (-γ) := by unfold gaussE sqE; fun_prop
  have hint : Integrable fun l => gaussE s l * ‖p + l‖ ^ (-γ) := by
    refine hmaj.mono' hm.aestronglyMeasurable (.of_forall fun l => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussE_pos s l).le (by positivity))]
    exact hle l
  refine ⟨hint, (integral_mono hint hmaj hle).trans_eq ?_⟩
  rw [integral_add ((integrable_gaussE hs).const_mul _) (hcomp.const_mul _), integral_const_mul,
    integral_const_mul, integral_gaussE hs,
    integral_add_left_eq_self (fun l => core γ (r • l)) p,
    Measure.integral_comp_smul_of_nonneg volume (core γ) r (hR := hr0.le)]
  have d : Module.finrank ℝ E4 = 4 := by simp
  have e4 : (r ^ 4)⁻¹ = r ^ (-4 : ℝ) := by
    rw [Real.rpow_neg hr0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [d, e4, smul_eq_mul, pw, pw, show γ / 2 - 2 = γ / 2 + -2 by ring, Real.rpow_add hs]
  norm_num
  ring

/-! ### The weight -/

/-- The weight in the parameter of the inner photon. -/
noncomputable def radWeight (s : ℝ) : ℝ := min (s ^ (-(3 / 4) : ℝ)) (s ^ (-(3 / 2) : ℝ))

theorem radWeight_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ radWeight s :=
  le_min (by positivity) (by positivity)

theorem measurable_radWeight : Measurable radWeight := by unfold radWeight; fun_prop

theorem integrableOn_radWeight : IntegrableOn radWeight (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  have m := measurable_radWeight.aestronglyMeasurable (μ := volume)
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun s : ℝ => s ^ (-(3 / 4) : ℝ)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine h.mono' m.restrict ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs => ?_))
    rw [Real.norm_of_nonneg (radWeight_nonneg hs.1)]
    exact min_le_left _ _
  · have h : IntegrableOn (fun s : ℝ => s ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine h.mono' m.restrict ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_))
    rw [Real.norm_of_nonneg (radWeight_nonneg (one_pos.trans hs))]
    exact min_le_right _ _

/-- A bound by the weight, from a bound for small and one for large `s`. -/
theorem le_radWeight {s X C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (h0 : s ≤ 1 → X ≤ C * s ^ (-(3 / 4) : ℝ)) (h1 : 1 ≤ s → X ≤ C * s ^ (-(3 / 2) : ℝ)) :
    X ≤ C * radWeight s := by
  rcases le_total s 1 with h | h
  · refine (h0 h).trans (mul_le_mul_of_nonneg_left (le_min le_rfl ?_) hC)
    exact Real.rpow_le_rpow_of_exponent_ge hs h (by norm_num)
  · refine (h1 h).trans (mul_le_mul_of_nonneg_left (le_min ?_ le_rfl) hC)
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

private theorem one_add_pow_le {γ : ℝ} (h0 : 0 ≤ γ) {x : E4} (hx : x ≠ 0) :
    (1 + ‖x‖) ^ (-γ) ≤ ‖x‖ ^ (-γ) :=
  Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hx) (by linarith) (by linarith)

private theorem ae_add_ne (p : E4) : ∀ᵐ l : E4, p + l ≠ 0 := by
  have : ∀ᵐ l : E4, l ≠ -p := Measure.ae_ne volume (-p)
  filter_upwards [this] with l hl h
  exact hl (eq_neg_of_add_eq_zero_right h)

/-- The integral with the power `1 + ‖p + l‖`, for all `s` and for large `s`. -/
private theorem gauss_one_add {γ : ℝ} (h0 : 0 ≤ γ) (h4 : γ < 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ s : ℝ, 0 < s → ∀ p : E4, Integrable (fun l => gaussE s l * (1 + ‖p + l‖) ^ (-γ)) ∧
      ∫ l, gaussE s l * (1 + ‖p + l‖) ^ (-γ) ≤ C * s ^ (γ / 2 - 2) ∧
      ∫ l, gaussE s l * (1 + ‖p + l‖) ^ (-γ) ≤ Real.pi ^ 2 * s ^ (-2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := gauss_pow h0 h4
  refine ⟨C, hC, fun s hs p => ?_⟩
  obtain ⟨hi, hb⟩ := h s hs p
  have hm : Measurable fun l => gaussE s l * (1 + ‖p + l‖) ^ (-γ) := by
    unfold gaussE sqE; fun_prop
  have le1 (l : E4) : gaussE s l * (1 + ‖p + l‖) ^ (-γ) ≤ gaussE s l :=
    mul_le_of_le_one_right (gaussE_pos s l).le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (p + l)]) (by linarith))
  have hint : Integrable fun l => gaussE s l * (1 + ‖p + l‖) ^ (-γ) := by
    refine (integrable_gaussE hs).mono' hm.aestronglyMeasurable (.of_forall fun l => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussE_pos s l).le (by positivity))]
    exact le1 l
  refine ⟨hint, (integral_mono_ae hint hi ?_).trans hb,
    (integral_mono hint (integrable_gaussE hs) le1).trans_eq (integral_gaussE hs)⟩
  filter_upwards [ae_add_ne p] with l hl
  exact mul_le_mul_of_nonneg_left (one_add_pow_le h0 hl) (gaussE_pos s l).le

/-- The integral with the power `5 / 2`. -/
theorem gauss_five : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ p : E4,
    Integrable (fun l => gaussE s l * (1 + ‖p + l‖) ^ (-(5 / 2) : ℝ)) ∧
      ∫ l, gaussE s l * (1 + ‖p + l‖) ^ (-(5 / 2) : ℝ) ≤ C * radWeight s := by
  obtain ⟨C, hC, h⟩ := gauss_one_add (γ := 5 / 2) (by norm_num) (by norm_num)
  refine ⟨C + Real.pi ^ 2, by positivity, fun s hs p => ⟨(h s hs p).1, ?_⟩⟩
  refine le_radWeight hs (by positivity) (fun _ => ?_) fun h1 => ?_
  · refine (h s hs p).2.1.trans ?_
    rw [show (5 / 2 / 2 - 2 : ℝ) = -(3 / 4) by norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg Real.pi]) (by positivity)
  · refine (h s hs p).2.2.trans (mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) (by positivity) (by positivity))

private theorem quarter_le {s : ℝ} (hs : 0 < s) (l : E4) :
    gaussE s l * (1 + ‖l‖) ^ (1 / 4 : ℝ) ≤ (1 + s ^ (-(1 / 8) : ℝ)) * gaussE (s / 2) l := by
  have hx := norm_nonneg l
  set t : ℝ := s ^ (1 / 2 : ℝ) * ‖l‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have hq : t ^ 2 ≤ s * sqE l := by
    rw [ht, mul_pow, ← Real.rpow_natCast (s ^ (1 / 2 : ℝ)), ← Real.rpow_mul hs.le]
    norm_num
    exact mul_le_mul_of_nonneg_left (norm_sq_le_sqE l) hs.le
  have h1 : (1 + ‖l‖) ^ (1 / 4 : ℝ) ≤ 1 + ‖l‖ ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_add_le_add_rpow zero_le_one hx (by norm_num) (by norm_num)
  have h2 : t ^ (1 / 4 : ℝ) ≤ Real.exp (s * sqE l / 2) := by
    have : t ^ (1 / 4 : ℝ) ≤ 1 + t ^ 2 / 2 := by
      rcases le_total t 1 with h | h
      · linarith [Real.rpow_le_one ht0 h (by norm_num : (0 : ℝ) ≤ 1 / 4), sq_nonneg t]
      · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 4 : ℝ) ≤ 1)
        rw [Real.rpow_one] at this
        nlinarith [sq_nonneg (t - 1)]
    linarith [Real.add_one_le_exp (s * sqE l / 2)]
  have h3 : ‖l‖ ^ (1 / 4 : ℝ) = s ^ (-(1 / 8) : ℝ) * t ^ (1 / 4 : ℝ) := by
    rw [ht, Real.mul_rpow (by positivity) hx, ← Real.rpow_mul hs.le, ← mul_assoc,
      ← Real.rpow_add hs]
    norm_num
  have h4 : 1 ≤ Real.exp (s * sqE l / 2) := Real.one_le_exp (by
    have := (sq_nonneg _).trans (norm_sq_le_sqE l); positivity)
  have h5 : gaussE (s / 2) l = gaussE s l * Real.exp (s * sqE l / 2) := by
    rw [gaussE, gaussE, ← Real.exp_add]; congr 1; ring
  rw [h5, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (gaussE_pos s l).le
  rw [h3, add_mul, one_mul]
  exact add_le_add h4 (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- The integral with the power `11 / 4` and the growth `1 / 4` in the photon momentum. -/
theorem gauss_eleven : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ p : E4,
    Integrable (fun l =>
      gaussE s l * ((1 + ‖l‖) ^ (1 / 4 : ℝ) * (1 + ‖p + l‖) ^ (-(11 / 4) : ℝ))) ∧
      ∫ l, gaussE s l * ((1 + ‖l‖) ^ (1 / 4 : ℝ) * (1 + ‖p + l‖) ^ (-(11 / 4) : ℝ)) ≤
        C * radWeight s := by
  obtain ⟨C, hC, h⟩ := gauss_one_add (γ := 11 / 4) (by norm_num) (by norm_num)
  refine ⟨2 * (C * 2 + Real.pi ^ 2 * 4), by positivity, fun s hs p => ?_⟩
  obtain ⟨hi, hb, hb'⟩ := h (s / 2) (by positivity) p
  have hm : Measurable fun l => gaussE s l *
      ((1 + ‖l‖) ^ (1 / 4 : ℝ) * (1 + ‖p + l‖) ^ (-(11 / 4) : ℝ)) := by
    unfold gaussE sqE; fun_prop
  have hle (l : E4) : gaussE s l * ((1 + ‖l‖) ^ (1 / 4 : ℝ) * (1 + ‖p + l‖) ^ (-(11 / 4) : ℝ)) ≤
      (1 + s ^ (-(1 / 8) : ℝ)) * (gaussE (s / 2) l * (1 + ‖p + l‖) ^ (-(11 / 4) : ℝ)) := by
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (quarter_le hs l) (by positivity)
  have hint : Integrable fun l => gaussE s l *
      ((1 + ‖l‖) ^ (1 / 4 : ℝ) * (1 + ‖p + l‖) ^ (-(11 / 4) : ℝ)) := by
    refine (hi.const_mul (1 + s ^ (-(1 / 8) : ℝ))).mono' hm.aestronglyMeasurable
      (.of_forall fun l => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussE_pos s l).le (by positivity))]
    exact hle l
  refine ⟨hint, (integral_mono hint (hi.const_mul _) hle).trans ?_⟩
  rw [integral_const_mul]
  have h2 (e : ℝ) : (s / 2) ^ (-e) = 2 ^ e * s ^ (-e) := by
    rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
  have hπ := sq_nonneg Real.pi
  refine le_radWeight hs (by positivity) (fun h1 => ?_) fun h1 => ?_
  · have a1 : 1 + s ^ (-(1 / 8) : ℝ) ≤ 2 * s ^ (-(1 / 8) : ℝ) := by
      linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs h1 (by norm_num : -(1 / 8 : ℝ) ≤ 0)]
    have a2 : (2 : ℝ) ^ (5 / 8 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (5 / 8 : ℝ) ≤ 1)
    rw [show (11 / 4 / 2 - 2 : ℝ) = -(5 / 8) by norm_num, h2] at hb
    have a3 : C * (2 ^ (5 / 8 : ℝ) * s ^ (-(5 / 8) : ℝ)) ≤ C * 2 * s ^ (-(5 / 8) : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a2 hC) (by positivity)
    refine (mul_le_mul a1 (hb.trans a3) (integral_nonneg fun l =>
      mul_nonneg (gaussE_pos _ l).le (by positivity)) (by positivity)).trans ?_
    have a4 : s ^ (-(3 / 4) : ℝ) = s ^ (-(1 / 8) : ℝ) * s ^ (-(5 / 8) : ℝ) := by
      rw [← Real.rpow_add hs]; norm_num
    rw [a4]
    have : 0 ≤ s ^ (-(1 / 8) : ℝ) * s ^ (-(5 / 8) : ℝ) := by positivity
    nlinarith [mul_nonneg hπ this]
  · have a1 : 1 + s ^ (-(1 / 8) : ℝ) ≤ 2 := by
      linarith [Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : -(1 / 8 : ℝ) ≤ 0)]
    rw [h2, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at hb'
    refine (mul_le_mul a1 hb' (integral_nonneg fun l =>
      mul_nonneg (gaussE_pos _ l).le (by positivity)) (by norm_num)).trans ?_
    have a5 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (-2 : ℝ) ≤ -(3 / 2))
    have a6 : 0 ≤ s ^ (-(3 / 2) : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a5 hπ, mul_nonneg hC a6]

end QED.FourLoop.LoopB

end

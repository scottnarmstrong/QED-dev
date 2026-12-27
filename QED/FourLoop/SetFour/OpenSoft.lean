/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenCounter
public import QED.FourLoop.SetFour.OpenPhotonGauss
import QED.FourLoop.SetFour.OpenMeasurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Group IV(c): the infrared cancellation of the photon around all three vertices

At a large photon parameter `s` the photon around all three vertices has the two electron lines next
to it on the mass shell. This part is the integral of `exp (-s l²) / D(l)²` over the inner momentum,
with the electron denominator `D(l) = l² + 2 i l₀`.

* `soft_square`: the integral converges, and it is an integral over one electron parameter;
* `waveOne_sub_soft`: this integral agrees with the density `waveOne` of the charge counterterm up
  to `s ^ (-3 / 2)`. So the logarithms of the photon mass cancel.

For `soft_square`, `1 / D²` is written as the integral of `b exp (-b D)`. The double integral
converges absolutely only with a factor `exp (-ε b)`, and `ε` tends to zero at the end.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open QED.TotalProof.Lbl (sqE electronDen sqE_nonneg continuous_sqE)

namespace QED.FourLoop.OpenPhoton

/-! ### The kernel of the soft part -/

/-- The integrand of the soft part in the electron parameter `b`. -/
noncomputable def softKernel (s b : ℝ) : ℝ := b / (s + b) ^ 2 * Real.exp (-(b ^ 2 / (s + b)))

theorem softKernel_measurable (s : ℝ) : Measurable (softKernel s) := by
  unfold softKernel
  fun_prop

theorem softKernel_nonneg {s b : ℝ} (hb : 0 < b) : 0 ≤ softKernel s b := by
  unfold softKernel
  positivity

theorem softKernel_integrable {s : ℝ} (hs : 0 < s) : IntegrableOn (softKernel s) (Ioi 0) := by
  refine ((waveMajor_integrable hs).const_mul s⁻¹).mono'
    (softKernel_measurable s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : 0 < b)
  have hu : 0 < s + b := add_pos hs hb
  have h0 := (slack_le hs hb).1
  rw [Real.norm_of_nonneg (softKernel_nonneg hb), softKernel]
  refine mul_le_mul ?_ ((Real.exp_le_exp.mpr (by linarith)).trans (exp_half_le hs hb))
    (Real.exp_pos _).le (by positivity)
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hs]
  nlinarith [mul_pos hs hb]

/-- The density of the charge counterterm minus the soft part, under the integral. -/
theorem kernel_sub_soft {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    |waveKernel s b / 4 - softKernel s b| ≤ 2 / s ^ 2 * waveMajor s b := by
  have hu : 0 < s + b := add_pos hs hb
  have z0 := (slack_le hs hb).1
  set z := b ^ 2 / (s + b) with hz
  have h : waveKernel s b / 4 - softKernel s b =
      -(1 / (s + b) ^ 2 * ((z * (b / (s + b)) + 1 / 2 * (s / (s + b))) * Real.exp (-z))) := by
    rw [waveKernel, softKernel, ← hz, hz]
    field_simp
    ring
  have h1 : b / (s + b) ≤ 1 := (div_le_one hu).mpr (by linarith)
  have h2 : s / (s + b) ≤ 1 := (div_le_one hu).mpr (by linarith)
  have h3 : z * (b / (s + b)) + 1 / 2 * (s / (s + b)) ≤ 2 * (1 + z / 2) := by
    linarith [mul_le_of_le_one_right z0 h1]
  have h4 : (1 + z / 2) * Real.exp (-(z / 2)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (z / 2)]
  have h5 : (z * (b / (s + b)) + 1 / 2 * (s / (s + b))) * Real.exp (-z) ≤ 2 * waveMajor s b := by
    have e : Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by
      rw [← Real.exp_add]; ring_nf
    calc _ ≤ 2 * (1 + z / 2) * Real.exp (-z) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = 2 * ((1 + z / 2) * Real.exp (-(z / 2))) * Real.exp (-(z / 2)) := by rw [e]; ring
      _ ≤ 2 * Real.exp (-(z / 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_half_le hs hb) zero_le_two
  have h6 : 1 / (s + b) ^ 2 ≤ 1 / s ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ hs.le (by linarith) 2)
  rw [h, abs_neg, abs_of_nonneg (by positivity)]
  calc _ ≤ 1 / s ^ 2 * (2 * waveMajor s b) :=
        mul_le_mul h6 h5 (by positivity) (by positivity)
    _ = _ := by ring

/-- **The infrared cancellation**: the density of the charge counterterm is the soft part up to
`s ^ (-3 / 2)`. -/
theorem waveOne_sub_soft : ∃ C : ℝ, ∀ s : ℝ, 1 ≤ s →
    |waveOne s - ∫ b in Ioi (0 : ℝ), b / (s + b) ^ 2 * Real.exp (-(b ^ 2 / (s + b)))| ≤
      C / (s * √s) := by
  refine ⟨12, fun s h1 => ?_⟩
  have hs : 0 < s := one_pos.trans_le h1
  have hq : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hq0 : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  change |waveOne s - ∫ b in Ioi (0 : ℝ), softKernel s b| ≤ _
  have e : waveOne s - ∫ b in Ioi (0 : ℝ), softKernel s b =
      ∫ b in Ioi (0 : ℝ), (waveKernel s b / 4 - softKernel s b) := by
    rw [integral_sub ((waveKernel_integrable hs).div_const 4) (softKernel_integrable hs),
      integral_div, waveOne_eq s hs]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((waveMajor_integrable hs).const_mul (2 / s ^ 2)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    exact kernel_sub_soft hs hb
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (waveMajor_integral_le h1) (by positivity)).trans_eq ?_
    field_simp
    rw [hq]
    ring

/-! ### The integral over the inner momentum -/

theorem linear_exp_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun b : ℝ => b * Real.exp (-(x * b))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := x)
    (by norm_num) one_pos hx
  exact h.congr (ae_of_all _ fun b => by simp [neg_mul])

/-- The inverse square as an integral over a parameter. -/
theorem integral_inv_sq {c : ℂ} (hc : 0 < c.re) :
    ∫ b in Ioi (0 : ℝ), (b : ℂ) * cexp (-(c * b)) = (c ^ 2)⁻¹ := by
  have h0 : c ≠ 0 := fun h => by simp [h] at hc
  have hn (b : ℝ) : ‖cexp (-(c * b))‖ = Real.exp (-(c.re * b)) := by
    simp [norm_exp]
  have hd (b : ℝ) : HasDerivAt (fun b : ℝ => -((b / c + (c ^ 2)⁻¹) * cexp (-(c * b))))
      ((b : ℂ) * cexp (-(c * b))) b := by
    have h1 : HasDerivAt (fun b : ℝ => (b : ℂ)) 1 b := (hasDerivAt_id b).ofReal_comp
    have h2 : HasDerivAt (fun b : ℝ => cexp (-(c * b))) (cexp (-(c * b)) * -(c * 1)) b :=
      (h1.const_mul c).neg.cexp
    refine (((h1.div_const c).add_const _).mul h2).neg.congr_deriv ?_
    field_simp
    ring
  have hi : IntegrableOn (fun b : ℝ => (b : ℂ) * cexp (-(c * b))) (Ioi 0) := by
    refine (linear_exp_integrable hc).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : 0 < b)
    rw [norm_mul, hn, norm_real, Real.norm_of_nonneg hb.le]
  have t1 : Tendsto (fun b : ℝ => (b : ℂ) * cexp (-(c * b))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c.re hc).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [norm_mul, hn, norm_real, Real.norm_of_nonneg hb.le, Real.rpow_one, neg_mul]
  have t2 : Tendsto (fun b : ℝ => cexp (-(c * b))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c.re hc).congr fun b => ?_
    rw [hn, Real.rpow_zero, one_mul, neg_mul]
  have t : Tendsto (fun b : ℝ => -((b / c + (c ^ 2)⁻¹) * cexp (-(c * b)))) atTop (𝓝 0) := by
    have h := ((t1.const_mul c⁻¹).add (t2.const_mul (c ^ 2)⁻¹)).neg
    simp only [mul_zero, add_zero, neg_zero] at h
    exact h.congr fun b => by ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun b _ => hd b) hi t]
  simp

/-- The Gaussian integral over the inner momentum. -/
theorem integral_soft_gauss {s b : ℝ} (h : 0 < s + b) :
    ∫ l : E4, cexp (-(s * sqE l) - b * electronDen 1 l) =
      (((Real.pi / (s + b)) ^ 2 * Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) := by
  have key := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := Fin 4) (b := ((s + b : ℝ) : ℂ))
    (by simpa using h) (Pi.single 0 (-(2 * I * b)))
  have e1 (l : E4) : cexp (-(s * sqE l) - b * electronDen 1 l) =
      cexp (-((s + b : ℝ) : ℂ) * ∑ i, (l i : ℂ) ^ 2 +
        ∑ i, (Pi.single 0 (-(2 * I * b)) : Fin 4 → ℂ) i * l i) := by
    congr 1
    have e0 : ∑ i, (Pi.single 0 (-(2 * I * b)) : Fin 4 → ℂ) i * l i = -(2 * I * b) * l 0 := by
      rw [Fintype.sum_eq_single (0 : Fin 4) fun i hi => by rw [Pi.single_eq_of_ne hi, zero_mul],
        Pi.single_eq_same]
    rw [e0, electronDen, sqE]
    push_cast
    ring
  have e2 : ∑ i, (Pi.single 0 (-(2 * I * b)) : Fin 4 → ℂ) i ^ 2 = -(4 * (b : ℂ) ^ 2) := by
    rw [Fintype.sum_eq_single (0 : Fin 4) fun i hi => by
      rw [Pi.single_eq_of_ne hi, zero_pow two_ne_zero], Pi.single_eq_same]
    linear_combination 4 * (b : ℂ) ^ 2 * I_sq
  simp only [e1]
  rw [key, e2, Fintype.card_fin,
    show ((4 : ℕ) : ℂ) / 2 = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  have h' : ((s + b : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h.ne'
  have e3 : -(4 * (b : ℂ) ^ 2) / (4 * ((s + b : ℝ) : ℂ)) = ((-(b ^ 2 / (s + b)) : ℝ) : ℂ) := by
    push_cast at h' ⊢
    field_simp
  rw [e3, ← ofReal_exp]
  push_cast
  ring

/-- The formula with a cut `exp (-ε b)` in the parameter. -/
theorem soft_cut {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * ((electronDen 1 l + ε) ^ 2)⁻¹ =
      ((Real.pi ^ 2 * ∫ b in Ioi (0 : ℝ), softKernel s b * Real.exp (-(ε * b)) : ℝ) : ℂ) := by
  let G : E4 → ℝ → ℂ := fun l b => (b : ℂ) * (Real.exp (-(ε * b)) : ℂ) *
    cexp (-(s * sqE l) - b * electronDen 1 l)
  have hG : Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioi 0))) := by
    have i1 : Integrable fun l : E4 => Real.exp (-(s * sqE l)) := by
      have h := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin 4) (b := (s : ℂ))
        (by simpa using hs) 0
      refine h.norm.congr (ae_of_all _ fun l => ?_)
      have e : -(s : ℂ) * ∑ i, (l i : ℂ) ^ 2 + ∑ i, (0 : Fin 4 → ℂ) i * l i =
          ((-(s * sqE l) : ℝ) : ℂ) := by
        simp [sqE]
      simp only [e, norm_exp, ofReal_re]
    have i2 := linear_exp_integrable hε
    refine (i1.mul_prod i2).mono' (Measurable.aestronglyMeasurable ?_) ?_
    · have := electronDen_measurable 1
      have := sqE_measurable
      simp only [Function.uncurry_def, G]
      fun_prop
    · have hm : ∀ᵐ p : E4 × ℝ ∂(volume.prod (volume.restrict (Ioi 0))), 0 < p.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hm] with p hp
      have e : (-(s * sqE p.1) - p.2 * electronDen 1 p.1 : ℂ).re =
          -(s * sqE p.1) - p.2 * sqE p.1 := by
        simp [electronDen_re]
      simp only [Function.uncurry_def, G, norm_mul, norm_exp, e, norm_real, Real.norm_eq_abs,
        abs_of_pos hp, abs_of_pos (Real.exp_pos _)]
      rw [mul_comm (Real.exp (-(s * sqE p.1)))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith [mul_nonneg hp.le (sqE_nonneg p.1)]
  have e1 (l : E4) : ∫ b in Ioi (0 : ℝ), G l b =
      (Real.exp (-(s * sqE l)) : ℂ) * ((electronDen 1 l + ε) ^ 2)⁻¹ := by
    have hc : 0 < (electronDen 1 l + ε : ℂ).re := by
      rw [add_re, electronDen_re, ofReal_re]
      linarith [sqE_nonneg l]
    rw [← integral_inv_sq hc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp only [G, ofReal_exp]
    rw [mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have e2 : ∀ b ∈ Ioi (0 : ℝ), ∫ l : E4, G l b =
      ((Real.pi ^ 2 * (softKernel s b * Real.exp (-(ε * b))) : ℝ) : ℂ) := by
    intro b (hb : 0 < b)
    simp only [G]
    rw [integral_const_mul, integral_soft_gauss (add_pos hs hb), softKernel]
    have hu : (s : ℂ) + b ≠ 0 := by exact_mod_cast (add_pos hs hb).ne'
    push_cast
    field_simp
  simp only [← e1]
  rw [integral_integral_swap hG, setIntegral_congr_fun measurableSet_Ioi e2,
    integral_complex_ofReal, integral_const_mul]

/-- **The soft part of the photon around all three vertices** as an integral over one electron
parameter. -/
theorem soft_square {s : ℝ} (hs : 0 < s) :
    Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) * ((electronDen 1 l) ^ 2)⁻¹) ∧
    (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
        ((electronDen 1 l) ^ 2)⁻¹ =
      ((1 / 4 * ∫ b in Ioi (0 : ℝ), b / (s + b) ^ 2 * Real.exp (-(b ^ 2 / (s + b))) : ℝ) : ℂ) := by
  obtain ⟨C, -, h4⟩ := gauss_lineRoot_four
  have hi : Integrable fun l : E4 => Real.exp (-(s * sqE l)) * lineRoot l ^ 4 := by
    simpa only [zero_add] using (h4 s hs 0).1
  have hr (l : E4) : lineRoot l ^ 4 = (‖electronDen 1 l‖ ^ 2)⁻¹ := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, lineRoot_sq, inv_pow]
  have hD := electronDen_measurable 1
  have hq := sqE_measurable
  have hm (ε : ℝ) : AEStronglyMeasurable (fun l : E4 =>
      (Real.exp (-(s * sqE l)) : ℂ) * ((electronDen 1 l + ε) ^ 2)⁻¹) volume :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hb {ε : ℝ} (hε : 0 ≤ ε) (l : E4) (hl : l ≠ 0) :
      ‖(Real.exp (-(s * sqE l)) : ℂ) * ((electronDen 1 l + ε) ^ 2)⁻¹‖ ≤
        Real.exp (-(s * sqE l)) * lineRoot l ^ 4 := by
    have h1 : ‖electronDen 1 l‖ ≤ ‖electronDen 1 l + ε‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im, add_zero, electronDen_re]
      nlinarith [mul_nonneg (sqE_nonneg l) hε, mul_nonneg hε hε]
    rw [norm_mul, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hr]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (den_pos hl) 2)
      (pow_le_pow_left₀ (norm_nonneg _) h1 2)) (Real.exp_pos _).le
  have hne : ∀ᵐ l : E4, l ≠ 0 := by simpa only [zero_add] using ae_add_ne 0
  have hI : Integrable fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) * ((electronDen 1 l) ^ 2)⁻¹ := by
    refine hi.mono' (by simpa only [ofReal_zero, add_zero] using hm 0) (hne.mono fun l hl => ?_)
    simpa only [ofReal_zero, add_zero] using hb le_rfl l hl
  refine ⟨hI, ?_⟩
  -- the cut is removed on both sides
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have t0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun ε : ℝ => ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
      ((electronDen 1 l + ε) ^ 2)⁻¹) (𝓝[>] 0)
        (𝓝 (∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * ((electronDen 1 l) ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
      (hpos.mono fun ε hε => hne.mono fun l hl => hb hε.le l hl) hi (hne.mono fun l hl => ?_)
    have h0 : Tendsto (fun ε : ℝ => electronDen 1 l + (ε : ℂ)) (𝓝[>] 0) (𝓝 (electronDen 1 l)) := by
      simpa using ((continuous_ofReal.tendsto 0).comp t0).const_add (electronDen 1 l)
    exact ((h0.pow 2).inv₀ (pow_ne_zero 2 (electronDen_ne hl))).const_mul _
  have t2 : Tendsto (fun ε : ℝ => ∫ b in Ioi (0 : ℝ), softKernel s b * Real.exp (-(ε * b)))
      (𝓝[>] 0) (𝓝 (∫ b in Ioi (0 : ℝ), softKernel s b)) := by
    have hk := softKernel_measurable s
    refine tendsto_integral_filter_of_dominated_convergence (softKernel s)
      (Eventually.of_forall fun ε => Measurable.aestronglyMeasurable (by fun_prop))
      (hpos.mono fun ε hε => ?_) (softKernel_integrable hs) (ae_of_all _ fun b => ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb : 0 < b)
      rw [Real.norm_of_nonneg (mul_nonneg (softKernel_nonneg hb) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (softKernel_nonneg hb)
        (Real.exp_le_one_iff.mpr (by linarith [mul_pos hε hb]))
    · have h0 : Tendsto (fun ε : ℝ => Real.exp (-(ε * b))) (𝓝[>] 0) (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto _).comp (t0.mul_const b).neg
        simpa [Function.comp_def] using h
      simpa using h0.const_mul (softKernel s b)
  have t3 := (continuous_ofReal.tendsto _).comp (t2.const_mul (Real.pi ^ 2))
  have h := tendsto_nhds_unique t1 (t3.congr' (hpos.mono fun ε hε => (soft_cut hs hε).symm))
  rw [h]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [softKernel]
  push_cast
  field_simp

end QED.FourLoop.OpenPhoton

end

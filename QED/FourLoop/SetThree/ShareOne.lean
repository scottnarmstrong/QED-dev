/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.ShareLevels
public import QED.FourLoop.Shares.DressedLine
public import QED.ThreeLoopE.SetECtDensOne
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The level-one share of group III

The level-`1` share is the known portion of one renormalized vacuum polarization on the photon of
the one-loop electron line. The portion is a spectral integral of the shell functionals
`seShellSlope` and `seShellVal`. The proof has three steps.

* `spectral_one`, `spectral_kernel`: the spectral integral of the photon functions is `lineOne X`,
  and it commutes with the integral against a bounded kernel.
* `laplace_kernel`: the same for the representation of `lineOne X` by the weight `metricWeight X`.
* `slope_wave`, `value_wave`: for the photon function `exp (-(K t / m²))` the shell functionals are
  the densities `ctF₁ 4 t` and `ctS₁ 4 t`, up to constants. The substitution is `s = t x / (1 - x)`.

`levelOneFormula` is the result.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open QED.WickModel QED.OrderNine QED.ThreeLoopE
open QED.ThreeLoopE.OneFix QED.ThreeLoopE.OneBlock
open QED.ChainPilot QED.ChainPilot.Marked.Coil
open QED.ChainPilot.KS (Physical onePol)
open QED.ChainPilot.Same.Folded (mass profileAt)
open QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QFT.Corner (μ J)
open QED.FourLoop.Shares

namespace QED.FourLoop.SetThree

variable {X : Params} {D : Ct}

/-! ### The photon function and its spectral form -/

/-- The photon function of one renormalized vacuum polarization, without the factor `e² / (4 π²)`:
`K D(K)²` times the polarization. -/
noncomputable def lineOne (X : Params) (K : ℝ) : ℝ :=
  KS.dressed X X K * photonD X.mγ X.Λ K

private theorem at_mass (h : Physical X) {K v : ℝ} (hK : 0 < K) (hv : v ∈ J) :
    Panel.Photon.Distinct.density X v * Panel.Ports.Balance.single X (mass v) K =
      K * photonD X.mγ X.Λ K ^ 2 * QFT.Fold.integrand (profileAt X) (K / X.m ^ 2) v := by
  have hm := h.hm
  have hx := hv.1
  rw [Panel.Photon.Distinct.density, QFT.Fold.Extension.simple, Panel.Ports.Balance.single,
    vpPhotonT, QFT.Fold.integrand, mass]
  have h1 : K + 4 / v ^ 4 * X.m ^ 2 ≠ 0 := by positivity
  have h2 : K / X.m ^ 2 * v ^ 4 + 4 ≠ 0 := by positivity
  field_simp

/-- **The spectral form of the photon function.** -/
theorem spectral_one (h : Physical X) (hd : lower X D) {K : ℝ} (hK : 0 < K) :
    ∫ v, Panel.Photon.Distinct.density X v * Panel.Ports.Balance.single X (mass v) K ∂μ =
      lineOne X K := by
  have hm := h.hm
  rw [integral_congr_ae (QFT.Corner.inside.mono fun v hv => at_mass h hK hv), integral_const_mul]
  change _ * QFT.Fold.transform _ _ = _
  rw [Panel.Photon.scaled h hd hK.le, lineOne, KS.dressed]
  ring

private theorem single_int (h : Physical X) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (Panel.Ports.Balance.single X T) (Ioi 0) := by
  have h := integrableOn_vpPhotonT_shift h.hγ h.hΛ hT h.hm le_rfl
  simp only [zero_add] at h
  exact h

/-- The spectral integral commutes with the integral against a bounded kernel. -/
theorem spectral_kernel (h : Physical X) (hd : lower X D) {κ : ℝ → ℝ} {C : ℝ} (hκ : Measurable κ)
    (hC : ∀ K, 0 < K → |κ K| ≤ C) :
    ∫ K in Ioi (0 : ℝ), lineOne X K * κ K =
      ∫ v, Panel.Photon.Distinct.density X v *
        (∫ K in Ioi (0 : ℝ), Panel.Ports.Balance.single X (mass v) K * κ K) ∂μ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 one_pos)
  have hma : Measurable (Panel.Photon.Distinct.density X) :=
    (QFT.Fold.Extension.simple_meas (Panel.Photon.suitable h.toRegulated)).div
      (measurable_id.pow_const _)
  have hmm : Measurable (fun v : ℝ => mass v) := by unfold mass; fun_prop
  let F : ℝ × ℝ → ℝ := fun w =>
    Panel.Photon.Distinct.density X w.1 * Panel.Ports.Balance.single X (mass w.1) w.2 * κ w.2
  have hF : Measurable F := ((hma.comp measurable_fst).mul
    ((measurable_vpPhotonT X.m X.mγ X.Λ).comp
      ((hmm.comp measurable_fst).prodMk measurable_snd))).mul (hκ.comp measurable_snd)
  have hT {v : ℝ} (hv : v ∈ J) : 1 ≤ mass v :=
    (by norm_num : (1 : ℝ) ≤ 4).trans (Same.Folded.supported hv)
  have hkey {v : ℝ} (hv : v ∈ J) : ∀ K ∈ Ioi (0 : ℝ), ‖F (v, K)‖ ≤
      |Panel.Photon.Distinct.density X v| * C * Panel.Ports.Balance.single X (mass v) K := by
    intro K hK
    have h0 : 0 ≤ Panel.Ports.Balance.single X (mass v) K :=
      vpPhotonT_nonneg h.hγ h.hΛ (one_pos.trans_le (hT hv)) h.hm (le_of_lt hK)
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    calc _ ≤ |Panel.Photon.Distinct.density X v| * Panel.Ports.Balance.single X (mass v) K * C :=
          mul_le_mul_of_nonneg_left (hC K hK) (by positivity)
      _ = _ := by ring
  have hs {v : ℝ} (hv : v ∈ J) : Integrable (fun K => F (v, K)) (volume.restrict (Ioi 0)) :=
    ((single_int h (one_pos.trans_le (hT hv))).const_mul _).mono'
      (hF.comp measurable_prodMk_left).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (hkey hv))
  have hi : Integrable F (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨QFT.Corner.inside.mono fun v hv => hs hv, ?_⟩
    refine ((Panel.Photon.Distinct.weight_int h.toRegulated).abs.mul_const
      (C * Panel.Solitary.cap X)).mono'
        hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [QFT.Corner.inside] with v hv
    have ht := hT hv
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (setIntegral_mono_on (hs hv).norm ((single_int h (one_pos.trans_le ht)).const_mul _)
      measurableSet_Ioi (hkey hv)).trans ?_
    rw [integral_const_mul, mul_assoc]
    have hb := (Panel.Solitary.tail_bound h ht).2
    rw [tail_eq] at hb
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC0) (abs_nonneg _)
  have hsw := integral_integral_swap (f := fun v K => F (v, K)) hi
  refine Eq.trans ?_ (hsw.symm.trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
    simp only [F]
    rw [integral_mul_const, spectral_one h hd hK]
  · refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [F, mul_assoc]
    exact integral_const_mul _ _

/-! ### The photon function as a Laplace integral -/

/-- The photon function `exp (-(K t / m²))` of one parameter value `t`. -/
noncomputable def wave (m t K : ℝ) : ℝ := exp (-(K / m ^ 2 * t))

theorem wave_int {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (A : ℝ) :
    IntegrableOn (wave m t) (Ioi A) ∧
      ∫ K in Ioi A, wave m t K = m ^ 2 / t * exp (-(A / m ^ 2 * t)) := by
  have hc : -(t / m ^ 2) < 0 := neg_lt_zero.2 (by positivity)
  have e : wave m t = fun K => exp (-(t / m ^ 2) * K) := by
    funext K; rw [wave]; congr 1; ring
  rw [e]
  refine ⟨integrableOn_exp_mul_Ioi hc A, ?_⟩
  rw [integral_exp_mul_Ioi hc A, neg_div_neg_eq, div_div_eq_mul_div, mul_comm, mul_div_right_comm]
  congr 2; ring

theorem lineOne_laplace (h : Physical X) (he : X.e ≠ 0) {K : ℝ} (hK : 0 < K) :
    lineOne X K = 1 / X.m ^ 2 * ∫ t in Ioi (0 : ℝ), wave X.m t K * metricWeight X t :=
  (dressed_laplace ⟨h.hm, he, h.h₁, h.h₂, h.hγ, h.hL⟩ hK).1

/-- A bounded kernel acts under the Laplace integral. -/
theorem laplace_kernel (h : Physical X) (he : X.e ≠ 0) {κ : ℝ → ℝ} {C : ℝ} (hκ : Measurable κ)
    (hC : ∀ K, 0 < K → |κ K| ≤ C) :
    IntegrableOn (fun K => lineOne X K * κ K) (Ioi 0) ∧
      ∫ K in Ioi (0 : ℝ), lineOne X K * κ K = 1 / X.m ^ 2 *
        ∫ t in Ioi (0 : ℝ), metricWeight X t * ∫ K in Ioi (0 : ℝ), wave X.m t K * κ K := by
  obtain ⟨c, hc, -⟩ := exists_rate_gt h
  obtain ⟨B, hB⟩ := (photonWeight_metric h hc).bound
  have hW := (photonWeight_metric h hc).meas
  have hm := h.hm
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 one_pos)
  set W := (Ioi (0 : ℝ)).indicator (metricWeight X) with hWdef
  have eW {t : ℝ} (ht : 0 < t) : W t = metricWeight X t := indicator_of_mem ht _
  let F : ℝ × ℝ → ℝ := fun w => W w.1 * (wave X.m w.1 w.2 * κ w.2)
  have hw : Measurable fun w : ℝ × ℝ => wave X.m w.1 w.2 := by unfold wave; fun_prop
  have hF : Measurable F :=
    (hW.comp measurable_fst).mul (hw.mul (hκ.comp measurable_snd))
  have hkey (t : ℝ) : ∀ K ∈ Ioi (0 : ℝ), ‖F (t, K)‖ ≤ |W t| * C * wave X.m t K := by
    intro K hK
    have h0 : 0 ≤ wave X.m t K := (exp_pos _).le
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    calc _ ≤ |W t| * (wave X.m t K * C) := by gcongr; exact hC K hK
      _ = _ := by ring
  have hs {t : ℝ} (ht : 0 < t) : Integrable (fun K => F (t, K)) (volume.restrict (Ioi 0)) :=
    ((wave_int hm ht 0).1.const_mul _).mono' (hF.comp measurable_prodMk_left).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (hkey t))
  have hi : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht => hs ht, ?_⟩
    have hexp : IntegrableOn (fun t => B * C * X.m ^ 2 * exp (-c * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hc.1) 0).const_mul _
    refine hexp.mono' hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (setIntegral_mono_on (hs ht).norm ((wave_int hm ht 0).1.const_mul _)
      measurableSet_Ioi (hkey t)).trans ?_
    rw [integral_const_mul, (wave_int hm ht 0).2, eW ht]
    have hb := hB t ht
    calc |metricWeight X t| * C * (X.m ^ 2 / t * exp (-(0 / X.m ^ 2 * t)))
        ≤ B * (t * exp (-(c * t))) * C * (X.m ^ 2 / t * exp (-(0 / X.m ^ 2 * t))) := by gcongr
      _ = _ := by
        rw [zero_div, zero_mul, neg_zero, exp_zero, neg_mul]
        field_simp
  have el : ∀ K ∈ Ioi (0 : ℝ), lineOne X K * κ K =
      1 / X.m ^ 2 * ∫ t in Ioi (0 : ℝ), F (t, K) := fun K hK => by
    rw [lineOne_laplace h he hK, mul_assoc, ← integral_mul_const]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [F, eW ht]
    ring
  refine ⟨IntegrableOn.congr_fun (hi.integral_prod_right.const_mul _)
    (fun K hK => (el K hK).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi el, integral_const_mul,
    ← integral_integral_swap (f := fun t K => F (t, K)) hi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [F, eW ht]
  exact integral_const_mul _ _

theorem lineOne_int (h : Physical X) (he : X.e ≠ 0) : IntegrableOn (lineOne X) (Ioi 0) := by
  simpa only [mul_one] using
    (laplace_kernel h he (κ := fun _ => 1) (C := 1) measurable_const fun _ _ => by simp).1

/-! ### The shell functionals as integrals against kernels -/

theorem kappa_meas (m : ℝ) : Measurable (kappa m (-m)) := by
  unfold kappa Shares.flip cut gap; fun_prop

theorem kappaD_meas (m : ℝ) : Measurable (kappaD m (-m)) := by
  unfold kappaD flipD Shares.flip cut gap; fun_prop

private theorem near {m : ℝ} (hm : 0 < m) : Near m (-m) := ⟨hm, le_rfl, by linarith⟩

/-- The shell slope without the tail term. -/
theorem slope_kernel {m : ℝ} {R : ℝ → ℝ} (hm : 0 < m) (hR : IntegrableOn R (Ioi 0)) :
    ∫ K in Ioi (0 : ℝ), R K * (kappaD m (-m) K - 1 / 2) = seShellSlope R m := by
  have h := radialD_shell hm hR
  have hi : IntegrableOn (fun K => R K * kappaD m (-m) K) (Ioi 0) := by
    refine (hR.norm.mul_const 103).mono'
      (hR.aestronglyMeasurable.mul (kappaD_meas m).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with K hK
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((near hm).slope hK) (norm_nonneg _)
  rw [radialD, tail_eq] at h
  simp only [mul_sub]
  rw [integral_sub hi (hR.mul_const _), integral_mul_const, h]
  ring

/-! ### The shell functionals of one exponential -/

private theorem sub_deriv {t x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => t * x / (1 - x)) (t / (1 - x) ^ 2) x := by
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  refine (((hasDerivAt_id' x).const_mul t).fun_div ((hasDerivAt_id' x).const_sub 1) h1).congr_deriv
    ?_
  field_simp
  ring

/-- The substitution `s = t x / (1 - x)` in an integral over the electron parameter. -/
theorem electron_unit {t : ℝ} (ht : 0 < t) (N : ℝ → ℝ → ℝ) :
    ∫ s in Ioi (0 : ℝ), N s (s / (t + s)) * OneFix.oneW 4 t s =
      ∫ x in Ioo (0 : ℝ) 1, N (t * x / (1 - x)) x * (1 / t * exp (-(x ^ 2 / (1 - x) * t))) := by
  have inv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
      t * x / (1 - x) / (t + t * x / (1 - x)) = x := by
    have h1 : 1 - x ≠ 0 := by linarith [hx.2]
    have e : t + t * x / (1 - x) = t / (1 - x) := by field_simp; ring
    rw [e]; field_simp
  have im : (fun x => t * x / (1 - x)) '' Ioo 0 1 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact div_pos (mul_pos ht hx.1) (by linarith [hx.2])
    · intro hs
      have hs0 : 0 < s := hs
      refine ⟨s / (t + s), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
      have h1 : 1 - s / (t + s) = t / (t + s) := by field_simp; ring
      simp only [h1]
      field_simp
  have inj : InjOn (fun x => t * x / (1 - x)) (Ioo 0 1) := fun x hx y hy e => by
    have := inv hx
    simp only at e
    rw [e, inv hy] at this
    exact this.symm
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (sub_deriv hx).hasDerivWithinAt) inj]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have e : t + t * x / (1 - x) = t / (1 - x) := by field_simp; ring
  have e2 : (t / (1 - x)) ^ (-(4 / 2 : ℝ)) = ((t / (1 - x)) ^ 2)⁻¹ := by
    rw [show (-(4 / 2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity), rpow_natCast]
  have e3 : (t * x / (1 - x)) ^ 2 / (t / (1 - x)) = x ^ 2 / (1 - x) * t := by field_simp
  simp only [smul_eq_mul]
  rw [inv hx, OneFix.oneW, e, e2, e3, abs_of_pos (by positivity)]
  field_simp

private theorem wave_arg {m t : ℝ} (hm : 0 < m) (x : ℝ) :
    exp (-(shellArg m x / m ^ 2 * t)) = exp (-(x ^ 2 / (1 - x) * t)) := by
  rw [shellArg, photonVar, mul_div_cancel_left₀ _ (pow_ne_zero 2 hm.ne')]

/-- **The shell slope of one exponential is the density of the charge renormalization.** -/
theorem slope_wave {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    seShellSlope (wave m t) m = m ^ 2 / 2 * zFix 4 t := by
  have h := electron_unit ht fun s x => (1 - x) * (2 * s * (2 + (4 - 2) * x) - (4 - 2))
  rw [zFix, h, seShellSlope, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  simp only [tail_eq, (wave_int hm ht _).2, wave_arg hm]
  rw [wave, wave_arg hm]
  field_simp
  ring

/-- **The shell value of one exponential is the density of the mass counterterm.** -/
theorem value_wave {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    seShellVal (wave m t) m = m ^ 2 / 4 * m1Fix 4 t := by
  have h := electron_unit ht fun _ x => 2 + (4 - 2) * x
  rw [m1Fix_eq four_pos ht, h, seShellVal, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  simp only [tail_eq, (wave_int hm ht _).2, wave_arg hm]
  field_simp
  ring

/-! ### The formula -/

private theorem density_real {g : ℝ → ℂ} {f : ℝ → ℝ} (w : ℝ → ℝ)
    (h : ∀ t, 0 < t → g t = (f t : ℂ)) :
    oneW w g = ((∫ t in Ioi (0 : ℝ), w t * f t : ℝ) : ℂ) := by
  rw [oneW, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [h t ht]
  push_cast; rfl

/-- The shell slope of the photon function in the weight `metricWeight X`. -/
theorem slope_lineOne (h : Physical X) (he : X.e ≠ 0) :
    ((seShellSlope (lineOne X) X.m : ℝ) : ℂ) = -(oneW (metricWeight X) (ctF₁ 4) / 2) := by
  have hm := h.hm
  have hb : ∀ K, 0 < K → |kappaD X.m (-X.m) K - 1 / 2| ≤ 104 := fun K hK => by
    have := abs_le.1 ((near hm).slope hK)
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have e := (laplace_kernel h he ((kappaD_meas X.m).sub_const _) hb).2
  rw [slope_kernel hm (lineOne_int h he)] at e
  have e2 : seShellSlope (lineOne X) X.m =
      -(∫ t in Ioi (0 : ℝ), metricWeight X t * -zFix 4 t) / 2 := by
    rw [e, ← integral_neg, ← integral_div, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [slope_kernel hm (wave_int hm ht 0).1, slope_wave hm ht]
    field_simp
  rw [density_real (f := fun t => -zFix 4 t) _ fun t ht => by
    simpa using ctF₁_eq (d := 4) four_pos ht, e2]
  push_cast; ring

/-- The shell value of the photon function in the weight `metricWeight X`. -/
theorem value_lineOne (h : Physical X) (he : X.e ≠ 0) :
    ((seShellVal (lineOne X) X.m : ℝ) : ℂ) = oneW (metricWeight X) (ctS₁ 4) / 2 := by
  have hm := h.hm
  have e := (laplace_kernel h he (kappa_meas X.m) fun K hK => (near hm).bound hK).2
  have r : ∫ K in Ioi (0 : ℝ), lineOne X K * kappa X.m (-X.m) K =
      -X.m * seShellVal (lineOne X) X.m := radial_shell hm (lineOne_int h he)
  have e2 : seShellVal (lineOne X) X.m =
      (∫ t in Ioi (0 : ℝ), metricWeight X t * (m1Fix 4 t / 2)) / 2 := by
    apply mul_left_cancel₀ (neg_ne_zero.2 hm.ne')
    rw [← r, e, ← integral_div, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have r := radial_shell hm (wave_int hm ht 0).1
    rw [radial, value_wave hm ht] at r
    simp only [r]
    field_simp
    ring
  rw [density_real (f := fun t => m1Fix 4 t / 2) _ fun t ht => by
    simpa using ctS₁_eq (d := 4) four_pos ht, e2]
  push_cast; ring

/-- The spectral integrals in the portion are the shell functionals of `lineOne X`. -/
theorem portion_lineOne (h : Physical X) (he : X.e ≠ 0) (hd : lower X D) :
    Panel.Solitary.integralOf X (Panel.Solitary.slope X) =
        seShellSlope (lineOne X) X.m + photonTail (lineOne X) 0 / 2 ∧
      Panel.Solitary.integralOf X (Panel.Solitary.valueShift X) = seShellVal (lineOne X) X.m := by
  have hm := h.hm
  have hi := lineOne_int h he
  have hT {v : ℝ} (hv : v ∈ J) : 0 < mass v := Same.Folded.mass_pos hv
  constructor
  · rw [← radialD_shell hm hi, radialD,
      spectral_kernel h hd (kappaD_meas X.m) fun K hK => (near hm).slope hK]
    refine integral_congr_ae (QFT.Corner.inside.mono fun v hv => ?_)
    exact congrArg (Panel.Photon.Distinct.density X v * ·)
      (radialD_shell hm (single_int h (hT hv))).symm
  · apply mul_left_cancel₀ (neg_ne_zero.2 hm.ne')
    rw [← radial_shell hm hi, radial,
      spectral_kernel h hd (kappa_meas X.m) fun K hK => (near hm).bound hK,
      Panel.Solitary.integralOf, ← integral_const_mul]
    refine integral_congr_ae (QFT.Corner.inside.mono fun v hv => ?_)
    refine Eq.trans ?_ (congrArg (Panel.Photon.Distinct.density X v * ·)
      (radial_shell hm (single_int h (hT hv))).symm)
    simp only [Panel.Solitary.massBand, Panel.Solitary.valueShift]
    ring

/-- The share of the longitudinal part is the tail term of the shell slope. -/
theorem longShare_eq (X : Params) :
    longShare X = X.e ^ 4 / (64 * π ^ 4) * photonTail (lineOne X) 0 := by
  have hπ := Real.pi_ne_zero
  rw [longShare, loopUnit, tail_eq, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [lineOne, KS.dressed, onePol]
  field_simp
  ring

/-- **The level-one share of group III** in the weight of the dressed photon. -/
theorem levelOneFormula (h : Physical X) (he : X.e ≠ 0) (hd : lower X D) :
    LevelOneFormula X D := by
  have hs : (dressedLineShare X D).1 = Shares.triple (Panel.Solitary.portion X) :=
    (isVPShareOnShell_iff_portion h hd _).1
      ((dressedLine_iff _).1 ((isDressedLineShareOnShell_iff h hd _).2 rfl)).1
  obtain ⟨e1, e2⟩ := portion_lineOne h he hd
  have s1 := slope_lineOne h he
  have s2 := value_lineOne h he
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [LevelOneFormula, hs, longShare_eq X]
  simp only [Shares.triple, Panel.Solitary.portion, e1, e2]
  have c1 : oneW (metricWeight X) (ctF₁ 4) = -2 * ((seShellSlope (lineOne X) X.m : ℝ) : ℂ) := by
    rw [s1]; ring
  have c2 : oneW (metricWeight X) (ctS₁ 4) = 2 * ((seShellVal (lineOne X) X.m : ℝ) : ℂ) := by
    rw [s2]; ring
  refine ⟨trivial, ?_, ?_⟩
  · rw [c1, loopUnit]
    push_cast
    field_simp
    ring
  · rw [c2, loopUnit]
    push_cast
    field_simp
    ring

end QED.FourLoop.SetThree

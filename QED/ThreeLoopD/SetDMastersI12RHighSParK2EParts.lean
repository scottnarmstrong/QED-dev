/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSParK2Val
import QED.Polylog.ExtraIntegrals
import QED.Polylog.HPLLowWeight

/-!
# Set (d), master `I₁₂`: the paired endpoint terms in the elementary part of `K₂`

In `QED/ThreeLoopD/SetDMastersI12RHighSParK2I.lean`, the elementary part contains a
bounded pair `σ/t - qλ/t²` with `t = 1 - σ²` and `q = ξ² - 1`.
Integration by parts reduces its integral to the elementary kernel and the first
subtracted-logarithm moment.
-/

public section

open Real Set Filter Topology MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

open HPL HPL.Letter ParamHPL

/-- The paired endpoint terms of the elementary kernel of `K₂`. -/
@[expose] noncomputable def i12HSQK2Sing (ξ σ : ℝ) : ℝ :=
  σ / (1 - σ ^ 2) - (ξ ^ 2 - 1) * i12HSQK2lam ξ σ / (1 - σ ^ 2) ^ 2

/-- Integrability of the rational kernel in the original coordinates. -/
theorem integrableOn_i12HSQK2Inv {ξ : ℝ} (hξ : 1 < ξ) :
    IntegrableOn (fun σ : ℝ => 1 / (ξ ^ 2 - σ ^ 2)) (Ioo 0 1) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro σ hσ
  have hn : ξ ^ 2 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

/-- The integral of the rational kernel in the original coordinates. -/
theorem integral_i12HSQK2Inv {ξ : ℝ} (hξ : 1 < ξ) :
    (∫ σ in Ioo (0 : ℝ) 1, 1 / (ξ ^ 2 - σ ^ 2)) = i12HSQKA ξ⁻¹ / ξ := by
  have hξ₀ : 0 < ξ := by linarith
  have hx : ξ⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hξ₀, inv_lt_one_of_one_lt₀ hξ⟩
  have he : ∀ σ : ℝ, 1 / (ξ ^ 2 - σ ^ 2) = ξ⁻¹ ^ 2 * (1 / (1 - (ξ⁻¹ * σ) ^ 2)) := by
    intro σ
    rw [show 1 - (ξ⁻¹ * σ) ^ 2 = ξ⁻¹ ^ 2 * (ξ ^ 2 - σ ^ 2) by
      field_simp [hξ₀.ne']]
    have hpow : ξ⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hξ₀.ne')
    rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
  simp_rw [he]
  rw [integral_const_mul, i12HSQK2_rescale hx (fun y => 1 / (1 - y ^ 2)),
    i12HSQK2_constant_interval hx]
  simp only [div_eq_mul_inv, inv_inv]
  field_simp [hξ₀.ne']

/-- Integrability of the subtracted-logarithm moment with kernel `1 / (1 - σ²)`. -/
theorem integrableOn_i12HSQK2LamDiv {ξ : ℝ} (hξ : 1 < ξ) :
    IntegrableOn (fun σ : ℝ => i12HSQK2lam ξ σ / (1 - σ ^ 2)) (Ioo 0 1) := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  refine integrableOn_Ioo_of_abs_le_logs zero_le_one (inv_nonneg.mpr hq.le) 0
    ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo) (fun σ hσ => ?_)
  · have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
    have hu : ξ ^ 2 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
    unfold i12HSQK2lam
    fun_prop (disch := assumption)
  · have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
    obtain ⟨_, _, _, _, _, _, _, hl, hle, _⟩ := i12HSQK2_facts hξ hσ
    rw [pow_zero, mul_one, abs_of_nonneg (div_nonneg hl ht.le), div_le_iff₀ ht, inv_mul_eq_div]
    exact hle

/-- The first subtracted-logarithm moment. -/
theorem integral_i12HSQK2LamDiv {ξ : ℝ} (hξ : 1 < ξ) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2lam ξ σ / (1 - σ ^ 2)) = i12HSQKA ξ⁻¹ ^ 2 := by
  have hξ₀ : 0 < ξ := by linarith
  have hx : ξ⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hξ₀, inv_lt_one_of_one_lt₀ hξ⟩
  have h := i12HSQK2Moment_eq_hpl hx 1 0 0
  have he : i12HSQK2Moment ξ⁻¹ 1 0 0 =
      ∫ σ in Ioo (0 : ℝ) 1, i12HSQK2lam ξ σ / (1 - σ ^ 2) := by
    unfold i12HSQK2Moment
    apply setIntegral_congr_fun measurableSet_Ioo
    intro σ hσ
    dsimp only
    rw [i12HSQK2Log_inv hξ hσ]
    simp only [zero_mul, add_zero, mul_one]
  rw [he] at h
  rw [h]
  simp only [i12HSQK2MomentWords, zero_mul, add_zero, neg_zero, zero_div, sub_zero, prepend_cons,
    prepend_nil, hplSum_append, hplSum_cons, hplSum_nil, hpl_one_one hx, hpl_negOne_negOne hx]
  have hmix := hpl_mul_hpl [one] [negOne] hx
  change hpl [one] ξ⁻¹ * hpl [negOne] ξ⁻¹ =
    hpl [one, negOne] ξ⁻¹ + (hpl [negOne, one] ξ⁻¹ + 0) at hmix
  rw [hpl_one hx, hpl_negOne hx] at hmix
  rw [i12HSQKA]
  nlinarith only [hmix]

/-- Integrability of the paired endpoint terms on the unit interval. -/
theorem integrableOn_i12HSQK2Sing {ξ : ℝ} (hξ : 1 < ξ) :
    IntegrableOn (i12HSQK2Sing ξ) (Ioo 0 1) := by
  have hq : 0 < ξ ^ 2 - 1 := by nlinarith
  refine integrableOn_Ioo_of_abs_le_logs zero_le_one (show 0 ≤ 1 + (ξ ^ 2 - 1)⁻¹ by positivity) 0
    ((continuousOn_of_forall_continuousAt fun σ hσ => ?_).aestronglyMeasurable
      measurableSet_Ioo) (fun σ hσ => ?_)
  · have ht : 1 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
    have hu : ξ ^ 2 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
    have ht2 := pow_ne_zero 2 ht
    unfold i12HSQK2Sing i12HSQK2lam
    fun_prop (disch := assumption)
  · set q := ξ ^ 2 - 1
    set t := 1 - σ ^ 2
    set u := ξ ^ 2 - σ ^ 2
    have ht : 0 < t := by dsimp [t]; nlinarith [hσ.1, hσ.2]
    have eku : u = q + t := by dsimp [u, q, t]; ring
    have hu : 0 < u := by linarith
    have hσp : 0 < 1 + σ := by linarith [hσ.1]
    obtain ⟨_, _, _, _, _, _, _, _, hupper, hlower⟩ := i12HSQK2_facts hξ hσ
    have he : i12HSQK2Sing ξ σ = -(1 / (1 + σ)) + q * (t / q - i12HSQK2lam ξ σ) / t ^ 2 := by
      change σ / t - q * i12HSQK2lam ξ σ / t ^ 2 = _
      have ht' : t = (1 - σ) * (1 + σ) := by dsimp [t]; ring
      rw [ht']
      have hm := (sub_pos.mpr hσ.2).ne'
      field_simp [hσp.ne', hq.ne', hm]
      ring
    rw [he, pow_zero, mul_one]
    refine (abs_add_le _ _).trans ?_
    have hdiff : 0 ≤ t / q - i12HSQK2lam ξ σ := sub_nonneg.mpr hupper
    rw [abs_neg, abs_of_nonneg (one_div_nonneg.mpr hσp.le),
      abs_of_nonneg (show 0 ≤ q * (t / q - i12HSQK2lam ξ σ) / t ^ 2 by positivity)]
    apply add_le_add
    · exact (div_le_one hσp).2 (by linarith [hσ.1])
    · calc
        _ ≤ q * (t / q - t / u) / t ^ 2 := by gcongr
        _ = u⁻¹ := by rw [eku]; field_simp [hq.ne', ht.ne', show q + t ≠ 0 by positivity]; ring
        _ ≤ q⁻¹ := inv_anti₀ hq (by linarith)

private noncomputable def i12HSQK2SingBoundary (ξ σ : ℝ) : ℝ :=
  -((ξ ^ 2 - 1) / 2) * (σ * (i12HSQK2lam ξ σ / (1 - σ ^ 2)))

private theorem tendsto_i12HSQK2SingBoundary_zero {ξ : ℝ} (hξ : 1 < ξ) :
    Tendsto (i12HSQK2SingBoundary ξ) (𝓝[>] 0) (𝓝 0) := by
  have hu : ξ ^ 2 - (0 : ℝ) ^ 2 ≠ 0 := by nlinarith
  have ht : 1 - (0 : ℝ) ^ 2 ≠ 0 := by norm_num
  have h : ContinuousAt (i12HSQK2SingBoundary ξ) 0 := by
    unfold i12HSQK2SingBoundary i12HSQK2lam
    fun_prop (disch := assumption)
  have he : i12HSQK2SingBoundary ξ 0 = 0 := by
    simp only [i12HSQK2SingBoundary, zero_mul, mul_zero]
  simpa only [he] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private theorem tendsto_i12HSQK2SingBoundary_one {ξ : ℝ} (hξ : 1 < ξ) :
    Tendsto (i12HSQK2SingBoundary ξ) (𝓝[<] 1) (𝓝 (-(1 / 2))) := by
  let q := ξ ^ 2 - 1
  have hq : 0 < q := by dsimp [q]; nlinarith
  let f : ℝ → ℝ := fun σ => (1 - σ ^ 2) / q
  have hf : Tendsto f (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt f 1 := by dsimp [f]; fun_prop
      simpa [f] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
      exact div_pos (by nlinarith [hσ.1, hσ.2]) hq
  have h := ((tendsto_log_one_add_div_zero.comp hf).const_mul (-(1 / 2 : ℝ))).mul
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with σ hσ
  have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hu : 0 < ξ ^ 2 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
  have he : 1 + f σ = (ξ ^ 2 - σ ^ 2) / q := by
    dsimp [f]
    field_simp [hq.ne']
    dsimp [q]
    ring
  simp only [Function.comp_apply, id_eq]
  rw [he, log_div hu.ne' hq.ne']
  unfold i12HSQK2SingBoundary i12HSQK2lam
  dsimp [f, q]
  field_simp [ht.ne', hq.ne']

/-- The paired endpoint terms have an elementary integral and a log-square correction. -/
theorem integral_i12HSQK2Sing {ξ : ℝ} (hξ : 1 < ξ) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSQK2Sing ξ σ) =
      -(1 / 2) - log 2 + ξ * i12HSQKA ξ⁻¹ -
        (ξ ^ 2 - 1) / 2 * i12HSQKA ξ⁻¹ ^ 2 := by
  let f : ℝ → ℝ := fun σ => σ / (1 + σ)
  let g : ℝ → ℝ := fun σ => σ ^ 2 / (ξ ^ 2 - σ ^ 2)
  let j : ℝ → ℝ := fun σ => -((ξ ^ 2 - 1) / 2) * (i12HSQK2lam ξ σ / (1 - σ ^ 2))
  have hfi : IntervalIntegrable f volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro σ hσ
    have hh : 1 + σ ≠ 0 := by linarith [hσ.1]
    exact ContinuousAt.continuousWithinAt (by dsimp [f]; fun_prop (disch := assumption))
  have hgi : IntegrableOn g (Ioo 0 1) := by
    have h : ContinuousOn g (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      intro σ hσ
      have hh : ξ ^ 2 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
      exact ContinuousAt.continuousWithinAt (by dsimp [g]; fun_prop (disch := assumption))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h.intervalIntegrable
  have hf' := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hfi
  have hji : IntegrableOn j (Ioo 0 1) := (integrableOn_i12HSQK2LamDiv hξ).const_mul _
  have hf : (∫ σ in Ioo (0 : ℝ) 1, f σ) = 1 - log 2 := by
    have hd : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => y - log (1 + y)) (f σ) σ := by
      intro σ hσ
      rw [uIcc_of_le zero_le_one] at hσ
      have hs : 1 + σ ≠ 0 := by linarith [hσ.1]
      refine ((hasDerivAt_id σ).sub (((hasDerivAt_id σ).const_add 1).log hs)).congr_deriv ?_
      dsimp [f]
      field_simp [hs]
      ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hfi]
    norm_num
  have hg : (∫ σ in Ioo (0 : ℝ) 1, g σ) = ξ * i12HSQKA ξ⁻¹ - 1 := by
    have hEq : ∀ σ ∈ Ioo (0 : ℝ) 1, g σ = ξ ^ 2 * (1 / (ξ ^ 2 - σ ^ 2)) - 1 := by
      intro σ hσ
      have hh : ξ ^ 2 - σ ^ 2 ≠ 0 := by nlinarith [hσ.1, hσ.2]
      dsimp [g]
      field_simp [hh]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hEq,
      integral_sub ((integrableOn_i12HSQK2Inv hξ).const_mul _) (integrableOn_const (by simp)),
      integral_const_mul, integral_i12HSQK2Inv hξ]
    simp only [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
    have hn : ξ ≠ 0 := by linarith
    field_simp [hn]
  have hj : (∫ σ in Ioo (0 : ℝ) 1, j σ) = -((ξ ^ 2 - 1) / 2) * i12HSQKA ξ⁻¹ ^ 2 := by
    simp only [j, integral_const_mul, integral_i12HSQK2LamDiv hξ]
  let k := fun σ => f σ + g σ + j σ
  have hki : IntegrableOn k (Ioo 0 1) := (hf'.add hgi).add hji
  have hd : ∀ σ ∈ Ioo (0 : ℝ) 1, HasDerivAt (i12HSQK2SingBoundary ξ)
      (i12HSQK2Sing ξ σ - k σ) σ := by
    intro σ hσ
    have ht : 0 < 1 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
    have hu : 0 < ξ ^ 2 - σ ^ 2 := by nlinarith [hσ.1, hσ.2]
    have hs : 1 + σ ≠ 0 := by linarith [hσ.1]
    have dt := (hasDerivAt_pow 2 σ).const_sub 1
    have dl := ((((hasDerivAt_pow 2 σ).const_sub (ξ ^ 2)).log hu.ne').sub_const
      (log (ξ ^ 2 - 1)))
    refine (((hasDerivAt_id σ).mul (dl.div dt ht.ne')).const_mul
      (-((ξ ^ 2 - 1) / 2))).congr_deriv ?_
    dsimp [k, f, g, j, i12HSQK2Sing, i12HSQK2lam]
    norm_num
    field_simp [ht.ne', hu.ne', hs]
    ring
  have h := setIntegral_Ioo_eq_add_of_eq_add_deriv
    (f := i12HSQK2Sing ξ) (k := k) zero_lt_one (fun _ _ => by ring) hki hd
    ((integrableOn_i12HSQK2Sing hξ).sub hki)
    (tendsto_i12HSQK2SingBoundary_zero hξ) (tendsto_i12HSQK2SingBoundary_one hξ)
  rw [h]
  dsimp [k]
  rw [integral_add (by exact hf'.add hgi) hji, integral_add hf' hgi, hf, hg, hj]
  ring

end QED.ThreeLoopD

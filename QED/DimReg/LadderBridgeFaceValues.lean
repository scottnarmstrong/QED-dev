/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeFaces
public import QED.DimReg.LadderBridgeCounterterm
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-!
# Continuation and combination of the ladder face values

The Gamma quotients of \`QED/DimReg/LadderBridgeFaces.lean\` are
meromorphic in the auxiliary line parameter. At zero line parameter
the UV value combines with the on-shell one-loop counterterm from
\`QED/DimReg/LadderBridgeCounterterm.lean\`; the outer- and inner-soft
simple poles are then opposite.
-/

public section

open Complex Filter Topology Set

namespace QED.DimReg.LadderBridge

private theorem ladderMeromorphic_Gamma {f : ℂ → ℂ} {l : ℂ} (h : AnalyticAt ℂ f l) :
    MeromorphicAt (fun l => Gamma (f l)) l := (Meromorphic.Gamma _).comp_analyticAt h

private theorem ladderMeromorphic_beta {f g : ℂ → ℂ} {l : ℂ}
    (hf : AnalyticAt ℂ f l) (hg : AnalyticAt ℂ g l) :
    MeromorphicAt (fun l => ladderBeta (f l) (g l)) l :=
  ((ladderMeromorphic_Gamma hf).fun_mul (ladderMeromorphic_Gamma hg)).fun_div
    (ladderMeromorphic_Gamma (hf.add hg))

theorem meromorphicAt_ladderUVFaceValue (d l : ℂ) :
    MeromorphicAt (ladderUVFaceValue d) l := by
  unfold ladderUVFaceValue
  dsimp only
  apply MeromorphicAt.fun_mul
  · exact (((ladderMeromorphic_Gamma (by fun_prop)).fun_mul (MeromorphicAt.const _ _))).fun_div
      (MeromorphicAt.const _ _)
  · apply MeromorphicAt.fun_mul
    · exact ladderMeromorphic_beta (by fun_prop) (by fun_prop)
    · apply MeromorphicAt.fun_mul
      · exact (ladderMeromorphic_beta (by fun_prop) (by fun_prop)).fun_add
          ((MeromorphicAt.const _ _).fun_mul (ladderMeromorphic_beta (by fun_prop) (by fun_prop)))
      · exact ladderMeromorphic_beta (by fun_prop) (by fun_prop)

theorem meromorphicAt_ladderOuterFaceValue (d l : ℂ) :
    MeromorphicAt (ladderOuterFaceValue d) l := by
  unfold ladderOuterFaceValue
  dsimp only
  apply MeromorphicAt.fun_mul
  · exact (ladderMeromorphic_Gamma (by fun_prop)).fun_neg
  · apply MeromorphicAt.fun_mul
    · exact (ladderMeromorphic_beta (by fun_prop) (by fun_prop)).fun_add
        ((MeromorphicAt.const _ _).fun_mul (ladderMeromorphic_beta (by fun_prop) (by fun_prop)))
    · exact (ladderMeromorphic_beta (by fun_prop) (by fun_prop)).fun_mul
        (ladderMeromorphic_beta (by fun_prop) (by fun_prop))

private theorem ladderGamma_near_zero_ne {z : ℂ} (hz : z ≠ 0) (hr : -1 < z.re) :
    Gamma z ≠ 0 := by
  refine Gamma_ne_zero fun n hn => ?_
  cases n with
  | zero => exact hz (by simpa using hn)
  | succ n =>
    have h := congrArg re hn
    simp only [neg_re, Nat.cast_succ, add_re, natCast_re, one_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem ladderBeta_one {z : ℂ} (hz : z ≠ 0) (hg : Gamma z ≠ 0) :
    ladderBeta z 1 = 1 / z := by
  rw [ladderBeta, Gamma_one, Gamma_add_one _ hz]
  field_simp

private theorem ladderBeta_two {z : ℂ} (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) (hg : Gamma z ≠ 0) :
    ladderBeta z 2 = 1 / (z * (z + 1)) := by
  have h2 : Gamma (2 : ℂ) = 1 := by
    simp
  rw [ladderBeta, h2, show (z + 2) = (z + 1) + 1 by ring,
    Gamma_add_one _ hz1, Gamma_add_one _ hz]
  field_simp

private theorem ladderBeta_four {z : ℂ} (hz : z ≠ 0) (hz1 : z + 1 ≠ 0)
    (hz2 : z + 2 ≠ 0) (hz3 : z + 3 ≠ 0) (hg : Gamma z ≠ 0) :
    ladderBeta z 4 = 6 / (z * (z + 1) * (z + 2) * (z + 3)) := by
  have h4 : Gamma (4 : ℂ) = 6 := by
    convert Gamma_nat_eq_factorial 3 using 1 <;> norm_num [Nat.factorial]
  rw [ladderBeta, h4, show z + 4 = (z + 3) + 1 by ring, Gamma_add_one _ hz3,
    show z + 3 = (z + 2) + 1 by ring, Gamma_add_one _ hz2,
    show z + 2 = (z + 1) + 1 by ring, Gamma_add_one _ hz1, Gamma_add_one _ hz]
  field_simp

/-- The factor left by the two one-loop endpoint integrals. -/
@[expose] noncomputable def ladderV (d : ℂ) : ℂ :=
  1 / (1 - 2 * ladderEpsilon d) - 1 / 2

private theorem ladderV_as_beta {d : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100) :
    ladderBeta (1 - 2 * ladderEpsilon d) 2 +
      ladderEpsilon d * ladderBeta (2 - 2 * ladderEpsilon d) 1 = ladderV d := by
  let e := ladderEpsilon d
  have he := (abs_re_le_norm e).trans hd
  have h1 : 0 < (1 - 2 * e).re := by
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).2]
  have h2 : 0 < (2 - 2 * e).re := by
    simp only [sub_re, re_ofNat, mul_re, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).2]
  have hz1 := ne_zero_of_re_pos h1
  have hz2 := ne_zero_of_re_pos h2
  rw [ladderBeta_two hz1 (by convert hz2 using 1; ring) (Gamma_ne_zero_of_re_pos h1),
    ladderBeta_one hz2 (Gamma_ne_zero_of_re_pos h2), ladderV]
  change 1 / ((1 - 2 * e) * (1 - 2 * e + 1)) + e * (1 / (2 - 2 * e)) =
    1 / (1 - 2 * e) - 1 / 2
  rw [show 1 - 2 * e + 1 = 2 - 2 * e by ring]
  have hunit : 1 - e ≠ 0 := by
    intro h
    apply hz2
    linear_combination 2 * h
  field_simp [hz1, hz2, hunit]
  ring

/-- The UV subtraction at zero line parameter. -/
theorem ladderUVFaceValue_zero {d : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100) :
    ladderUVFaceValue d 0 =
      Gamma (1 + ladderEpsilon d) * Gamma (ladderEpsilon d) *
        (1 - ladderEpsilon d) / 4 * ladderV d := by
  let e := ladderEpsilon d
  have he := (abs_re_le_norm e).trans hd
  have ha : 0 < (1 + 2 * e).re := by
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).1]
  have hb : 0 < (2 - 2 * e).re := by
    simp only [sub_re, re_ofNat, mul_re, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).2]
  have hg := Gamma_ne_zero_of_re_pos ha
  have h := ne_zero_of_re_pos hb
  unfold ladderUVFaceValue
  simp only [mul_zero, sub_zero, add_zero]
  rw [ladderV_as_beta hd, ladderBeta_one h (Gamma_ne_zero_of_re_pos hb), ladderBeta,
    show 1 + e + e = 1 + 2 * e by ring]
  change Gamma (1 + 2 * e) * (1 - e) ^ 2 / 2 *
    (1 / (2 - 2 * e) * (ladderV d * (Gamma (1 + e) * Gamma e / Gamma (1 + 2 * e)))) = _
  field_simp
  ring

/-- The outer-soft subtraction at zero line parameter. -/
theorem ladderOuterFaceValue_zero {d : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (he0 : ladderEpsilon d ≠ 0) :
    ladderOuterFaceValue d 0 =
      Gamma (1 + ladderEpsilon d) ^ 2 * ladderV d *
        (6 / (2 * ladderEpsilon d * (1 - 2 * ladderEpsilon d) *
          (2 - 2 * ladderEpsilon d) * (3 - 2 * ladderEpsilon d))) := by
  let e := ladderEpsilon d
  have he := (abs_re_le_norm e).trans hd
  have h0 : -2 * e ≠ 0 := mul_ne_zero (by norm_num) he0
  have h1 (j : ℕ) (hj : 0 < j) : 0 < ((j : ℂ) - 2 * e).re := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simp only [sub_re, natCast_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).2]
  have h1' : -2 * e + 1 ≠ 0 := by convert ne_zero_of_re_pos (h1 1 (by decide)) using 1; ring
  have h2' : -2 * e + 2 ≠ 0 := by convert ne_zero_of_re_pos (h1 2 (by decide)) using 1; ring
  have h3' : -2 * e + 3 ≠ 0 := by convert ne_zero_of_re_pos (h1 3 (by decide)) using 1; ring
  have hg : Gamma (-2 * e) ≠ 0 := by
    apply ladderGamma_near_zero_ne h0
    simp only [mul_re, neg_re, re_ofNat, neg_im, im_ofNat, neg_zero, zero_mul, sub_zero]
    linarith [(abs_le.mp he).2]
  have hh : Gamma (2 + 2 * e) ≠ 0 := by
    apply Gamma_ne_zero_of_re_pos
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).1]
  unfold ladderOuterFaceValue
  simp only [mul_zero, sub_zero, add_zero]
  rw [ladderV_as_beta hd, ladderBeta_four h0 h1' h2' h3' hg, ladderBeta,
    show 1 + e + (1 + e) = 2 + 2 * e by ring]
  change -Gamma (2 + 2 * e) *
      (ladderV d * (6 / (-2 * e * (-2 * e + 1) * (-2 * e + 2) * (-2 * e + 3)) *
        (Gamma (1 + e) * Gamma (1 + e) / Gamma (2 + 2 * e)))) =
    Gamma (1 + e)^2 * ladderV d * (6 / (2 * e * (1 - 2 * e) * (2 - 2 * e) * (3 - 2 * e)))
  rw [show -2 * e + 1 = 1 - 2 * e by ring, show -2 * e + 2 = 2 - 2 * e by ring,
    show -2 * e + 3 = 3 - 2 * e by ring]
  have h1'' : 1 - 2 * e ≠ 0 := by convert h1' using 1; ring
  have h2'' : 2 - 2 * e ≠ 0 := by convert h2' using 1; ring
  have h3'' : 3 - 2 * e ≠ 0 := by convert h3' using 1; ring
  have hunit : 1 - e ≠ 0 := by
    intro h
    apply h2''
    linear_combination 2 * h
  have he' : e ≠ 0 := he0
  generalize Gamma (2 + 2 * e) = g at hh ⊢
  field_simp [h1'', h2'', h3'', hh, he', hunit]

/-- Product measure on the two bounded hierarchy variables. -/
@[expose] noncomputable def ladderSquareMeasure : MeasureTheory.Measure (ℝ × ℝ) :=
  (MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)).prod
    (MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1))

open MeasureTheory

private theorem abs_log_le_cpow_weight {x a : ℝ} (hx : x ∈ Ioc 0 1) (ha : 0 < a) :
    |Real.log x| ≤ x ^ (-a) / a := by
  have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx.1 (-a))
  rw [Real.log_rpow hx.1] at hh
  rw [abs_of_nonpos (Real.log_nonpos hx.1.le hx.2), le_div_iff₀ ha]
  linarith

private theorem ladderCpowLog_integrable {z : ℂ} (hz : 0 < z.re) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (z - 1) * (Real.log x : ℂ)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  let a := z.re / 2
  have ha : 0 < a := half_pos hz
  have hM : IntegrableOn (fun x : ℝ => x ^ (a - 1) * a⁻¹) (Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1).mul_const _
  refine hM.mono' (((measurable_ofReal.pow_const _).mul
    (measurable_ofReal.comp Real.measurable_log)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_real, Real.norm_eq_abs]
  calc
    _ ≤ x ^ ((z - 1).re) * (x ^ (-a) / a) :=
      mul_le_mul_of_nonneg_left (abs_log_le_cpow_weight hx ha) (Real.rpow_nonneg hx.1.le _)
    _ = _ := by
      rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hx.1, sub_re, one_re,
        show z.re - 1 + -a = a - 1 by unfold a; ring]

private theorem ladderCpowLog_integral {z : ℂ} (hz : 0 < z.re) :
    ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (z - 1) * (Real.log x : ℂ) = -1 / z ^ 2 := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ z * (Real.log x : ℂ) / z - (x : ℂ) ^ z / z ^ 2
  have hz0 := ne_zero_of_re_pos hz
  have hder : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt f ((x : ℂ) ^ (z - 1) * (Real.log x : ℂ)) x := by
    intro x hx
    have hc := hasDerivAt_ofReal_cpow_const hx.1.ne' hz0
    have hl := (Real.hasDerivAt_log hx.1.ne').ofReal_comp
    apply (((hc.mul hl).div_const z).sub (hc.div_const (z ^ 2))).congr_deriv
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
    rw [cpow_sub _ _ hx0, cpow_one]
    push_cast
    field_simp
    ring
  have hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => (x : ℂ) ^ z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℂ => w ^ z) (ofReal 0) := by
        simpa only [ofReal_zero] using
          continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl (by simp)) hz
      have h : ContinuousAt (fun x : ℝ => (x : ℂ) ^ z) 0 :=
        hc.comp (continuous_ofReal.continuousAt (x := 0))
      have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [ofReal_zero, zero_cpow hz0] using ht
    have hlog : Tendsto (fun x : ℝ => (x : ℂ) ^ z * (Real.log x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have ht : Tendsto (fun x : ℝ => ‖Real.log x * x ^ z.re‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [norm_zero] using (tendsto_log_mul_rpow_nhdsGT_zero hz).norm
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      ring
    have ht := (hlog.div_const z).sub (hpow.div_const (z ^ 2))
    simpa only [zero_div, sub_zero, Pi.sub_def, f] using ht
  have hone : Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (-1 / z ^ 2)) := by
    have hc : ContinuousAt (fun w : ℂ => w ^ z) (ofReal 1) := by
      rw [ofReal_one]
      exact continuousAt_cpow_const_of_re_pos (Or.inl (by norm_num)) hz
    have hp : ContinuousAt (fun x : ℝ => (x : ℂ) ^ z) 1 :=
      hc.comp (continuous_ofReal.continuousAt (x := 1))
    have hl : ContinuousAt (fun x : ℝ => (Real.log x : ℂ)) 1 :=
      continuous_ofReal.continuousAt.comp (Real.continuousAt_log one_ne_zero)
    have h := (((hp.mul hl).div_const z).sub (hp.div_const (z ^ 2))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    change Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) at h
    simpa only [f, ofReal_one, one_cpow, Real.log_one, ofReal_zero, mul_zero,
      zero_div, zero_sub, neg_div] using h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hder (ladderCpowLog_integrable hz) hzero hone

private noncomputable def ladderOneLoopWeight (d : ℂ) (x : ℝ) : ℂ :=
  ladderBetaKernel (1 - 2 * ladderEpsilon d) 2 x +
    ladderEpsilon d * ladderBetaKernel (2 - 2 * ladderEpsilon d) 1 x

private theorem ladderOneLoopBeta_integrable {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (ladderBetaKernel a b) (Ioo (0 : ℝ) 1) :=
  (betaIntegral_convergent ha hb).1.mono_set Ioo_subset_Ioc_self

private theorem ladderOneLoopBeta_integral {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ t in Ioo (0 : ℝ) 1, ladderBetaKernel a b t = ladderBeta a b := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact betaIntegral_eq_Gamma_mul_div a b ha hb

private theorem ladderOneLoopWeight_eq (d : ℂ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ladderOneLoopWeight d x = (x : ℂ) ^ (-2 * ladderEpsilon d) *
      (1 - (x : ℂ) + ladderEpsilon d * x) := by
  unfold ladderOneLoopWeight ladderBetaKernel
  have h1 : (1 - 2 * ladderEpsilon d - 1 : ℂ) = -2 * ladderEpsilon d := by ring
  have h2 : (2 - 2 * ladderEpsilon d - 1 : ℂ) = -2 * ladderEpsilon d + 1 := by ring
  rw [h1, h2, cpow_add _ _ (ofReal_ne_zero.mpr hx.1.ne')]
  norm_num [cpow_one, cpow_zero]
  ring

private theorem ladderOneLoopWeight_integral {d : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100) :
    IntegrableOn (ladderOneLoopWeight d) (Ioo (0 : ℝ) 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, ladderOneLoopWeight d x) = ladderV d := by
  let e := ladderEpsilon d
  have he := (abs_re_le_norm e).trans hd
  have h1 : 0 < (1 - 2 * e).re := by
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).2]
  have h2 : 0 < (2 - 2 * e).re := by
    simp only [sub_re, re_ofNat, mul_re, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).2]
  have ha := ladderOneLoopBeta_integrable h1 (b := 2) (by norm_num)
  have hb := ladderOneLoopBeta_integrable h2 (b := 1) (by norm_num)
  refine ⟨ha.add (hb.const_mul e), ?_⟩
  change (∫ x in Ioo (0 : ℝ) 1, ladderBetaKernel (1 - 2 * e) 2 x +
    e * ladderBetaKernel (2 - 2 * e) 1 x) = _
  rw [integral_add ha (hb.const_mul e), integral_const_mul,
    ladderOneLoopBeta_integral h1 (by norm_num), ladderOneLoopBeta_integral h2 (by norm_num)]
  exact ladderV_as_beta hd

/-- The finite density has the elementary \(\log Y\) moment used in the explicit part. -/
theorem ladderFiniteUV_integral {d : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100) :
    Integrable (fun p : ℝ × ℝ => ladderFiniteUV d p.1 p.2) ladderSquareMeasure ∧
      (∫ p : ℝ × ℝ, ladderFiniteUV d p.1 p.2 ∂ladderSquareMeasure) =
        -(Gamma (1 + ladderEpsilon d) ^ 2 * ladderV d / (2 - 2 * ladderEpsilon d) ^ 2) := by
  let e := ladderEpsilon d
  have he := (abs_re_le_norm e).trans hd
  have hz : 0 < (2 - 2 * e).re := by
    simp only [sub_re, re_ofNat, mul_re, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).2]
  let f : ℝ → ℂ := fun Y => (Y : ℂ) ^ (2 - 2 * e - 1) * (Real.log Y : ℂ)
  obtain ⟨hx,hv⟩ := ladderOneLoopWeight_integral hd
  have hy : IntegrableOn f (Ioo 0 1) := (ladderCpowLog_integrable hz).1.mono_set Ioo_subset_Ioc_self
  have hY := ladderCpowLog_integral hz
  have hpoint : (fun p : ℝ × ℝ => ladderFiniteUV d p.1 p.2) =ᵐ[ladderSquareMeasure]
      fun p => Gamma (1 + e) ^ 2 * (f p.1 * ladderOneLoopWeight d p.2) := by
    rw [ladderSquareMeasure, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [ladderOneLoopWeight_eq d (show p.2 ∈ Ioo 0 1 from hp.2)]
    unfold ladderFiniteUV f
    dsimp only
    rw [show 2 - 2 * e - 1 = 1 - 2 * ladderEpsilon d by unfold e; ring]
    ring
  refine ⟨((hy.mul_prod hx).const_mul _).congr hpoint.symm, ?_⟩
  rw [integral_congr_ae hpoint, integral_const_mul, ladderSquareMeasure,
    integral_prod_mul f (ladderOneLoopWeight d), hv]
  change Gamma (1 + e) ^ 2 * ((∫ Y in Ioo (0 : ℝ) 1, f Y) * ladderV d) = _
  rw [hY]
  ring

/-- UV cancellation and the sum of the two soft values, in the physical normalization. -/
theorem ladderFaceValues_combined {d : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (h4 : d ≠ 4) :
    (4 * Real.pi : ℂ) ^ (4 - d) *
      (ladderUVFaceValue d 0 + ladderOuterFaceValue d 0 +
        (∫ p : ℝ × ℝ, ladderFiniteUV d p.1 p.2 ∂ladderSquareMeasure)) +
      delta1DR d * OneLoopBridge.pauliDRFamily d = ladderExplicitPart d := by
  let e := ladderEpsilon d
  let M := (4 * Real.pi : ℂ) ^ e
  have he : |e.re| ≤ 1 / 100 := (abs_re_le_norm e).trans hd
  have hed : e.re = 2 - d.re / 2 := by simp [e, ladderEpsilon, div_ofNat_re]
  have h3 : 3 < d.re := by linarith [(abs_le.mp he).2]
  have he0 : e ≠ 0 := by
    intro heq
    apply h4
    unfold e ladderEpsilon at heq
    linear_combination -2 * heq
  have hden (j : ℕ) (hj : 0 < j) : (j : ℂ) - 2 * e ≠ 0 := by
    apply ne_zero_of_re_pos
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    simp only [sub_re, natCast_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp he).2]
  have hd1 : 1 - 2 * e ≠ 0 := by exact_mod_cast hden 1 (by decide)
  have hd2 : 2 - 2 * e ≠ 0 := by exact_mod_cast hden 2 (by decide)
  have hd3 : 3 - 2 * e ≠ 0 := by exact_mod_cast hden 3 (by decide)
  have hM : (4 * Real.pi : ℂ) ^ (4 - d) = M * M := by
    unfold M
    rw [← cpow_add _ _ (by exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0))]
    congr 1
    unfold e ladderEpsilon
    ring
  have hp : OneLoopBridge.pauliDRFamily d = M * Gamma (1 + e) * ladderV d := by
    rw [← OneLoopBridge.pauliDR_eq_family h3 h4, OneLoopBridge.pauliDR_eq_closed h3]
    unfold M ladderV
    rw [show 2 - d / 2 = e by rfl, show 3 - d / 2 = 1 + e by unfold e ladderEpsilon; ring,
      show 5 - d = 1 + 2 * e by unfold e ladderEpsilon; ring,
      show d - 3 = 1 - 2 * e by unfold e ladderEpsilon; ring]
    change 1 / 2 * _ * (Gamma (1 + e) * ((1 + 2 * e) / (1 - 2 * e))) =
      _ * Gamma (1 + e) * (1 / (1 - 2 * e) - 1 / 2)
    field_simp
    ring
  have hct : delta1DR d = -M * ((3 - 2 * e) / (4 * (1 - 2 * e))) * Gamma e := by
    rw [delta1DR, show d - 1 = 3 - 2 * e by unfold e ladderEpsilon; ring,
      show d - 3 = 1 - 2 * e by unfold e ladderEpsilon; ring]
  rw [ladderUVFaceValue_zero hd, ladderOuterFaceValue_zero hd he0,
    (ladderFiniteUV_integral hd).2, hct, hp, ladderExplicitPart, hM, ladderV]
  change M * M * (Gamma (1 + e) * Gamma e * (1 - e) / 4 * (1 / (1 - 2 * e) - 1 / 2) +
      Gamma (1 + e) ^ 2 * (1 / (1 - 2 * e) - 1 / 2) *
        (6 / (2 * e * (1 - 2 * e) * (2 - 2 * e) * (3 - 2 * e))) -
      Gamma (1 + e) ^ 2 * (1 / (1 - 2 * e) - 1 / 2) / (2 - 2 * e) ^ 2) +
      (-M * ((3 - 2 * e) / (4 * (1 - 2 * e))) * Gamma e) *
        (M * Gamma (1 + e) * (1 / (1 - 2 * e) - 1 / 2)) =
    M * M * Gamma (1 + e)^2 *
      ((1 / (1 - 2 * e) - 1 / 2) *
        ((11 - 12 * e + 4 * e ^ 2) / ((1 - 2 * e) * (2 - 2 * e) * (3 - 2 * e)) -
          1 / (1 - 2 * e) - 1 / 4 - 1 / (2 - 2 * e) ^ 2))
  have hGamma : Gamma e = Gamma (1 + e) / e := by
    rw [add_comm 1 e, Gamma_add_one _ he0, mul_div_cancel_left₀ _ he0]
  rw [hGamma]
  have hunit : 1 - e ≠ 0 := by
    intro h
    apply hd2
    linear_combination 2 * h
  have h13 : 3 - e * 8 + e ^ 2 * 4 ≠ 0 := by
    convert mul_ne_zero hd1 hd3 using 1
    ring
  have hd1' : 1 - e * 2 ≠ 0 := by convert hd1 using 1; ring
  have hd3' : 3 - e * 2 ≠ 0 := by convert hd3 using 1; ring
  field_simp [hd1, hd2, hd3, hd1', hd3', h13, he0, hunit]
  ring

private theorem ladderGammaLine_continuous {f : ℂ → ℂ} (hf : ContinuousAt f 0)
    (hz : f 0 ≠ 0) (hRe : -1 < (f 0).re) :
    ContinuousAt (fun l => Gamma (f l)) 0 := by
  apply (continuousAt_Gamma _ ?_).comp hf
  intro m hm
  cases m with
  | zero => exact hz (by simpa using hm)
  | succ n =>
    have h := congrArg re hm
    simp only [neg_re, Nat.cast_succ, add_re, natCast_re, one_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem ladderBetaLine_continuous {f g : ℂ → ℂ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (hf0 : f 0 ≠ 0) (hg0 : g 0 ≠ 0)
    (hre_f : -1 < (f 0).re) (hre_g : -1 < (g 0).re)
    (hre_sum : 0 < (f 0 + g 0).re) :
    ContinuousAt (fun l => ladderBeta (f l) (g l)) 0 := by
  exact ((ladderGammaLine_continuous hf hf0 hre_f).mul
    (ladderGammaLine_continuous hg hg0 hre_g)).div
    (ladderGammaLine_continuous (hf.add hg) (ne_zero_of_re_pos hre_sum) (by linarith))
    (Gamma_ne_zero_of_re_pos hre_sum)

/-- The UV and outer-soft continuations are regular on the line at \(l=0\) for \(d\ne4\). -/
theorem continuousAt_ladderFaceValues {d : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (he0 : ladderEpsilon d ≠ 0) :
    ContinuousAt (ladderUVFaceValue d) 0 ∧ ContinuousAt (ladderOuterFaceValue d) 0 := by
  have he := (abs_re_le_norm (ladderEpsilon d)).trans hd
  obtain ⟨hl,hh⟩ := abs_le.mp he
  constructor
  · unfold ladderUVFaceValue
    dsimp only
    refine ContinuousAt.mul (ContinuousAt.div_const (ContinuousAt.mul ?_ continuousAt_const) _)
      (ContinuousAt.mul ?_ (ContinuousAt.mul (ContinuousAt.add ?_
        (ContinuousAt.mul continuousAt_const ?_)) ?_))
    all_goals first | apply ladderGammaLine_continuous | apply ladderBetaLine_continuous
    all_goals
      first
      | fun_prop
      | simpa only [add_zero, mul_zero] using he0
      | (apply ne_zero_of_re_pos
         simp [add_re, sub_re, mul_re]
         linarith)
      | (simp [add_re, sub_re, mul_re]; try linarith)
  · unfold ladderOuterFaceValue
    dsimp only
    refine ContinuousAt.mul (ContinuousAt.neg ?_) (ContinuousAt.mul
      (ContinuousAt.add ?_ (ContinuousAt.mul continuousAt_const ?_)) (ContinuousAt.mul ?_ ?_))
    all_goals first | apply ladderGammaLine_continuous | apply ladderBetaLine_continuous
    all_goals
      first
      | fun_prop
      | simpa only [add_zero, mul_zero] using mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) he0
      | (apply ne_zero_of_re_pos
         simp [add_re, sub_re, mul_re]
         linarith)
      | (simp [add_re, sub_re, mul_re]; try linarith)

end QED.DimReg.LadderBridge

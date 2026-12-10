/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeRadialIdentity
public import QED.DimReg.LadderBridgeFaceValues
public import QED.DimReg.LadderBridgeFour
public import QED.TwoLoop.UnitLS
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# The dimensionally regularized ladder bridge

The continued rainbow labels equal the subtracted radial integral plus
the UV and outer-soft face values on their common convergence region.
The meromorphic identity theorem extends the equality in the auxiliary
line parameter. At zero line parameter the value of the explicit
subtractions, combined with the on-shell counterterm, tends to \(1/6\).
The remaining integral converges to the model ladder kernel of
\`QED/TwoLoop/UnitLS.lean\`.
-/

public section

open MeasureTheory Set Complex Filter Topology Metric

namespace QED.DimReg.LadderBridge

open QED.DimReg.TwoLoopSESector (Irr halfPlane)
open QED.TwoLoop.Units (ladderKernel ladderUnit_value)
open QED.TwoLoop.UnitLLink (ladderR0 integral_ladderR0)

private theorem ladderEpsilon_four : ladderEpsilon 4 = 0 := by norm_num [ladderEpsilon]

private theorem ladderEpsilon_norm (d : ℂ) : ‖ladderEpsilon d‖ = ‖d - 4‖ / 2 := by
  rw [show ladderEpsilon d = -(d - 4) / 2 by unfold ladderEpsilon; ring, norm_div, norm_neg]
  simp

private theorem ladderEpsilon_ne_zero {d : ℂ} (h : d ≠ 4) : ladderEpsilon d ≠ 0 := by
  intro he
  apply h
  unfold ladderEpsilon at he
  linear_combination -2 * he

private theorem ladderBareValue_eq_radial {d : ℂ} (hd : ‖d - 4‖ < 1 / 10000) (hirr : Irr d) :
    (ladderMonomialsNoPair.map (ladderScalarTerm d)).sum +
      (ladderMonomialsOnePair.map (ladderScalarTerm d)).sum =
      ladderRadialIntegral d 0 + ladderUVFaceValue d 0 + ladderOuterFaceValue d 0 := by
  have hd0 : ‖ladderEpsilon d‖ ≤ 1 / 100 := by rw [ladderEpsilon_norm]; linarith
  have h4 : d ≠ 4 := by exact_mod_cast hirr 4
  let U := ball (0 : ℂ) (1 / 1000)
  let V := U ∩ {l : ℂ | 2 * |d.re - 4| < l.re}
  have hU : IsOpen U := isOpen_ball
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const continuous_re)
  have hc : |d.re - 4| ≤ ‖d - 4‖ := by simpa only [sub_re, re_ofNat] using abs_re_le_norm (d - 4)
  have hne : V.Nonempty := by
    refine ⟨1 / 2000, ?_, ?_⟩
    · norm_num [U, mem_ball, dist_zero_right, norm_div]
    · change 2 * |d.re - 4| < ((1 / 2000 : ℂ)).re
      norm_num [div_ofNat_re]
      linarith
  have hnorm : ∀ l ∈ U, ‖l‖ < 1 / 1000 := fun l hl => by
    simpa only [U, mem_ball, dist_zero_right] using hl
  have hleft : MeromorphicOn (ladderLineValue d) U := by
    intro l hl
    have hh := abs_re_le_norm l
    exact meromorphicOn_ladderLineValue d l (show -1 < l.re by
      linarith [hnorm l hl, neg_abs_le l.re])
  have hr := (differentiableOn_ladderRadialIntegral hd0).analyticOnNhd hU
  have hright : MeromorphicOn
      (fun l => ladderRadialIntegral d l + ladderUVFaceValue d l + ladderOuterFaceValue d l) U :=
    fun l hl => (((hr l hl).meromorphicAt).fun_add (meromorphicAt_ladderUVFaceValue d l)).fun_add
      (meromorphicAt_ladderOuterFaceValue d l)
  have hz : (0 : ℂ) ∈ U := mem_ball_self (by norm_num)
  have heq := QED.DimReg.eventuallyEq_nhdsNE_of_meromorphicOn hleft hright
    (convex_ball _ _).isPreconnected inter_subset_left hV hne
    (fun l hl => ladderLineValue_eq_subtractions hd0 (le_of_lt (hnorm l hl.1)) hl.2) hz
  have ha := ((differentiableOn_ladderRadialIntegral hd0).differentiableAt
    (hU.mem_nhds hz)).continuousAt
  obtain ⟨hb,hc⟩ := continuousAt_ladderFaceValues hd0 (ladderEpsilon_ne_zero h4)
  have ht := ((ha.add hb).add hc).tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  exact tendsto_nhds_unique ((tendsto_ladderLineValue d hirr).congr' heq) ht

/-- The subtracted ladder remainder integrated over the two unit intervals. -/
@[expose] noncomputable def ladderRemainderIntegral (d : ℂ) : ℂ :=
  ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ladderRemainder d Y x

private theorem ladderRemainderIntegral_eq {d : ℂ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100) :
    ladderRemainderIntegral d = (4 * Real.pi : ℂ) ^ (4 - d) *
      (ladderRadialIntegral d 0 -
        ∫ p : ℝ × ℝ, ladderFiniteUV d p.1 p.2 ∂ladderSquareMeasure) := by
  have hr := integrable_ladderRadialRemainder hd (l := 0) (by simp)
  have hh := (ladderFiniteUV_integral hd).1
  rw [ladderRadialMeasure] at hr
  rw [ladderSquareMeasure] at hh
  have her : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
      ladderRadialRemainder d 0 Y x u) = ladderRadialIntegral d 0 := by
    rw [ladderRadialIntegral, ladderRadialMeasure, integral_prod _ hr]
    refine integral_congr_ae ?_
    filter_upwards [hr.prod_right_ae] with Y hY
    exact (integral_prod _ hY).symm
  have heh : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ladderFiniteUV d Y x) =
      (∫ p : ℝ × ℝ, ladderFiniteUV d p.1 p.2 ∂ladderSquareMeasure) := by
    rw [ladderSquareMeasure, integral_prod _ hh]
  have hr' : IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
      ladderRadialRemainder d 0 Y x u) (Ioo (0 : ℝ) 1) := by
    refine hr.integral_prod_left.congr ?_
    filter_upwards [hr.prod_right_ae] with Y hY
    exact integral_prod _ hY
  simp only [ladderRemainderIntegral, ladderRemainder, integral_const_mul]
  congr 1
  calc
    _ = ∫ Y in Ioo (0 : ℝ) 1,
      (∫ x in Ioo (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ), ladderRadialRemainder d 0 Y x u) -
        ∫ x in Ioo (0 : ℝ) 1, ladderFiniteUV d Y x := by
      refine integral_congr_ae ?_
      filter_upwards [hr.prod_right_ae, hh.prod_right_ae] with Y hY1 hY2
      exact integral_sub hY1.integral_prod_left hY2
    _ = _ := by
      rw [integral_sub hr' hh.integral_prod_left, her, heh]

/-- At nearby irrational dimensions the continued labels equal the subtracted integral
and the explicit combined face contribution. -/
theorem ladderLabelCombination_eq_integral_ladderRemainder {d : ℂ}
    (hd : ‖d - 4‖ < 1 / 10000) (hirr : Irr d) :
    ladderLabelCombination d = ladderRemainderIntegral d + ladderExplicitPart d := by
  have he : ‖ladderEpsilon d‖ ≤ 1 / 100 := by rw [ladderEpsilon_norm]; linarith
  have h4 : d ≠ 4 := by exact_mod_cast hirr 4
  rw [ladderLabelCombination, ladderBareValue_eq_radial hd hirr,
    ladderRemainderIntegral_eq he, ← ladderFaceValues_combined he h4]
  ring

private theorem ladderRemainderIntegral_four :
    ladderRemainderIntegral 4 = (∫ Y in (0 : ℝ)..1, ladderKernel Y : ℝ) := by
  rw [ladderRemainderIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun Y hY => ?_
  rw [← integral_ladderR0 hY, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => ladderRemainder_four hY hx

private theorem continuousAt_ladderMeasureFactor :
    ContinuousAt (fun d : ℂ => (4 * Real.pi : ℂ) ^ (4 - d)) 4 :=
  ContinuousAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (by positivity :
    (4 * Real.pi : ℝ) ≠ 0)))

private theorem continuousAt_ladderGammaFactor :
    ContinuousAt (fun d => Gamma (1 + ladderEpsilon d)) 4 := by
  have he : ContinuousAt ladderEpsilon 4 := by unfold ladderEpsilon; fun_prop
  exact continuousAt_Gamma_one.comp_of_eq (continuousAt_const.add he)
    (by simp [ladderEpsilon_four])

/-- The subtracted density at each interior pair tends to the model remainder. -/
theorem tendsto_ladderRemainder_pointwise {Y x : ℝ}
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun d => ladderRemainder d Y x) (𝓝 4) (𝓝 (ladderR0 Y x : ℂ)) := by
  rw [← ladderRemainder_four hY hx]
  have hg := continuousAt_ladderGammaFactor
  have hh : ContinuousAt (fun d => ladderFiniteUV d Y x) 4 := by
    have he : ContinuousAt ladderEpsilon 4 := by unfold ladderEpsilon; fun_prop
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
    have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.1.ne'
    have hxp : ContinuousAt (fun d => (x : ℂ) ^ (-2 * ladderEpsilon d)) 4 :=
      ContinuousAt.const_cpow (by fun_prop) (Or.inl hx0)
    have hYp : ContinuousAt (fun d => (Y : ℂ) ^ (1 - 2 * ladderEpsilon d)) 4 :=
      ContinuousAt.const_cpow (by fun_prop) (Or.inl hY0)
    unfold ladderFiniteUV
    dsimp only
    fun_prop
  exact continuousAt_ladderMeasureFactor.tendsto.mul
    ((tendsto_ladderIntegratedRadial hY hx).sub hh.tendsto)

private theorem norm_ladderFiniteUV_le {d : ℂ} {Y x : ℝ} (hd : ‖ladderEpsilon d‖ ≤ 1 / 100)
    (hG : ‖Gamma (1 + ladderEpsilon d)‖ ≤ 2) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    ‖ladderFiniteUV d Y x‖ ≤ 16 * ladderEdgeDom Y x := by
  let e := ladderEpsilon d
  have hre : |e.re| ≤ 1 / 100 := (abs_re_le_norm e).trans hd
  have hX : ‖(x : ℂ) ^ (-2 * e)‖ ≤ x ^ (-4 / 5 : ℝ) := by
    rw [norm_cpow_eq_rpow_re_of_pos hx.1]
    apply Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le
    simp only [mul_re, neg_re, re_ofNat, neg_im, im_ofNat, neg_zero, zero_mul, sub_zero]
    linarith [(abs_le.mp hre).2]
  have hYpow : ‖(Y : ℂ) ^ (1 - 2 * e)‖ ≤ Y ^ (1 / 2 : ℝ) := by
    rw [norm_cpow_eq_rpow_re_of_pos hY.1]
    apply Real.rpow_le_rpow_of_exponent_ge hY.1 hY.2.le
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith [(abs_le.mp hre).2]
  have hLog : ‖(Real.log Y : ℂ)‖ ≤ 2 * Y ^ (-1 / 2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY.1 (-1 / 2))
    rw [Real.log_rpow hY.1] at h
    rw [norm_real, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hY.1.le hY.2.le)]
    linarith
  have hYG : ‖(Y : ℂ) ^ (1 - 2 * e)‖ * ‖(Real.log Y : ℂ)‖ ≤ 2 := calc
    _ ≤ Y ^ (1 / 2 : ℝ) * (2 * Y ^ (-1 / 2 : ℝ)) :=
      mul_le_mul hYpow hLog (norm_nonneg _) (Real.rpow_nonneg hY.1.le _)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hY.1]
      norm_num
  have hP : ‖1 - (x : ℂ) + e * x‖ ≤ 2 := calc
    _ ≤ ‖1 - (x : ℂ)‖ + ‖e * (x : ℂ)‖ := norm_add_le _ _
    _ = (1 - x) + ‖e‖ * x := by
      rw [← ofReal_one, ← ofReal_sub, norm_mul, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2.le),
        abs_of_nonneg hx.1.le]
    _ ≤ 2 := by
      have hh := mul_le_mul_of_nonneg_right (show ‖e‖ ≤ 1 / 100 from hd) hx.1.le
      linarith [hx.1, hx.2]
  have hGa : ‖Gamma (1 + e)‖ ^ 2 ≤ 4 := by
    nlinarith [show ‖Gamma (1 + e)‖ ≤ 2 from hG, norm_nonneg (Gamma (1 + e))]
  have hedge {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : 1 ≤ t ^ (-4 / 5 : ℝ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num : (-4 / 5 : ℝ) ≤ 0)
  have hxpow : 0 ≤ x ^ (-4 / 5 : ℝ) := Real.rpow_nonneg hx.1.le _
  have hxedge := hedge (sub_pos.mpr hx.2) (by linarith [hx.1] : 1 - x ≤ 1)
  have hyedge := hedge hY.1 hY.2.le
  have hyedge' := hedge (sub_pos.mpr hY.2) (by linarith [hY.1] : 1 - Y ≤ 1)
  have heprod : x ^ (-4 / 5 : ℝ) ≤ ladderEdgeDom Y x := by
    unfold ladderEdgeDom
    calc
      _ = (x ^ (-4 / 5 : ℝ) * 1) * 1 := by rw [mul_one, mul_one]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hxedge hxpow)
        (one_le_mul_of_one_le_of_one_le hyedge hyedge') zero_le_one
        (mul_nonneg hxpow (zero_le_one.trans hxedge))
  calc
    _ = ‖Gamma (1 + e)‖ ^ 2 * ‖(x : ℂ) ^ (-2 * e)‖ *
        ‖1 - (x : ℂ) + e * x‖ * (‖(Y : ℂ) ^ (1 - 2 * e)‖ * ‖(Real.log Y : ℂ)‖) := by
      simp only [ladderFiniteUV, e, norm_mul, norm_pow]
      ring
    _ ≤ 4 * x ^ (-4 / 5 : ℝ) * 2 * 2 := by gcongr
    _ ≤ _ := by linarith [heprod]

/-- A single integrable endpoint majorant bounds the adjusted remainder near four. -/
theorem exists_ladderRemainder_dom :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ d : ℂ in 𝓝 4, ∀ {Y x : ℝ}, Y ∈ Ioo 0 1 → x ∈ Ioo 0 1 →
        ‖ladderRemainder d Y x‖ ≤ C * ladderEdgeDom Y x) := by
  obtain ⟨C, hC, h⟩ := exists_ladderIntegratedRadialDom
  have he : ContinuousAt ladderEpsilon 4 := by unfold ladderEpsilon; fun_prop
  have hnear : ∀ᶠ d : ℂ in 𝓝 4, ‖ladderEpsilon d‖ ≤ 1 / 100 := by
    have ht := he.norm.tendsto
    rw [ladderEpsilon_four, norm_zero] at ht
    exact ht.eventually (Iic_mem_nhds (by norm_num))
  have hG : ∀ᶠ d : ℂ in 𝓝 4, ‖Gamma (1 + ladderEpsilon d)‖ ≤ 2 := by
    have ht := continuousAt_ladderGammaFactor.norm.tendsto
    simp only [ladderEpsilon_four, add_zero, Gamma_one, norm_one] at ht
    exact ht.eventually (Iic_mem_nhds (by norm_num))
  have hM : ∀ᶠ d : ℂ in 𝓝 4, ‖(4 * Real.pi : ℂ) ^ (4 - d)‖ ≤ 2 := by
    have ht := continuousAt_ladderMeasureFactor.norm.tendsto
    simp only [sub_self, cpow_zero, norm_one] at ht
    exact ht.eventually (Iic_mem_nhds (by norm_num))
  refine ⟨2 * (C + 16), by positivity, ?_⟩
  filter_upwards [hnear, hG, hM] with d hd hG hM
  intro Y x hY hx
  unfold ladderRemainder
  rw [norm_mul]
  calc
    _ ≤ 2 * (‖∫ u in Ioi (0 : ℝ), ladderRadialRemainder d 0 Y x u‖ +
        ‖ladderFiniteUV d Y x‖) :=
      mul_le_mul hM (norm_sub_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ 2 * (C * ladderEdgeDom Y x + 16 * ladderEdgeDom Y x) :=
      mul_le_mul_of_nonneg_left (add_le_add (h hd hY hx) (norm_ladderFiniteUV_le hd hG hY hx))
        (by norm_num)
    _ = _ := by ring

private theorem tendsto_ladderRemainderIntegral :
    Tendsto ladderRemainderIntegral (𝓝 4) (𝓝 (ladderRemainderIntegral 4)) := by
  have he : ContinuousAt ladderEpsilon 4 := by unfold ladderEpsilon; fun_prop
  have hs := continuousAt_ladderMeasureFactor
  have hg := continuousAt_ladderGammaFactor
  let h : ℂ → ℂ := fun d =>
    -(Gamma (1 + ladderEpsilon d) ^ 2 * ladderV d / (2 - 2 * ladderEpsilon d) ^ 2)
  have hh : ContinuousAt h 4 := by
    unfold h ladderV
    fun_prop (disch := norm_num [ladderEpsilon_four])
  have ht := hs.tendsto.mul (tendsto_ladderRadialIntegral.sub hh.tendsto)
  have h4 : ‖ladderEpsilon 4‖ ≤ 1 / 100 := by norm_num [ladderEpsilon_four]
  rw [ladderRemainderIntegral_eq h4, (ladderFiniteUV_integral h4).2]
  apply ht.congr'
  filter_upwards [eventually_norm_sub_lt (4 : ℂ) (show (0 : ℝ) < 1 / 100 by norm_num)] with d hd
  have he' : ‖ladderEpsilon d‖ ≤ 1 / 100 := by rw [ladderEpsilon_norm]; linarith
  rw [ladderRemainderIntegral_eq he', (ladderFiniteUV_integral he').2]

/-- The DR ladder unit converges to the model's ladder unit through irrational dimensions. -/
theorem tendsto_ladderLabelCombination :
    Tendsto ladderLabelCombination (𝓝[{d : ℂ | Irr d}] 4)
      (𝓝 ((1 / 6 + ∫ Y in (0 : ℝ)..1, ladderKernel Y : ℝ) : ℂ)) := by
  have ht := (tendsto_ladderRemainderIntegral.add tendsto_ladderExplicitPart).mono_left
    (nhdsWithin_le_nhds (s := {d : ℂ | Irr d}))
  rw [ladderRemainderIntegral_four] at ht
  have htarget :
      ((1 / 6 + ∫ Y in (0 : ℝ)..1, ladderKernel Y : ℝ) : ℂ) =
        ((∫ Y in (0 : ℝ)..1, ladderKernel Y : ℝ) : ℂ) + 1 / 6 := by
    push_cast
    ring
  rw [htarget]
  apply ht.congr'
  have hnear := eventually_norm_sub_lt (4 : ℂ) (show (0 : ℝ) < 1 / 10000 by norm_num)
  filter_upwards [hnear.filter_mono (nhdsWithin_le_nhds (s := {d : ℂ | Irr d})),
    self_mem_nhdsWithin] with d hd hirr
  exact (ladderLabelCombination_eq_integral_ladderRemainder hd hirr).symm

/-- The same limit in the closed form of the model ladder value. -/
theorem tendsto_ladderLabelCombination_closed :
    Tendsto ladderLabelCombination (𝓝[{d : ℂ | Irr d}] 4)
      (𝓝 ((11 / 48 + Real.pi ^ 2 / 18 : ℝ) : ℂ)) := by
  rw [← ladderUnit_value]
  exact tendsto_ladderLabelCombination

end QED.DimReg.LadderBridge

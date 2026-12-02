/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadQregJetBound
public import QED.ThreeLoopD.SetDMastersI12RHighSBadIntegralAnalytic
import QED.ThreeLoopD.SetDMastersI12RHighPt
import QED.ThreeLoopD.SetDMastersI12RHighSMel

/-!
# Set (d), master I₁₂: Taylor differentiation of the regular bulk

The uniform majorant permits termwise Taylor differentiation of the
three-dimensional density representation of the subtracted Mellin integral.
-/

public section

open Set Filter MeasureTheory Complex Metric
open scoped Topology

namespace QED.ThreeLoopD

/-- A positive base raised to an analytic complex exponent is analytic. -/
theorem i12HSBad_analytic_cpow_exponent {b : ℝ} (hb : 0 < b)
    {f : ℂ → ℂ} {e : ℂ} (hf : AnalyticAt ℂ f e) :
    AnalyticAt ℂ (fun ε => (b : ℂ) ^ (f ε)) e := by
  simp only [i12_cpow_lin hb]
  fun_prop

/-- The subtracted homogeneous kernel is entire at every positive ratio. -/
theorem analyticAt_i12HSBadPhiSub {r : ℝ} (hr : 0 < r) (ε : ℂ) :
    AnalyticAt ℂ (fun e => i12HSBadPhiSub e r) ε := by
  unfold i12HSBadPhiSub i12Phi0
  have ha := i12HSBad_analytic_cpow_exponent (b := r + 1) (by linarith)
    (f := fun e => 2 - 3 * e) (e := ε) (by fun_prop)
  have hb := i12HSBad_analytic_cpow_exponent hr
    (f := fun e => 2 - 3 * e) (e := ε) (by fun_prop)
  have hc := i12HSBad_analytic_cpow_exponent hr
    (f := fun e => -3 * e) (e := ε) (by fun_prop)
  simp only [ofReal_one, one_cpow]
  fun_prop

private theorem i12HSBadQregTriple_analytic {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioo 0 1)) (ε : ℂ) :
    AnalyticAt ℂ (fun e => i12HSBadQregTriple e p) ε := by
  let c := p.1 * (1 - p.1)
  let z := p.2.1
  let x := p.2.2
  let t := i12HSF1PosT z x
  have hc : 0 < c := mul_pos hp.1.1 (sub_pos.mpr hp.1.2)
  have hz : 0 < z := hp.2.1
  have hx : x ∈ Ioo (0 : ℝ) 1 := hp.2.2
  have ht : 0 < 1 - t := by
    let w := i12HSWofZ (z * (1 - x))
    have hw : 0 ≤ w := i12HSWofZ_nonneg (mul_nonneg hz.le (sub_nonneg.mpr hx.2.le))
    have hwp : 0 < 1 + w := by positivity
    apply sub_pos.mpr
    change w / (1 + w) < 1
    exact (div_lt_one hwp).2 (by linarith)
  have ha := i12HSBad_analytic_cpow_exponent hc (f := fun e => -e - 1) (e := ε) (by fun_prop)
  have hb := i12HSBad_analytic_cpow_exponent hz (f := fun e => 2 * e - 1) (e := ε) (by fun_prop)
  have hχ := analyticAt_i12HSBadPhiSub (div_pos hz hc) ε
  have hD := i12HSBad_analytic_cpow_exponent ht (f := fun e => 3 - 2 * e) (e := ε) (by fun_prop)
  have hX := i12HSBad_analytic_cpow_exponent hx.1 (f := fun e => -e) (e := ε) (by fun_prop)
  change AnalyticAt ℂ (fun e => (c : ℂ) ^ (-e - 1) * (z : ℂ) ^ (2 * e - 1) *
    i12HSBadPhiSub e (z / c) *
      ((x : ℂ) ^ (-e) * ((1 - t : ℝ) : ℂ) ^ (3 - 2 * e) / ((1 + t : ℝ) : ℂ) -
        (x : ℂ) ^ (-e))) ε
  fun_prop

private theorem i12HSBadQreg_scale_integrable : IntegrableOn i12HSBadQregScaleMaj (Ioi 0) := by
  have h1 : IntervalIntegrable (fun z : ℝ => z ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntegrableOn (fun z : ℝ => z ^ (-(9 / 8) : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h1).congr_fun ?_
    measurableSet_Ioc |>.union (h2.congr_fun ?_ measurableSet_Ioi)
  · intro z hz
    rw [i12HSBadQregScaleMaj, ite_eq_left hz.2]
  · intro z hz
    rw [i12HSBadQregScaleMaj, ite_eq_right (mem_Ioi.mp hz).not_ge]

/-- Integrability of the regulator-independent majorant in the bulk. -/
theorem integrableOn_i12HSBadQregMaj :
    IntegrableOn i12HSBadQregMaj (Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioo 0 1)) := by
  have hi := (i12HS_beta_c (p := 1 / 8) (by norm_num)).1.norm
  have hc : IntegrableOn (fun y : ℝ => (y * (1 - y)) ^ (-(7 / 8) : ℝ)) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun hi ?_ measurableSet_Ioo
    intro y hy
    dsimp only
    rw [norm_cpow_eq_rpow_re_of_pos (mul_pos hy.1 (sub_pos.mpr hy.2))]
    congr 1
    norm_num
  have hx' : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hx := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hx'
  unfold IntegrableOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  exact (hc.const_mul (135 : ℝ)).mul_prod (i12HSBadQreg_scale_integrable.mul_prod hx)

private theorem measurable_i12HSBadQregTriple (ε : ℂ) : Measurable (i12HSBadQregTriple ε) := by
  unfold i12HSBadQregTriple i12HSBadPhiSub i12Phi0 i12HSF1PosDensity i12HSF1PosT i12HSWofZ
  fun_prop

private theorem i12HSBadQregTriple_integrable {ε : ℂ} (hε : ‖ε‖ < 1 / 100) :
    IntegrableOn (i12HSBadQregTriple ε) (Ioo 0 1 ×ˢ (Ioi 0 ×ˢ Ioo 0 1)) :=
  integrableOn_i12HSBadQregMaj.mono' (measurable_i12HSBadQregTriple ε).aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioo))
      fun _ hp => norm_i12HSBadQregTriple_le hε hp)

private theorem i12HSBadQregTriple_integral {ε : ℂ} (hε : ‖ε‖ < 1 / 100) :
    i12HSBadQreg ε =
     ∫ p in Ioo (0 : ℝ) 1 ×ˢ (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1), i12HSBadQregTriple ε p := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F := i12HSBadQregTriple ε
  have hF : Integrable F (μ.prod (ν.prod μ)) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact i12HSBadQregTriple_integrable hε
  have hμ : volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)) =
      μ.prod (ν.prod μ) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨hxi, hxv⟩ := i12HS_cpow_unit (r := -ε)
    (by simpa only [neg_re, neg_lt_neg_iff] using
      ((re_le_norm ε).trans_lt (hε.trans (by norm_num : (1 / 100 : ℝ) < 1))))
  have hxi' : Integrable (fun x : ℝ => (x : ℂ) ^ (-ε)) μ := hxi
  have hxv' : (∫ x, (x : ℂ) ^ (-ε) ∂μ) = 1 / (1 - ε) := by
    rw [← neg_add_eq_sub]
    exact hxv
  have hpow : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hD : ∀ z : ℝ, 0 < z → Integrable (i12HSF1PosDensity ε z) μ := by
    intro z hz
    have hm : Measurable (i12HSF1PosDensity ε z) := by
      unfold i12HSF1PosDensity i12HSF1PosT i12HSWofZ
      fun_prop
    have hDi : Integrable (fun x => i12HSF1PosDensity ε z x - (x : ℂ) ^ (-ε)) μ :=
      (hpow.const_mul (5 * min z 1)).mono' (hm.sub (by fun_prop)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
          norm_i12HSBadQreg_density_sub_le hε hz.le hx)
    exact (hDi.add hxi').congr (Eventually.of_forall fun x => sub_add_cancel _ _)
  have he (y : ℝ) {z : ℝ} (hz : 0 < z) :
      (∫ x, F (y, z, x) ∂μ) = i12HSBadQregKernel ε (y, z) := by
    let c := y * (1 - y)
    let A := (c : ℂ) ^ (-ε - 1) * (z : ℂ) ^ (2 * ε - 1) * i12HSBadPhiSub ε (z / c)
    change (∫ x, A * (i12HSF1PosDensity ε z x - (x : ℂ) ^ (-ε)) ∂μ) =
      A * (i12HSUParam ε (i12HSWofZ z) - 1 / (1 - ε))
    rw [integral_const_mul, integral_sub (hD z hz) hxi', ← i12HSUParam_eq_positive_density ε hz.le,
      hxv']
  let G := i12HSBadQregKernel ε
  have hFi : Integrable (fun q : ℝ × ℝ => ∫ x, F (q.1, q.2, x) ∂μ) (μ.prod ν) := by
    have hm := measurePreserving_prodAssoc μ ν μ
    have hF' : Integrable (F ∘ MeasurableEquiv.prodAssoc) ((μ.prod ν).prod μ) :=
      (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 hF
    exact hF'.integral_prod_left
  have hae : (fun q : ℝ × ℝ => ∫ x, F (q.1, q.2, x) ∂μ) =ᵐ[μ.prod ν] G := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with q hq
    exact he q.1 hq.2
  have hG := hFi.congr hae
  unfold i12HSBadQreg
  rw [hμ, show volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) = μ.prod ν by
    dsimp only [μ, ν]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
  change (∫ p, G p ∂(μ.prod ν)) = ∫ p, F p ∂(μ.prod (ν.prod μ))
  rw [integral_prod G hG, integral_prod F hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with y hi
  rw [integral_prod (fun p : ℝ × ℝ => F (y, p)) hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
  exact (he y hz).symm

/-- The regular bulk is analytic and its Taylor derivatives are integrated pointwise. -/
theorem i12HSBadQreg_analytic_and_jet :
    AnalyticAt ℂ i12HSBadQreg 0 ∧
      ∀ n : ℕ, iteratedDeriv n i12HSBadQreg 0 =
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1),
          iteratedDeriv n (fun ε => i12HSBadQregTriple ε p) 0 := by
  let S := Ioo (0 : ℝ) 1 ×ˢ (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)
  have hS : MeasurableSet S := measurableSet_Ioo.prod (measurableSet_Ioi.prod measurableSet_Ioo)
  obtain ⟨ha, hj⟩ := i12HSBad_analytic_integral_and_derivs
    (F := i12HSBadQregTriple) (μ := volume.restrict S) (R := 1 / 100) (by norm_num)
    (ae_restrict_of_forall_mem hS fun _ hp e => i12HSBadQregTriple_analytic hp e)
    (fun e => (measurable_i12HSBadQregTriple e).aestronglyMeasurable)
    (ae_restrict_of_forall_mem hS fun _ hp _ he => norm_i12HSBadQregTriple_le he hp)
    integrableOn_i12HSBadQregMaj
  have he : i12HSBadQreg =ᶠ[𝓝 0] fun ε => ∫ p in S, i12HSBadQregTriple ε p := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 100)] with ε hε
    exact i12HSBadQregTriple_integral (by simpa using hε)
  exact ⟨ha.congr he.symm, fun n => (he.iteratedDeriv_eq n).trans (hj n)⟩

end QED.ThreeLoopD

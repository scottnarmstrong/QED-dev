/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3Wire
public import QED.ThreeLoopE.SetEMastersI3P1Weights
public import QED.ThreeLoopE.SetEMastersI3Deriv
public import QED.ThreeLoopE.SetEMastersI3ElectronCutoff
public import QED.ThreeLoopD.SetDMastersI3Def
import QED.ThreeLoopD.SetDMastersI12Final
import QED.ThreeLoopD.SetDMastersI13R4
import QED.ThreeLoopD.SetDMastersGamma
import QED.ThreeLoopD.SetDMastersGamma2
import QED.ThreeLoopD.SetDMastersI3Final
import QED.ThreeLoopD.SetDMastersI3Uncond

/-!
# The first derivative of the dotted I₃ integral

The two parts of the logarithmic weight (`QED.ThreeLoopE.i3p1_lintegral_R` and
`QED.ThreeLoopE.i3p1_lintegral_T`) combine into

  `F'(0) = 2 π⁴ / 15 - 14 π² ζ(3) / 3 + 39 ζ(5)`,

which is the input of the set (e) expansion of `I₃` through the linear term.

## Main results

* `QED.ThreeLoopE.deriv_setDI3F_zero`: `F'(0) = setEI3F1`.
* `QED.ThreeLoopE.hasTruncLaurent_setDMasterI3_setE`: the set (e) expansion of `I₃`.
-/

public section

open Real Set MeasureTheory QED.ThreeLoopD QED.Polylog
open scoped ENNReal

namespace QED.ThreeLoopE

/-- The domain of the three variables left by the change of variables. -/
private abbrev dom3 : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.1 ∈ Ioo 0 ((1 - p.1) / p.1) ∧ p.2.2 ∈ Ioo (0 : ℝ) 1}

private noncomputable def fT (p : ℝ × ℝ × ℝ) : ℝ :=
  i3p1K p.1 * (i3p1W (i3p1Q p.1) p.2.1 * log (i3p1V (i3p1Q p.1) p.2.1 p.2.2))

private theorem measurableSet_dom3 : MeasurableSet dom3 := by
  unfold dom3; measurability

private theorem measurable_fT : Measurable fT := by
  unfold fT i3p1K i3p1W i3p1V i3p1M i3p1Q; fun_prop

private theorem W_nonneg {Q a : ℝ} (ha : 0 < a) : 0 ≤ i3p1W Q a := by
  have : 0 < i3p1M Q a := ha.trans_le (le_max_left _ _)
  unfold i3p1W; positivity

/-- Tonelli on the three-variable domain. -/
private theorem lintegral_dom3 {g : ℝ × ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in dom3, g p = ∫⁻ z in Ioo (0 : ℝ) 1, ∫⁻ a in Ioo 0 ((1 - z) / z),
      ∫⁻ r in Ioo (0 : ℝ) 1, g (z, a, r) := by
  have hi := hg.indicator measurableSet_dom3
  rw [← lintegral_indicator measurableSet_dom3, Measure.volume_eq_prod,
    lintegral_prod _ hi.aemeasurable, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hz, Measure.volume_eq_prod,
      lintegral_prod (fun q => dom3.indicator g (z, q))
        (hi.comp measurable_prodMk_left).aemeasurable,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ Ioo 0 ((1 - z) / z)
    · rw [indicator_of_mem ha, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r => ?_
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hr, indicator_of_mem (show (z, a, r) ∈ dom3 from ⟨hz, ha, hr⟩)]
      · rw [indicator_of_notMem hr, indicator_of_notMem fun h => hr h.2.2]
    · rw [indicator_of_notMem ha]
      simp only [indicator_of_notMem (show (z, a, _) ∉ dom3 from fun h => ha h.2.1),
        lintegral_zero]
  · rw [indicator_of_notMem hz]
    simp only [indicator_of_notMem (show (z, _) ∉ dom3 from fun h => hz h.1), lintegral_zero]

private theorem lintegral_T_eq (σ : ℝ) :
    ∫⁻ z in i3FDom, ENNReal.ofReal (σ * i3p1T z) = ∫⁻ p in dom3, ENNReal.ofReal (σ * fT p) := by
  rw [i3p1_lintegral_T, lintegral_dom3 (measurable_fT.const_mul σ).ennreal_ofReal]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun a ha => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun r => ?_
  rw [← ENNReal.ofReal_mul (W_nonneg ha.1), ← ENNReal.ofReal_mul (i3p1K_nonneg hz), fT]
  congr 1
  ring

/-- Integrability from the two signs. -/
private theorem integrable_of_signs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞)
    (h2 : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ∞) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have e : ∀ x, ENNReal.ofReal ‖f x‖ = ENNReal.ofReal (f x) + ENNReal.ofReal (-f x) := by
    intro x
    rcases le_total 0 (f x) with h | h
    · rw [Real.norm_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
    · rw [Real.norm_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  simp only [e]
  rw [lintegral_add_left hf.ennreal_ofReal]
  exact ENNReal.add_lt_top.2 ⟨h1.lt_top, h2.lt_top⟩

/-- The two parts of the weight. -/
private theorem logWeight_eq {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hz : z ∈ i3FDom) :
    i3eLogWeight z = i3p1T z - i3p1R z := by
  obtain ⟨hx, hs, hu, hv, ht⟩ := hz
  have ht0 : (0 : ℝ) < z.2.2.2.2 := ht
  have hx0 := hx.1
  have hx1 : 0 < 1 - z.1 := sub_pos.2 hx.2
  have hs0 := hs.1
  have hs1 : 0 < 1 - z.2.1 := sub_pos.2 hs.2
  have h1 : 0 < z.1 * (1 - z.1) := mul_pos hx0 hx1
  have h2 : 0 < z.2.1 * (1 - z.2.1) := mul_pos hs0 hs1
  have h3 : 0 < 1 + z.2.2.2.2 := by linarith
  unfold i3eLogWeight i3p1T i3p1R i3p1Us
  rw [← sub_div, log_mul h1.ne' h2.ne', log_div h3.ne' (by positivity),
    log_mul h2.ne' (by positivity), log_pow, log_mul (by positivity) h3.ne',
    log_mul h2.ne' ht0.ne']
  congr 1
  push_cast
  ring

private theorem R_nonneg {z : ℝ × ℝ × ℝ × ℝ × ℝ} (hz : z ∈ i3FDom) : 0 ≤ i3p1R z := by
  obtain ⟨hx, hs, hu, hv, ht⟩ := hz
  have ht0 : (0 : ℝ) < z.2.2.2.2 := ht
  have hN := i3FPoly_pos (u := z.2.2.1) (v := z.2.2.2.1) hx hs ht0
  have hs0 := hs.1
  have hs1 : 0 < 1 - z.2.1 := sub_pos.2 hs.2
  have hx0 := hx.1
  have hx1 : 0 < 1 - z.1 := sub_pos.2 hx.2
  have hd : 0 < z.2.1 * (1 - z.2.1) * z.2.2.2.2 * (1 + z.2.2.2.2) := by positivity
  have hle : z.2.1 * (1 - z.2.1) * z.2.2.2.2 * (1 + z.2.2.2.2) ≤
      i3FPoly z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
    unfold i3FPoly
    exact le_add_of_nonneg_right (by positivity)
  have h1 := log_le_log hd hle
  have h2 : log (z.1 * (1 - z.1)) ≤ 0 := log_nonpos (by positivity) (by nlinarith)
  exact div_nonneg (by linarith) (by positivity)

private theorem measurableSet_dom : MeasurableSet i3FDom :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod (measurableSet_Ioo.prod
    (measurableSet_Ioo.prod measurableSet_Ioi)))

private theorem integral_R :
    IntegrableOn i3p1R i3FDom ∧ ∫ z in i3FDom, i3p1R z = 25 / 3 * π ^ 2 * zeta3 := by
  have h0 : 0 ≤ᵐ[volume.restrict i3FDom] i3p1R :=
    ae_restrict_of_forall_mem measurableSet_dom fun _ hz => R_nonneg hz
  have hz3 : 0 ≤ 25 / 3 * π ^ 2 * zeta3 := by
    obtain ⟨h1, h2⟩ := i3p1_integral_A fun z hz => i3p1_A_nonneg hz
    rw [← h2, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_nonneg measurableSet_Ioo fun z hz => i3p1_A_nonneg hz
  constructor
  · refine (lintegral_ofReal_ne_top_iff_integrable measurable_i3p1R.aestronglyMeasurable h0).1 ?_
    rw [i3p1_lintegral_R]
    exact ENNReal.ofReal_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 measurable_i3p1R.aestronglyMeasurable,
      i3p1_lintegral_R, ENNReal.toReal_ofReal hz3]

private theorem integrable_T : IntegrableOn i3p1T i3FDom := by
  refine (integrableOn_i3eLogWeight.add integral_R.1).congr ?_
  refine ae_restrict_of_forall_mem measurableSet_dom fun z hz => ?_
  simp only [Pi.add_apply]
  rw [logWeight_eq hz, sub_add_cancel]

private theorem fT_facts :
    IntegrableOn fT dom3 ∧ ∫ z in i3FDom, i3p1T z = ∫ p in dom3, fT p := by
  have e1 := lintegral_T_eq 1
  have e2 := lintegral_T_eq (-1)
  simp only [one_mul, neg_one_mul] at e1 e2
  have hT := integrable_T
  have i1 : ∫⁻ p in dom3, ENNReal.ofReal (fT p) ≠ ∞ := by
    rw [← e1]; exact hT.lintegral_lt_top.ne
  have i2 : ∫⁻ p in dom3, ENNReal.ofReal (-fT p) ≠ ∞ := by
    rw [← e2]; exact hT.neg.lintegral_lt_top.ne
  have hf : IntegrableOn fT dom3 := integrable_of_signs measurable_fT i1 i2
  refine ⟨hf, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hT,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, e1, e2]

private theorem integral_log_V {z a : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo 0 ((1 - z) / z)) :
    ∫ r in Ioo (0 : ℝ) 1, log (i3p1V (i3p1Q z) a r) = i3p1Lam (i3p1Q z) a + 2 := by
  have hM : 0 < i3p1M (i3p1Q z) a := ha.1.trans_le (le_max_left _ _)
  have hY : 0 < i3p1Q z * (1 + a) - a ^ 2 := by
    have h0 := hz.1
    have h1 := (lt_div_iff₀ hz.1).1 ha.2
    have e : i3p1Q z * (1 + a) - a ^ 2 = (1 - z - a * z) * (a + (1 - z)) / z := by
      unfold i3p1Q; field_simp; ring
    rw [e]
    exact div_pos (mul_pos (by linarith) (by linarith [ha.1, hz.2])) h0
  have e : ∀ r ∈ Ioo (0 : ℝ) 1, log (i3p1V (i3p1Q z) a r) =
      i3p1Lam (i3p1Q z) a - 2 * log r := by
    intro r hr
    have hr0 := hr.1
    unfold i3p1V i3p1Lam
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) hY.ne', log_pow, log_pow]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo e, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_log'.const_mul 2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_log]
  simp

/-- The sections of the three-variable integrand. -/
private theorem section_eq {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hi : Integrable fun q : ℝ × ℝ => dom3.indicator fT (z, q)) :
    ∫ q : ℝ × ℝ, dom3.indicator fT (z, q) = i3p1B z := by
  have hz0 := hz.1
  have hz1 : 0 < 1 - z := sub_pos.2 hz.2
  have hb : 0 < (1 - z) / z := by positivity
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have e : ∀ a, ∫ r, dom3.indicator fT (z, a, r) = (Ioo 0 ((1 - z) / z)).indicator
      (fun a => i3p1K z * (i3p1W (i3p1Q z) a * i3p1Lam (i3p1Q z) a +
        i3p1W (i3p1Q z) a * 2)) a := by
    intro a
    by_cases ha : a ∈ Ioo 0 ((1 - z) / z)
    · rw [indicator_of_mem ha]
      have : (fun r => dom3.indicator fT (z, a, r)) = (Ioo (0 : ℝ) 1).indicator
          fun r => i3p1K z * (i3p1W (i3p1Q z) a * log (i3p1V (i3p1Q z) a r)) := by
        funext r
        by_cases hr : r ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hr, indicator_of_mem (show (z, a, r) ∈ dom3 from ⟨hz, ha, hr⟩), fT]
        · rw [indicator_of_notMem hr, indicator_of_notMem fun h => hr h.2.2]
      rw [this, integral_indicator measurableSet_Ioo, integral_const_mul, integral_const_mul,
        integral_log_V hz ha]
      ring
    · rw [indicator_of_notMem ha]
      simp only [indicator_of_notMem (show (z, a, _) ∉ dom3 from fun h => ha h.2.1),
        integral_zero]
  simp only [e]
  obtain ⟨w1, w2⟩ := i3p1_integral_W hz
  obtain ⟨y1, y2⟩ := i3p1_integral_Y hz
  rw [integral_indicator measurableSet_Ioo, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_add y1 (w1.mul_const 2),
    intervalIntegral.integral_mul_const, w2, y2, i3p1K, i3p1Y, i3p1B, i3p1E]
  have : (1 + z) ≠ 0 := by positivity
  field_simp
  ring

private theorem integral_T :
    ∫ z in i3FDom, i3p1T z = 78 * zeta5 - π ^ 2 * zeta3 + 4 * π ^ 4 / 15 := by
  obtain ⟨hi, he⟩ := fT_facts
  have hi' : Integrable (dom3.indicator fT) := hi.integrable_indicator measurableSet_dom3
  rw [he, ← integral_indicator measurableSet_dom3]
  rw [Measure.volume_eq_prod] at hi' ⊢
  have hsec : ∀ᵐ z ∂(volume : Measure ℝ), ∫ q : ℝ × ℝ, dom3.indicator fT (z, q) =
      (Ioo (0 : ℝ) 1).indicator i3p1B z := by
    filter_upwards [hi'.prod_right_ae] with z hz
    by_cases h : z ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem h, section_eq h hz]
    · rw [indicator_of_notMem h]
      simp only [indicator_of_notMem (show (z, _) ∉ dom3 from fun h' => h h'.1), integral_zero]
  have hB : IntervalIntegrable i3p1B volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,
      ← integrable_indicator_iff measurableSet_Ioo]
    exact hi'.integral_prod_left.congr hsec
  rw [integral_prod _ hi', integral_congr_ae hsec, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    i3p1_integral_B hB]

/-- The logarithmic weight integrates to `4 π⁴ / 15 + 78 ζ(5) - 28 π² ζ(3) / 3`. -/
theorem i3p1_integral_logWeight :
    ∫ z in i3FDom, i3eLogWeight z = 4 * π ^ 4 / 15 + 78 * zeta5 - 28 / 3 * π ^ 2 * zeta3 := by
  rw [setIntegral_congr_fun measurableSet_dom fun z hz => logWeight_eq hz,
    integral_sub integrable_T integral_R.1, integral_T, integral_R.2]
  ring

/-- **The first derivative of the finite dotted integral `F` of the `I₃` sector.** -/
theorem deriv_setDI3F_zero : deriv setDI3F 0 = setEI3F1 := by
  rw [deriv_setDI3F_zero_eq_half, deriv_i3FInt_zero_eq_integral, integral_complex_ofReal,
    i3p1_integral_logWeight, setEI3F1]
  push_cast
  ring

/-- The two-variable period of the electron parameters. -/
theorem i3p1_cutoff_period :
    (∫ x in Ioo (0 : ℝ) 1, ∫ e in Ioi (0 : ℝ),
      Filter.limUnder Filter.atTop (i3eElectronCutoff x e)) = 78 * zeta5 - 28 / 3 * π ^ 2 * zeta3 :=
  deriv_setDI3F_zero_iff_cutoff_period.1 deriv_setDI3F_zero

/-- **The set (e) input for the physical master `I₃`**, through the linear term. -/
theorem hasTruncLaurent_setDMasterI3_setE : HasTruncLaurent setDMasterI3 setELaurentI3 2 :=
  hasTruncLaurent_setEI3_of_rel (M := setDPhysicalMasters) analyticAt_setDI3F setDI3F_zero
    deriv_setDI3F_zero setDPhysicalMasters_I3Rel hasTruncLaurent_setDMasterI12
    hasTruncLaurent_setDMasterI13 hasTruncLaurent_setDMasterI14 hasTruncLaurent_setDMasterI18

end QED.ThreeLoopE

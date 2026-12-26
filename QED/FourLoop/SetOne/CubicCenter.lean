/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderCenter.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicRestore
public import QED.FourLoop.SetOne.CubicPauli
public import QED.FourLoop.SetOne.CubicTail
public import QED.ChainProof.SetCRegBndLadderCenter
public import QED.TwoLoop.UnitLLinkDominated
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The centered inner ladder is uniformly small at large spectral mass
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)

open QED.TwoLoop.UnitLLink

/-- The pointwise radial integral with its shell endpoint added. -/
noncomputable def ladderInnerCenteredRemainder (mγ Λ T la Y x : ℝ) : ℝ :=
  (∫ z in Ioi (0 : ℝ), ladderInnerRadialRemainder mγ Λ T la Y x z) +
    Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) *
      line3 1 mγ Λ T (shellArg 1 Y)

private theorem measurable_ladderInnerCenteredRemainder (mγ Λ T la : ℝ) :
    Measurable (Function.uncurry (ladderInnerCenteredRemainder mγ Λ T la)) := by
  have hR : Measurable (line3 1 mγ Λ T) := by
    unfold line3
    fun_prop
  have hD := measurable_deriv (line3 1 mγ Λ T)
  have hRad : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ladderInnerRadialRemainder mγ Λ T la p.1.1 p.1.2 p.2) := by
    unfold ladderInnerRadialRemainder ladderInnerMass
    dsimp only
    fun_prop
  have hInt := hRad.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))
  unfold Function.uncurry ladderInnerCenteredRemainder shellArg
    QED.TwoLoop.UnitVPLink.photonVar ladderInnerMass
  exact hInt.measurable.add (by fun_prop)

private theorem integrableOn_of_abs_le_on_unit {F G : ℝ → ℝ} (hG : IntegrableOn G (Ioo 0 1))
    (hF : Measurable F) (h : ∀ x ∈ Ioo (0 : ℝ) 1, |F x| ≤ G x) :
    IntegrableOn F (Ioo 0 1) ∧ |∫ x in Ioo (0 : ℝ) 1, F x| ≤ ∫ x in Ioo (0 : ℝ) 1, G x := by
  have h' : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), ‖F x‖ ≤ G x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Real.norm_eq_abs] using h x hx
  exact ⟨hG.mono' hF.aestronglyMeasurable h',
    by simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le hG h'⟩

private theorem log_unit_integrals :
    IntegrableOn (fun x : ℝ => -Real.log x) (Ioo 0 1) ∧
    IntegrableOn (fun x : ℝ => -Real.log (1 - x)) (Ioo 0 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, -Real.log x) = 1 ∧
    (∫ x in Ioo (0 : ℝ) 1, -Real.log (1 - x)) = 1 := by
  have h : IntervalIntegrable (fun x : ℝ => -Real.log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.neg
  have hs := h.symm.comp_sub_left (1 : ℝ)
  rw [sub_self, sub_zero] at hs
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hs, ?_, ?_⟩
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_neg, integral_log]
    simp
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => -Real.log x),
      sub_self, sub_zero, intervalIntegral.integral_neg, integral_log]
    simp

private theorem rpow_unit_integrals :
    IntegrableOn (fun y : ℝ => (1 - y) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) ∧
    (∫ y in Ioo (0 : ℝ) 1, (1 - y) ^ (-(1 / 2) : ℝ)) = 2 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
    (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1
  rw [sub_self, sub_zero] at h
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2) : ℝ))]
  norm_num [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]

/-- After centering at the shell endpoint, the fully integrated inner
radial remainder admits a regulator-independent bound. -/
theorem abs_integral_ladderInnerCenteredRemainder_le {mγ Λ T : ℝ} (la : ℝ)
    (hmγ : 0 < mγ) (hreg : mγ ≤ Λ) (hT : 1 ≤ T) :
    let f := ladderInnerCenteredRemainder mγ Λ T la
    IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, f Y x) (Ioo 0 1) ∧
      |∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, f Y x| ≤ (59 / 2) / √T := by
  intro f
  have hT₀ := zero_lt_one.trans_le hT
  have hS := Real.sqrt_pos.2 hT₀
  have hST : √T ≤ T := by
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_one] at h
    calc √T ≤ √T * √T := le_mul_of_one_le_right hS.le h
         _ = T := Real.mul_self_sqrt hT₀.le
  let G := fun Y : ℝ => (17 / 2 + 6 * (1 - Y) ^ (-(1 / 2) : ℝ) +
    3 * (2 + -Real.log (1 - Y))) / √T
  have hF := measurable_ladderInnerCenteredRemainder mγ Λ T la
  have ⟨hlog, hlog', elog, elog'⟩ := log_unit_integrals
  have ⟨hpow, epow⟩ := rpow_unit_integrals
  have hinner (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) 1) :
      |∫ x in Ioo (0 : ℝ) 1, f Y x| ≤ G Y := by
    let C := 17 / 2 + 6 * (1 - Y) ^ (-(1 / 2) : ℝ) + 3 * (1 + -Real.log (1 - Y))
    let B := fun x : ℝ => (C + 3 * (-Real.log x)) / √T
    have hC : IntegrableOn (fun _ : ℝ => C) (Ioo 0 1) := integrableOn_const (by simp)
    have hB : IntegrableOn B (Ioo 0 1) := (hC.add (hlog.const_mul 3)).div_const _
    have eB : (∫ x in Ioo (0 : ℝ) 1, B x) = G Y := by
      dsimp only [B, G, C]
      rw [integral_div, integral_add hC (hlog.const_mul 3), integral_const_mul, elog]
      simp
      dsimp only [C]
      ring_nf
    rw [← eB]
    refine (integrableOn_of_abs_le_on_unit hB (hF.comp measurable_prodMk_left) ?_).2
    intro x hx
    have h := (abs_integral_ladderInnerRadialRemainder_add_shell_le la hmγ hreg hT₀ hY hx).2
    have hd : 0 < 1 - Y := sub_pos.mpr hY.2
    have hc : Y * (1 - Y) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hY.2.le hd.le).trans (by linarith only [hY.1])
    have hlogx : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
    have hlogd : 0 ≤ -Real.log (1 - Y) :=
      neg_nonneg.mpr (Real.log_nonpos hd.le (by linarith only [hY.1]))
    let L := -Real.log x - Real.log (1 - Y)
    have hL : 0 ≤ L := add_nonneg hlogx hlogd
    have hCL : 1 + Y * (1 - Y) * L ≤ 1 + L := by
      linarith only [mul_le_mul_of_nonneg_right hc hL]
    refine h.trans ?_
    dsimp only [B, C]
    rw [Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow]
    rw [show 6 / (√(1 - Y) * √T) = 6 * (√(1 - Y))⁻¹ / √T by ring]
    have hterm : 3 / T * (1 + Y * (1 - Y) * L) ≤ 3 / √T * (1 + L) :=
      (mul_le_mul_of_nonneg_left hCL (by positivity)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hS hST)
          (by linarith only [hL]))
    dsimp only [L] at hterm
    calc
      _ ≤ 17 / (2 * √T) + 6 * (√(1 - Y))⁻¹ / √T + 3 / √T * (1 + L) :=
        add_le_add le_rfl hterm
      _ = _ := by dsimp only [L]; ring
  have hG₁ : IntegrableOn (fun Y : ℝ => 6 * (1 - Y) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    hpow.const_mul 6
  have hG₂ : IntegrableOn (fun Y : ℝ => 2 + -Real.log (1 - Y)) (Ioo 0 1) :=
    (integrableOn_const (by simp)).add hlog'
  have hG₃ : IntegrableOn (fun Y : ℝ => 17 / 2 + 6 * (1 - Y) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (integrableOn_const (by simp)).add hG₁
  have hG : IntegrableOn G (Ioo 0 1) :=
    (hG₃.add (hG₂.const_mul 3)).div_const _
  have eG : (∫ Y in Ioo (0 : ℝ) 1, G Y) = (59 / 2) / √T := by
    dsimp only [G]
    rw [integral_div, integral_add hG₃ (hG₂.const_mul 3),
      integral_add (integrableOn_const (by simp)) hG₁,
      integral_const_mul, epow, integral_const_mul,
      integral_add (integrableOn_const (by simp)) hlog', elog']
    norm_num
  have hMeas := (hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 1))).measurable
  obtain ⟨hJ, hJ'⟩ := integrableOn_of_abs_le_on_unit hG hMeas hinner
  exact ⟨hJ, hJ'.trans_eq eG⟩

/-- The inner radial shell endpoint factors into the ordinary soft integral
and the dressed one-loop Pauli integral. -/
theorem integral_integral_ladderInnerShell (mγ Λ T la : ℝ) :
    (∫ Y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) *
        line3 1 mγ Λ T (shellArg 1 Y)) =
      outerSoftJ la * ∫ Y in (0 : ℝ)..1, reg3 T (mγ ^ 2) (Λ ^ 2) Y := by
  have e (Y x : ℝ) :
      Y ^ 2 * (1 - x) ^ 3 / (ladderInnerMass 1 la x / x) *
          line3 1 mγ Λ T (shellArg 1 Y) =
        (Y ^ 2 * line3 1 mγ Λ T (shellArg 1 Y)) *
          (x * (1 - x) ^ 3 / ladderInnerMass 1 la x) := by
    rw [div_div_eq_mul_div]
    ring
  simp_rw [e, intervalIntegral.integral_const_mul]
  rw [← outerSoftJ, intervalIntegral.integral_mul_const, mul_comm,
    integral_ladderSoft_coefficient_eq]
theorem abs_ladderInner_centered_onShell_le {p q T : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hq1 : 1 ≤ q) (hT : 1 ≤ T) :
    let R := line3 1 p q T
    let E := fun la =>
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ladderInnerCenteredRemainder p q T la Y x
    let F := ∫ x in (0 : ℝ)..1, reg3 T (p ^ 2) (q ^ 2) x
    |ladderInnerLeading R p - ladderInnerLeading R q -
        (oneLoopF2 1 p - oneLoopF2 1 q) / 4 * photonTail R 0 +
      (E p - E q) +
      (ladderDeltaOne 1 p q - (outerSoftJ p - outerSoftJ q) + Real.log q / 2) * F| ≤
      67 / √T := by
  intro R E F
  have hpq := hp1.trans hq1
  have hT₀ := zero_lt_one.trans_le hT
  have hLead := abs_ladderInnerLeading_pv_sub_tail_le hp hpq hT₀
  have hRem : |E p - E q| ≤ 59 / √T := by
    calc
      _ ≤ |E p| + |E q| := abs_sub _ _
      _ ≤ (59 / 2) / √T + (59 / 2) / √T :=
        add_le_add (abs_integral_ladderInnerCenteredRemainder_le p hp hpq hT).2
          (abs_integral_ladderInnerCenteredRemainder_le q hp hpq hT).2
      _ = _ := by ring
  have ⟨hF₀, hF₁⟩ := integral_reg3_le hT₀ (sq_pos_of_pos hp)
    (pow_le_pow_left₀ hp.le hpq 2)
  have hSq := Real.sqrt_pos.2 hT₀
  have hST : √T ≤ T := by
    have h := Real.sqrt_le_sqrt hT
    rw [Real.sqrt_one] at h
    calc √T ≤ √T * √T := le_mul_of_one_le_right hSq.le h
         _ = T := Real.mul_self_sqrt hT₀.le
  have hSoft : |(ladderDeltaOne 1 p q - (outerSoftJ p - outerSoftJ q) + Real.log q / 2) * F| ≤
      2 / √T := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ F from hF₀)]
    refine (mul_le_mul (abs_ladderDeltaOne_sub_outerSoftJ_add_log_le hp hp1 hq1)
      hF₁ (show 0 ≤ F from hF₀) (by norm_num)).trans ?_
    calc
      (7 / 2 : ℝ) * (1 / (3 * T)) = (7 / 6) / T := by ring
      _ ≤ (7 / 6) / √T := div_le_div_of_nonneg_left (by norm_num) hSq hST
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hSq.le
  apply (abs_add_le _ _).trans
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hLead hRem)) hSoft).trans_eq ?_
  ring

end
end QED.ChainPilot.Cubic
end

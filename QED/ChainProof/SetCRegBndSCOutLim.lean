/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndGroups
public import QED.ChainProof.SetCKLamOut
import QED.ChainProof.SetCRegBndSCOutMasters
import QED.ChainProof.SetCRegBndSCOutRadial
import QED.ChainProof.SetCRegBndCornerInner
import QED.ChainProof.SetCRegBndPhotonLimit
import QED.ChainProof.SetCRegXFixedT
import QED.ChainProof.SetCKAXPos
import QED.ChainProof.SetCKRegCOut
import QED.ChainProof.SetCKLamOutS
import QED.TwoLoop.UnitSCCornerErr
import QED.TwoLoop.UnitSCLimitTotal
import QED.TwoLoop.UnitXCloseYXi
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The fixed spectral limit of the outer self-energy and corner placements

The heavy logarithm in the radial kernels combines with the mass counterterm.
The remaining radial integrals have the Stage K single-pole values.
-/

public section

open Real Set Filter Topology MeasureTheory
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainProof.SetCK
open QED.TwoLoop.UnitSCCorner QED.TwoLoop.UnitSCCornerMain
open QED.TwoLoop.UnitXClose (integral_triangle_eq_yxi)
open QED.TwoLoop.UnitXGraph (innerTriangle measurableSet_innerTriangle)

namespace QED.ChainProof.SetCRegDisp

private theorem scOut_bare_self_radial {T l Y x z : ℝ} (hT : 0 < T)
    (hy : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    selfDressedRadial (scOutPole T) true (l ^ 2) Y x z =
      selfAX (√T) l Y x (z + Y * (1 - Y)) := by
  let c := Y * (1 - Y)
  let a := z + c
  let w := a * (1 - x) / x
  let D := Y ^ 2 + a ^ 2 / (a + w) + l ^ 2 * (1 - Y)
  have hc : 0 < c := mul_pos hy.1 (sub_pos.mpr hy.2)
  have ha : 0 < a := add_pos hz hc
  have hw : 0 < w := div_pos (mul_pos ha (sub_pos.mpr hx.2)) hx.1
  have hd : 0 < D := by unfold D; positivity [hy.1, sub_pos.mpr hy.2]
  have harg := div_pos hd hw
  change selfDocDressed (scOutPole T) true (l ^ 2) Y a w * (a / x ^ 2) = _
  unfold selfAX
  change _ = QED.TwoLoop.UnitSCReduce.selfDocF Y a w (√T ^ 2) (l ^ 2) * (a / x ^ 2)
  rw [Real.sq_sqrt hT.le]
  congr 1
  simp only [selfDocDressed, ite_true]
  change -(selfDocA2 Y a w / w ^ 2) * deriv (scOutPole T) (D / w) +
    selfDocA1 Y a w / w * scOutPole T (D / w) = _
  rw [(scOut_pole_hasDeriv hT harg).deriv]
  unfold scOutPole
  rw [show D / w + T = (D + T * w) / w by field_simp [hw.ne']]
  unfold QED.TwoLoop.UnitSCReduce.selfDocF selfDocA1 selfDocA2
  have hD : D + T * w ≠ 0 := (add_pos hd (mul_pos hT hw)).ne'
  rw [show Y ^ 2 + (1 - Y) * l ^ 2 + a ^ 2 / (a + w) + T * w = D + T * w by
    unfold D
    ring]
  field_simp [hw.ne', hD, (add_pos ha hw).ne']
private theorem scOut_bare_corner_radial {T l y3 y4 x r : ℝ} (hT : 0 < T)
    (h3 : 0 < y3) (h4 : 0 < y4) (hy : y3 + y4 < 1) (hx : x ∈ Ioo 0 1)
    (hr : cornerLower y3 y4 x < r) :
    cornerDressedRadial (scOutPole T) true (l ^ 2) y3 y4 x r =
      cornerAX (√T) l y3 y4 x r := by
  let o := r - cornerG y3 y4
  let a := scOutCornerWidth y3 y4 x r
  let d := 1 - y3 - y4
  obtain ⟨_, ho, ha⟩ := corner_radial_widths h3 hy hx hr
  have ha' : 0 < a := ha
  have hd : 0 < d := by unfold d; linarith
  have hE := QED.TwoLoop.UnitSCReduce.gCE_pos ho h3 h4 ha hd
  let D := QED.TwoLoop.UnitSCReduce.gCE o y3 y4 a d + l ^ 2 * d
  have hD : 0 < D := add_pos_of_pos_of_nonneg hE (mul_nonneg (sq_nonneg _) hd.le)
  have harg := div_pos hD ha'
  change cornerTermDressed (scOutPole T) true (l ^ 2) o y3 y4 a d * (r / x ^ 2) = _
  unfold cornerAX
  change _ = QED.TwoLoop.UnitSCReduce.cornerTerm (√T ^ 2) (l ^ 2) o y3 y4 a d * (r / x ^ 2)
  rw [Real.sq_sqrt hT.le]
  congr 1
  simp only [cornerTermDressed, ite_true]
  change o * (-(QED.TwoLoop.UnitSCReduce.gCW o y3 y4 d *
      QED.TwoLoop.UnitSCReduce.gCM1 o (o / 2) y3 y4 a d /
      (2 * QED.TwoLoop.UnitSCReduce.gCU o y3 y4 a d ^ 6) / a ^ 2) *
      deriv (scOutPole T) (D / a) -
      QED.TwoLoop.UnitSCReduce.gCM2 o (o / 2) y3 y4 a d /
      (2 * QED.TwoLoop.UnitSCReduce.gCU o y3 y4 a d ^ 5) / a * scOutPole T (D / a)) = _
  rw [(scOut_pole_hasDeriv hT harg).deriv]
  unfold scOutPole
  rw [show D / a + T = (D + T * a) / a by field_simp [ha'.ne']]
  unfold QED.TwoLoop.UnitSCReduce.cornerTerm
  have hD' : D + T * a ≠ 0 := (add_pos hD (mul_pos hT ha)).ne'
  rw [show QED.TwoLoop.UnitSCReduce.gCE o y3 y4 a d + T * a + l ^ 2 * d = D + T * a by
    unfold D
    ring]
  have hU := QED.TwoLoop.UnitSCReduce.gCU_pos ho h3 h4 ha hd
  field_simp [ha'.ne', hD', hU.ne']
private theorem scOut_bare_self_slice {T a b Y x : ℝ} (hT : 0 < T) (ha : 0 < a)
    (hb : 0 < b) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    HasIoiInt (fun z => selfDressedRadial (scOutPole T) true (a ^ 2) Y x z -
      selfDressedRadial (scOutPole T) true (b ^ 2) Y x z)
      (selfGm (√T) a Y x - selfGm (√T) b Y x) := by
  exact (hasIoiInt_selfAX_sub_of_pos hY hx (ladderH_pos (sqrt_pos.2 hT) hx)
    (ladderInnerMass_pos one_pos ha (Ioo_subset_Icc_self hY))
    (ladderInnerMass_pos one_pos hb (Ioo_subset_Icc_self hY))).congr
    (fun z hz => by rw [scOut_bare_self_radial hT hY hx hz, scOut_bare_self_radial hT hY hx hz]) rfl
private theorem scOut_bare_corner_slice {T a b y3 y4 x : ℝ} (hT : 0 < T) (h3 : 0 < y3)
    (h4 : 0 < y4) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1)
    (hm₁ : cornerMass (√T) a y3 y4 ≠ 0) (hm₂ : cornerMass (√T) b y3 y4 ≠ 0) :
    IntegrableOn (fun r => cornerDressedRadial (scOutPole T) true (a ^ 2) y3 y4 x r -
      cornerDressedRadial (scOutPole T) true (b ^ 2) y3 y4 x r) (Ioi (cornerLower y3 y4 x)) ∧
    scOutCornerRaw (scOutPole T) a b y3 y4 x =
      cornerGm (√T) a y3 y4 x - cornerGm (√T) b y3 y4 x := by
  let β := cornerLower y3 y4 x
  let f := fun r => cornerAX (√T) a y3 y4 x r - cornerAX (√T) b y3 y4 x r
  have h (l : ℝ) : 0 < cornerMass (√T) l y3 y4 + β * (ladderInnerMass 1 (√T) x / x) := by
    have hp : 0 < (y3 + y4) ^ 2 := sq_pos_of_pos (add_pos h3 h4)
    have hβ : y3 * y4 * x / (1 - x) ≤ β := le_max_right _ _
    have hd := sub_pos.mpr hY
    have hx' := sub_pos.mpr hx.2
    have e : y3 * y4 * T ≤ β * ((1 - x) * T / x) := by
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hβ (by positivity [hx.1]))
      field_simp [hx.1.ne', hx'.ne']
    have eh : ladderInnerMass 1 (√T) x / x = x + (1 - x) * T / x := by
      simp only [ladderInnerMass, one_pow, mul_one, sq_sqrt hT.le, add_div]
      rw [pow_two, mul_div_cancel_right₀ _ hx.1.ne']
    rw [eh]
    unfold cornerMass
    rw [sq_sqrt hT.le, mul_comm T (y3 * y4), mul_add]
    have hβ0 : 0 ≤ β := (cornerG_pos h3 hY).le.trans (le_max_left _ _)
    have h' := mul_nonneg hβ0 hx.1.le
    have hl := mul_nonneg hd.le (sq_nonneg l)
    linarith only [hp, e, h', hl]
  have i := scOut_corner_bare_master h3 hY hx (ladderH_pos (sqrt_pos.2 hT) hx) hm₁ hm₂ (h a) (h b)
  have he (r : ℝ) (hr : r ∈ Ioi β) :
      f r = cornerDressedRadial (scOutPole T) true (a ^ 2) y3 y4 x r -
        cornerDressedRadial (scOutPole T) true (b ^ 2) y3 y4 x r := by
    rw [scOut_bare_corner_radial hT h3 h4 hY hx hr, scOut_bare_corner_radial hT h3 h4 hY hx hr]
  have i' : HasIoiInt (fun z => f (z + β))
      (cornerGm (√T) a y3 y4 x - cornerGm (√T) b y3 y4 x) := i
  refine ⟨((integrableOn_Ioi_shift_iff f β).2 i'.1).congr_fun he measurableSet_Ioi, ?_⟩
  unfold scOutCornerRaw
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => (he r hr).symm), integral_Ioi_shift]
  exact i'.2

private theorem scOut_ct_integrable {l : ℝ} (hl : 0 < l) (K V : ℝ) :
    IntervalIntegrable (fun Y => regOutCtF K V (ladderInnerMass 1 l Y) Y) volume 0 1 := by
  have H := continuousOn_logMass (μ := l) hl
  have H' : ContinuousOn (fun Y => Y ^ 2 * (2 - Y) / (2 * ladderInnerMass 1 l Y))
      (Icc 0 1) :=
    (show Continuous (fun Y : ℝ => Y ^ 2 * (2 - Y)) by fun_prop).continuousOn.div
      (by unfold ladderInnerMass; fun_prop)
      (fun Y hy => (mul_pos two_pos (ladderInnerMass_pos one_pos hl hy)).ne')
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  exact ((((show Continuous (fun Y : ℝ => (1 - 2 * Y) / 2) by fun_prop).continuousOn.mul H
    ).add H').const_mul K).add
    ((((show Continuous (fun Y : ℝ => 1 - Y / 2) by fun_prop).continuousOn
      |>.mul H).add H').const_mul V)

private theorem scOut_bare_self_stage {T a b : ℝ} (hT : 0 < T) (ha : 0 < a) (ha1 : a ^ 2 ≤ 1)
    (hb : 1 ≤ b) :
    2 * (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scOutSelfRaw (scOutPole T) a b Y x) -
      scMassCt a b * selfVm (√T) = scOutSReg T a b := by
  let V := selfVm (√T)
  let K := selfVk (√T)
  let G := fun Y : ℝ => ∫ x in (0 : ℝ)..1, selfGm (√T) a Y x - selfGm (√T) b Y x
  let F := fun l Y => regOutCtF K V (ladderInnerMass 1 l Y) Y
  have E : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1,
      scOutSelfRaw (scOutPole T) a b Y x) = ∫ Y in (0 : ℝ)..1, G Y := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun Y hy => ?_
    unfold G
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx =>
      (scOut_bare_self_slice hT ha (zero_lt_one.trans_le hb) hy hx).2
  have hf (l : ℝ) (hl : 0 < l) : IntervalIntegrable (F l) volume 0 1 :=
    scOut_ct_integrable hl K V
  have hi : IntervalIntegrable G volume 0 1 := by
    have h₁ := intervalIntegrable_integral_scOutRegS hT ha1
    have h₂ := lamOutSInt_intervalIntegrable_Lam hT hb
    have hbr : IntervalIntegrable (fun Y => ∫ x in (0 : ℝ)..1,
      selfGm (√T) b Y x + selfK2 Y x / hOut T x ^ 2) volume 0 1 := by
      -- Use an existing integrability result for the full bracket and subtract the counterterms.
      refine (h₂.sub (hf b (zero_lt_one.trans_le hb))).congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc,
        ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with Y hy hY1
      rw [uIoc_of_le zero_le_one] at hy
      have hM := ladderInnerMass_pos one_pos (zero_lt_one.trans_le hb) (Ioc_subset_Icc_self hy)
      unfold lamOutSInt F K V
      rw [← regOutCt_eq (selfVk_add_selfVm_add_oneLoopF2 (sqrt_pos.2 hT)) hM.ne']
      ring
    refine (h₁.sub hbr).congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc,
        ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with Y hy hY1
    rw [uIoc_of_le zero_le_one] at hy
    have hy' : Y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hY1⟩
    have il := (intervalIntegrable_scOutRegS hT ha1 hy').1
    have iL := lamOutS_intervalIntegrable_Lam hT hb hy'
    change ((∫ x in (0 : ℝ)..1, scOutRegS T a Y x) -
      ∫ x in (0 : ℝ)..1, selfGm (√T) b Y x + selfK2 Y x / hOut T x ^ 2) = G Y
    rw [← intervalIntegral.integral_sub il iL]
    exact intervalIntegral.integral_congr fun x _ => by unfold scOutRegS; ring
  have e : scOutSReg T a b = 2 * ∫ Y in (0 : ℝ)..1, (G Y + (F a Y - F b Y)) := by
    unfold scOutSReg
    congr 1
    refine intervalIntegral.integral_congr fun Y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hMa := ladderInnerMass_pos one_pos ha hy
    have hMb := ladderInnerMass_pos one_pos (zero_lt_one.trans_le hb) hy
    dsimp only [F, G, K, V]
    rw [← regOutCt_eq (selfVk_add_selfVm_add_oneLoopF2 (sqrt_pos.2 hT)) hMa.ne',
      ← regOutCt_eq (selfVk_add_selfVm_add_oneLoopF2 (sqrt_pos.2 hT)) hMb.ne']
    unfold ladderCtBracket
    ring
  rw [E, e, intervalIntegral.integral_add hi ((hf a ha).sub (hf b (zero_lt_one.trans_le hb))),
    intervalIntegral.integral_sub (hf a ha) (hf b (zero_lt_one.trans_le hb))]
  simp only [F, scOut_ct_bracket ha, scOut_ct_bracket (zero_lt_one.trans_le hb),
    scMassCt_eq ha (zero_lt_one.trans_le hb), one_mul]
  change _ - _ * V = _
  ring

private theorem scOut_bare_corner_stage {T a b : ℝ} (hT : 0 < T)
    (hI : IntegrableOn (fun y : ℝ × ℝ => ∫ x in Ioo (0 : ℝ) 1,
        scOutCornerRaw (scOutPole T) a b y.1 y.2 x) innerTriangle) :
    2 * (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw (scOutPole T) a b y.1 y.2 x) =
      scOutCReg T a b := by
  rw [scOutCReg, integral_triangle_eq_yxi hI, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun Y hy => ?_
  let f := fun y => ∫ x in (0 : ℝ)..1, cornerGm (√T) a y (Y - y) x - cornerGm (√T) b y (Y - y) x
  change _ = ∫ y in (0 : ℝ)..Y, f y
  rw [← show Y * (∫ ξ in (0 : ℝ)..1, f (Y * ξ)) = ∫ y in (0 : ℝ)..Y, f y by
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f Y,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hae : ∀ᵐ ξ ∂volume.restrict (Ioo (0 : ℝ) 1),
      cornerMass (√T) a (Y * ξ) (Y - Y * ξ) ≠ 0 ∧ cornerMass (√T) b (Y * ξ) (Y - Y * ξ) ≠ 0 := by
    have h (l : ℝ) : ∀ᵐ ξ ∂volume, cornerMass (√T) l (Y * ξ) (Y - Y * ξ) ≠ 0 := by
      have hc : Y ^ 2 + (1 - Y) * l ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hy.1)
          (mul_nonneg (sub_pos.mpr hy.2).le (sq_nonneg _))).ne'
      have hfin := regMass_zero_finite (t := T) (Y := Y) hc
      have e (u : ℝ) := regMass_eq (lam := l) (Y := Y) (y3 := u) hT.le
      have hfin' : {u : ℝ | cornerMass (√T) l u (Y - u) = 0}.Finite := by
        convert hfin using 1
        ext u
        change _ = 0 ↔ _ = 0
        rw [e]
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact (hfin'.preimage (show Function.Injective (fun x : ℝ => Y * x) from
        mul_right_injective₀ hy.1.ne').injOn).measure_zero _
    exact ae_restrict_of_ae ((h a).and (h b))
  apply integral_congr_ae
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with ξ hM hx
  have h3 := mul_pos hy.1 hx.1
  have h4 : 0 < Y - Y * ξ := sub_pos.mpr (mul_lt_of_lt_one_right hy.1 hx.2)
  have eb : Y * (1 - ξ) = Y - Y * ξ := by ring
  have hY : Y * ξ + (Y - Y * ξ) < 1 := by linarith only [hy.2]
  rw [eb]
  congr 1
  unfold f
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx =>
    (scOut_bare_corner_slice hT h3 h4 hY hx hM.1 hM.2).2

private noncomputable abbrev scOutXMeasure : Measure ℝ := volume.restrict (Ioo 0 1)
private noncomputable abbrev scOutSMeasure : Measure (ℝ × ℝ) :=
  scOutXMeasure.prod scOutXMeasure
private noncomputable abbrev scOutCMeasure : Measure ((ℝ × ℝ) × ℝ) :=
  (volume.restrict innerTriangle).prod scOutXMeasure

private noncomputable def scOutSCoeff (R : ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  selfOuterPhotonSlice R u.1 u.2 (shellArg 1 u.2)

private noncomputable def scOutCCoeff (R : ℝ → ℝ) (u : (ℝ × ℝ) × ℝ) : ℝ :=
  u.2 ^ 2 / 2 * R (shellArg 1 u.2)

private theorem scOut_coeff_meas (R : ℝ → ℝ) (hR : Measurable R) :
    Measurable (scOutSCoeff R) ∧ Measurable (scOutCCoeff R) := by
  have hd := measurable_deriv R
  unfold scOutSCoeff scOutCCoeff selfOuterPhotonSlice shellArg QED.TwoLoop.UnitVPLink.photonVar
  exact ⟨by fun_prop, by fun_prop⟩

private theorem scOut_coeff_dressed {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T) :
    let R := vpPhotonT 1 a b T
    Integrable (scOutSCoeff R) scOutSMeasure ∧ Integrable (scOutCCoeff R) scOutCMeasure ∧
    (∫ u, scOutSCoeff R u ∂scOutSMeasure) + (∫ u, scOutCCoeff R u ∂scOutCMeasure) =
      3 * vpInsertW T (a ^ 2) (b ^ 2) / 4 := by
  intro R
  have hR : Measurable R := (measurable_vpPhotonT 1 a b).comp
    (measurable_const.prodMk measurable_id)
  obtain ⟨hS, eS⟩ := integral_selfOuterPhotonSlice_coefficient ha hab hT
  change Integrable (scOutSCoeff R) scOutSMeasure at hS
  have hi : IntegrableOn (fun x : ℝ => x ^ 2 * R (shellArg 1 x)) (Ioo 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1 / T) (by simp)
      ((show Measurable (fun x : ℝ => x ^ 2 * R (shellArg 1 x)) by
        unfold shellArg QED.TwoLoop.UnitVPLink.photonVar
        fun_prop).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs := scOut_shell_pos hx
    have h := vpPhotonT_le_single one_pos ha hab hT hs.le
    rw [one_pow, mul_one] at h
    change R (shellArg 1 x) ≤ _ at h
    have hn : 0 ≤ R (shellArg 1 x) := vpPhotonT_nonneg ha (ha.trans_le hab) hT one_pos hs.le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hn)]
    exact (mul_le_of_le_one_left hn (pow_le_one₀ hx.1.le hx.2.le)).trans
      (h.trans (one_div_le_one_div_of_le hT (le_add_of_nonneg_left hs.le)))
  have : IsFiniteMeasure (volume.restrict innerTriangle) :=
    ⟨by simpa using QED.TwoLoop.UnitSCCorner.volume_innerTriangle_lt_top⟩
  have hC : Integrable (scOutCCoeff R) scOutCMeasure := by
    refine ((hi.div_const 2).comp_snd (volume.restrict innerTriangle)).congr ?_
    exact ae_of_all _ fun u => by unfold scOutCCoeff; ring
  refine ⟨hS, hC, ?_⟩
  change (∫ u, scOutSCoeff R u ∂scOutSMeasure) =
      (3 * (∫ x in (0 : ℝ)..1, x * deriv (fun s => s * R s) (shellArg 1 x)) -
        ∫ x in (0 : ℝ)..1, x ^ 2 * R (shellArg 1 x)) / 4 at eS
  rw [← vpInsertW_eq_dressed_deriv ha (ha.trans_le hab) hT] at eS
  rw [eS, integral_prod _ hC]
  have eC : (∫ u in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCCoeff R (u, x)) =
      (∫ x in (0 : ℝ)..1, x ^ 2 * R (shellArg 1 x)) / 4 := by
    simp only [scOutCCoeff, div_mul_eq_mul_div, integral_div]
    rw [integral_corner_const_triangle, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    ring
  change _ + (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCCoeff R (y, x)) = _
  rw [eC]
  ring

private theorem scOut_coeff_pole {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    let R := scOutPole T
    Integrable (scOutSCoeff R) scOutSMeasure ∧ Integrable (scOutCCoeff R) scOutCMeasure ∧
    (∫ u, scOutSCoeff R u ∂scOutSMeasure) + (∫ u, scOutCCoeff R u ∂scOutCMeasure) =
      3 * selfVm (√T) / 4 := by
  intro R
  let Q := fun p : ℝ × ℝ => vpPhotonT 1 (p.1 / m) (p.2 / m) T
  have hSdom {R₁ : ℝ → ℝ}
      (h : ∀ s > 0, |R₁ s| ≤ 2 / (s + T) ∧ s * |deriv R₁ s| ≤ 4 / (s + T))
      {u : ℝ × ℝ} (hu : u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1) :
      ‖scOutSCoeff R₁ u‖ ≤ 10 / T := by
    have hs := scOut_shell_pos hu.2
    obtain ⟨h₁, h₂⟩ := h _ hs
    rw [Real.norm_eq_abs]
    exact (scOut_self_slice_bound hT hu.1 hu.2 le_rfl h₁ h₂).trans
      ((div_le_div_of_nonneg_right (by linarith only [pow_le_one₀ hu.2.1.le hu.2.2.le (n := 2)])
        (add_pos hs hT).le).trans (div_le_div_of_nonneg_left (by norm_num) hT
        (le_add_of_nonneg_left hs.le)))
  have hCdom {R₁ : ℝ → ℝ} (h : ∀ s > 0, |R₁ s| ≤ 2 / (s + T))
      {u : (ℝ × ℝ) × ℝ} (hu : u.2 ∈ Ioo (0 : ℝ) 1) : ‖scOutCCoeff R₁ u‖ ≤ 1 / T := by
    have hs := scOut_shell_pos hu
    unfold scOutCCoeff
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u.2 ^ 2 / 2)]
    have b := h _ hs
    calc
      _ ≤ u.2 ^ 2 / 2 * (2 / (shellArg 1 u.2 + T)) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = u.2 ^ 2 * (1 / (shellArg 1 u.2 + T)) := by ring
      _ ≤ 1 / (shellArg 1 u.2 + T) :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu.1.le hu.2.le)
      _ ≤ _ := one_div_le_one_div_of_le hT (le_add_of_nonneg_left hs.le)
  have hQ (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.1 < 1 ∧ 1 < p.2) (s : ℝ) (hs : 0 < s) :
      |Q p s| ≤ 2 / (s + T) ∧ s * |deriv (Q p) s| ≤ 4 / (s + T) := by
    have ha := div_pos hp.1 hm
    have hab := div_le_div_of_nonneg_right (hp.2.1.le.trans hp.2.2.le) hm.le
    have h := vpPhotonT_le_single one_pos ha hab hT hs.le
    have hd := mul_abs_deriv_vpPhotonT_le one_pos ha hab hT hs
    simp only [one_pow, mul_one] at h hd
    change Q p s ≤ _ at h
    rw [abs_of_nonneg (show 0 ≤ Q p s from
      vpPhotonT_nonneg ha (ha.trans_le hab) hT one_pos hs.le)]
    exact ⟨h.trans (div_le_div_of_nonneg_right (by norm_num) (add_pos hs hT).le),
      hd.trans (div_le_div_of_nonneg_right (by norm_num) (add_pos hs hT).le)⟩
  have hSM : ∀ᵐ u ∂scOutSMeasure, u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1 := by
    unfold scOutSMeasure scOutXMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hCM : ∀ᵐ u ∂scOutCMeasure, u.2 ∈ Ioo (0 : ℝ) 1 := by
    unfold scOutCMeasure scOutXMeasure
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_innerTriangle.prod measurableSet_Ioo)).mono fun _ h => h.2
  have iS : Integrable (fun _ : ℝ × ℝ => (10 / T : ℝ)) scOutSMeasure := by
    apply integrable_const
  have iC : Integrable (fun _ : (ℝ × ℝ) × ℝ => (1 / T : ℝ)) scOutCMeasure := by
    have : IsFiniteMeasure (volume.restrict innerTriangle) :=
      ⟨by simpa using QED.TwoLoop.UnitSCCorner.volume_innerTriangle_lt_top⟩
    exact integrable_const _
  have eR : Measurable R := by unfold R scOutPole; fun_prop
  have hmQ (p : ℝ × ℝ) : Measurable (Q p) :=
    (measurable_vpPhotonT 1 (p.1 / m) (p.2 / m)).comp (measurable_const.prodMk measurable_id)
  have hS : Tendsto (fun p => ∫ u, scOutSCoeff (Q p) u ∂scOutSMeasure) scOutFilter
      (𝓝 (∫ u, scOutSCoeff R u ∂scOutSMeasure)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun p => (scOut_coeff_meas _ (hmQ p)).1.aestronglyMeasurable) ?_ iS ?_
    · filter_upwards [eventually_regRange one_pos 1] with p hp
      exact hSM.mono fun _ hu => hSdom (hQ p hp) hu
    · filter_upwards [hSM] with u hu
      let s := shellArg 1 u.2
      have hs := scOut_shell_pos hu.2
      have h := tendsto_vpPhotonT_regulators hm hT hs (s := fun _ => s) tendsto_const_nhds
      have hd := tendsto_deriv_vpPhotonT_regulators hm hT hs (s := fun _ => s) tendsto_const_nhds
      have hD : deriv R s = -1 / (s + T) ^ 2 := (scOut_pole_hasDeriv hT hs).deriv
      change Tendsto _ _ (𝓝 (selfOuterPhotonSlice R u.1 u.2 s))
      unfold selfOuterPhotonSlice
      rw [hD]
      exact (h.const_mul _).add (hd.const_mul _)
  have hC : Tendsto (fun p => ∫ u, scOutCCoeff (Q p) u ∂scOutCMeasure) scOutFilter
      (𝓝 (∫ u, scOutCCoeff R u ∂scOutCMeasure)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun p => (scOut_coeff_meas _ (hmQ p)).2.aestronglyMeasurable) ?_ iC ?_
    · filter_upwards [eventually_regRange one_pos 1] with p hp
      exact hCM.mono fun _ hu => hCdom (fun s hs => (hQ p hp s hs).1) hu
    · filter_upwards [hCM] with u hu
      exact (tendsto_vpPhotonT_regulators hm hT (scOut_shell_pos hu)
        (s := fun _ => shellArg 1 u.2) tendsto_const_nhds).const_mul _
  refine ⟨iS.mono' (scOut_coeff_meas _ eR).1.aestronglyMeasurable
    (hSM.mono fun _ hu => hSdom (fun _ hs => scOut_pole_bounds hT hs) hu),
    iC.mono' (scOut_coeff_meas _ eR).2.aestronglyMeasurable
    (hCM.mono fun _ hu => hCdom (fun _ hs => (scOut_pole_bounds hT hs).1) hu), ?_⟩
  have hh := (tendsto_vpInsertW_regulators hm hT).const_mul 3 |>.div_const 4
  rw [scOut_mass_moment hT] at hh
  refine tendsto_nhds_unique (hS.add hC) (hh.congr' ?_)
  filter_upwards [scOut_eventual_masses hm] with p hp
  exact (scOut_coeff_dressed hp.1 (hp.2.1.trans hp.2.2) hT).2.2.symm

private theorem scOut_Q_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < p.2) (Y x : ℝ) {s : ℝ} (hs : 0 < s) :
    selfOuterPhotonSlice (scOutDelta m T p) Y x s =
      selfOuterPhotonSlice (vpPhotonT 1 (p.1 / m) (p.2 / m) T) Y x s -
        selfOuterPhotonSlice (scOutPole T) Y x s := by
  unfold selfOuterPhotonSlice
  rw [scOut_delta_deriv_eq hm hT hp hq hs, (scOut_pole_hasDeriv hT hs).deriv]
  unfold scOutDelta
  ring

private theorem scOut_self_radial_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < p.2) (l : ℝ)
    {Y x z : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    selfDressedRadial (scOutDelta m T p) true (l ^ 2) Y x z =
      selfDressedRadial (vpPhotonT 1 (p.1 / m) (p.2 / m) T) true (l ^ 2) Y x z -
        selfDressedRadial (scOutPole T) true (l ^ 2) Y x z := by
  let c := Y * (1 - Y)
  let A := ladderOuterShift l Y x
  let s := shellArg 1 x + A / (z + c)
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hA : 0 < A := by
    unfold A ladderOuterShift
    positivity [hY.1, hx.1, sub_pos.mpr hY.2, sub_pos.mpr hx.2]
  have hs : 0 < s := add_pos (scOut_shell_pos hx) (div_pos hA (add_pos hz hc))
  simp only [scOut_self_radial_form _ l hY hx hz]
  rw [scOut_Q_sub hm hT hp hq Y x hs]
  ring

private theorem scOut_corner_radial_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < p.2) (l : ℝ) {y3 y4 x r : ℝ}
    (h3 : 0 < y3) (hY : y3 + y4 < 1) (hx : x ∈ Ioo 0 1) (hr : cornerLower y3 y4 x < r) :
    cornerDressedRadial (scOutDelta m T p) true (l ^ 2) y3 y4 x r =
      cornerDressedRadial (vpPhotonT 1 (p.1 / m) (p.2 / m) T) true (l ^ 2) y3 y4 x r -
        cornerDressedRadial (scOutPole T) true (l ^ 2) y3 y4 x r := by
  obtain ⟨hr', -, hw⟩ := corner_radial_widths h3 hY hx hr
  let w := scOutCornerWidth y3 y4 x r
  let s := ((y3 + y4) ^ 2 + r * x + l ^ 2 * (1 - y3 - y4)) / w
  have hd : 0 < 1 - y3 - y4 := by linarith
  have hw' : 0 < w := hw
  have hs : 0 < s := by unfold s; positivity [hx.1]
  simp only [cornerDressedRadial_eq_coefficients _ true _ h3 hY hx hr, ite_true]
  have e := scOut_delta_deriv_eq hm hT hp hq hs
  have e' := (scOut_pole_hasDeriv hT hs).deriv
  unfold s w scOutCornerWidth at e e'
  rw [e, e']
  unfold scOutDelta
  ring

private theorem scOut_bare_self_integrable {T a b : ℝ} (hT : 0 < T) (ha : 0 < a) (ha1 : a ^ 2 ≤ 1)
    (hb : 1 ≤ b) :
    let G := fun Y x => scOutSelfRaw (scOutPole T) a b Y x
    (∀ Y ∈ Ioo (0 : ℝ) 1, IntegrableOn (G Y) (Ioo (0 : ℝ) 1)) ∧
      IntegrableOn (fun Y => ∫ x in Ioo (0 : ℝ) 1, G Y x) (Ioo (0 : ℝ) 1) := by
  intro G
  let F := fun l Y x => selfGm (√T) l Y x + selfK2 Y x / hOut T x ^ 2
  have h (Y : ℝ) (hy : Y ∈ Ioo 0 1) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      G Y x = F a Y x - F b Y x := by
    change scOutSelfRaw (scOutPole T) a b Y x = _
    rw [show scOutSelfRaw (scOutPole T) a b Y x = _ from
      (scOut_bare_self_slice hT ha (zero_lt_one.trans_le hb) hy hx).2]
    unfold F
    ring
  have hi (Y : ℝ) (hy : Y ∈ Ioo 0 1) :
      IntervalIntegrable (F a Y) volume 0 1 ∧ IntervalIntegrable (F b Y) volume 0 1 :=
    ⟨(intervalIntegrable_scOutRegS hT ha1 hy).1, lamOutS_intervalIntegrable_Lam hT hb hy⟩
  refine ⟨fun Y hy => IntegrableOn.congr_fun
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 ((hi Y hy).1.sub (hi Y hy).2))
    (fun x hx => (h Y hy x hx).symm) measurableSet_Ioo, ?_⟩
  have hb' : IntervalIntegrable (fun Y => ∫ x in (0 : ℝ)..1, F b Y x) volume 0 1 := by
    have H := lamOutSInt_intervalIntegrable_Lam hT hb
    let B := fun Y => regOutCtF (selfVk (√T)) (selfVm (√T)) (ladderInnerMass 1 b Y) Y
    have iB : IntervalIntegrable B volume 0 1 := scOut_ct_integrable (zero_lt_one.trans_le hb) _ _
    refine (H.sub iB).congr_uIoo fun Y hy => ?_
    rw [uIoo_of_le zero_le_one] at hy
    have hM := ladderInnerMass_pos one_pos (zero_lt_one.trans_le hb) (Ioo_subset_Icc_self hy)
    dsimp only [B, F, lamOutSInt, Pi.sub_apply]
    rw [← regOutCt_eq (selfVk_add_selfVm_add_oneLoopF2 (sqrt_pos.2 hT)) hM.ne']
    ring
  have ha' : IntervalIntegrable (fun Y => ∫ x in (0 : ℝ)..1, F a Y x) volume 0 1 :=
    intervalIntegrable_integral_scOutRegS hT ha1
  refine IntegrableOn.congr_fun
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (ha'.sub hb'))
    (fun Y hy => ?_) measurableSet_Ioo
  rw [setIntegral_congr_fun measurableSet_Ioo (h Y hy)]
  change ((∫ x in (0 : ℝ)..1, F a Y x) - ∫ x in (0 : ℝ)..1, F b Y x) = _
  rw [← intervalIntegral.integral_sub (hi Y hy).1 (hi Y hy).2,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private theorem scOut_group_compare (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {T : ℝ} (hT : 4 ≤ T) :
    ∀ᶠ p : ℝ × ℝ in scOutFilter,
      let a := p.1 / P.m
      let b := p.2 / P.m
      let Δ := scOutDelta P.m T p
      let W := vpInsertW T (a ^ 2) (b ^ 2)
      scOutKer P p.1 p.2 T - scMassCt a b * W =
        scOutReg T a b + 2 * ((∫ u, scOutSelf Δ a b u.1 u.2 ∂scOutSMeasure) +
          ∫ u, scOutCorner Δ a b u.1.1 u.1.2 u.2 ∂scOutCMeasure) +
          (3 * log b - scMassCt a b) * (W - selfVm (√T)) := by
  have ht : 0 < T := by linarith
  filter_upwards [eventually_xExact_mass_separation hm hT, scOut_eventual_masses hm,
    (scOut_self_delta hm ht).1, (scOut_corner_delta hm (by linarith)).1] with p hp hp' hS hC
  dsimp only
  let a := p.1 / P.m
  let b := p.2 / P.m
  let D := scOutDelta P.m T p
  let R := vpPhotonT 1 a b T
  let B := scOutPole T
  have ha : 0 < a := hp'.1
  have hb : 1 ≤ b := hp'.2.2
  have hab : a ≤ b := hp'.2.1.trans hb
  have hp0 := hp.1
  have hpq := hp.2.1
  have hq0 := hp0.trans hpq
  have ha1 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le hp'.2.1
  have hpT : a ^ 2 ≠ T := by dsimp only [a]; linarith only [hp.2.2.1, ht]
  have hqT : b ^ 2 ≠ T := by dsimp only [b]; linarith only [hp.2.2.2, ht]
  obtain ⟨iSR, iCR, eR⟩ := scOut_coeff_dressed ha hab ht
  obtain ⟨iSB, iCB, eB⟩ := scOut_coeff_pole hm ht
  let JS := fun u : ℝ × ℝ => scOutSelf D a b u.1 u.2
  let JC := fun u : (ℝ × ℝ) × ℝ => scOutCorner D a b u.1.1 u.1.2 u.2
  let LS := fun u => 2 * log b * (scOutSCoeff R u - scOutSCoeff B u)
  let LC := fun u => 2 * log b * (scOutCCoeff R u - scOutCCoeff B u)
  have iS : Integrable (fun u => JS u + LS u) scOutSMeasure :=
    hS.add ((iSR.sub iSB).const_mul _)
  have iC : Integrable (fun u => JC u + LC u) scOutCMeasure :=
    hC.add ((iCR.sub iCB).const_mul _)
  have hTermS (Y x : ℝ) (hy : Y ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
      scOutSelfRaw R a b Y x = scOutSelfRaw B a b Y x + (JS (Y, x) + LS (Y, x)) := by
    have iR := (integral_selfOuter_radial_eq ha hab ht hy hx).1
    have iB := (scOut_bare_self_slice ht ha (zero_lt_one.trans_le hb) hy hx).1
    have hr : scOutSelfRaw D a b Y x = scOutSelfRaw R a b Y x - scOutSelfRaw B a b Y x := by
      unfold scOutSelfRaw
      rw [← integral_sub iR iB]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [scOut_self_radial_sub hm ht hp0 hq0 a hy hx hz,
        scOut_self_radial_sub hm ht hp0 hq0 b hy hx hz]
      ring
    unfold JS LS scOutSelf scOutSCoeff
    rw [hr, scOut_Q_sub hm ht hp0 hq0 Y x (scOut_shell_pos hx)]
    ring
  obtain ⟨iBS, iBS'⟩ := scOut_bare_self_integrable ht ha ha1 hb
  have eS :
      (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scOutSelfRaw R a b Y x) =
        (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scOutSelfRaw B a b Y x) +
          ∫ u, JS u + LS u ∂scOutSMeasure := by
    rw [integral_prod _ iS, ← integral_add iBS' iS.integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [iS.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with Y hi hy
    rw [← integral_add (iBS Y hy) hi]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => hTermS Y x hy hx
  obtain ⟨iRC, iRC', e4⟩ := uBDT_corner_radial_integrable P he hm true true hp0 hpq ht hpT hqT
  let J := fun (y : ℝ × ℝ) x => scOutCornerRaw R a b y.1 y.2 x
  have iRC1 : ∀ᵐ y ∂volume.restrict innerTriangle, IntegrableOn (J y) (Ioo (0 : ℝ) 1) :=
    iRC.mono fun _ hy => hy.2
  have iRC2 : IntegrableOn (fun y => ∫ x in Ioo (0 : ℝ) 1, J y x) innerTriangle := iRC'
  have hTermC : ∀ᵐ y ∂volume.restrict innerTriangle, ∀ᵐ x ∂scOutXMeasure,
      scOutCornerRaw B a b y.1 y.2 x = J y x - (JC (y, x) + LC (y, x)) := by
    filter_upwards [iRC, ae_restrict_mem measurableSet_innerTriangle] with y hi hy
    filter_upwards [hi.1, ae_restrict_mem measurableSet_Ioo] with x iR hx
    obtain ⟨h3, h4, hY⟩ := hy
    have iB := (scOut_corner_formula ht (R := B) (by unfold B scOutPole; fun_prop)
      (fun _ hs => scOut_pole_bounds ht hs) (fun u hu => by
        unfold B scOutPole
        fun_prop (disch := positivity)) ha hp'.2.1 hb h3 h4 hY hx).1
    have hr : scOutCornerRaw D a b y.1 y.2 x =
        scOutCornerRaw R a b y.1 y.2 x - scOutCornerRaw B a b y.1 y.2 x := by
      unfold scOutCornerRaw
      rw [← integral_sub iR iB]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [scOut_corner_radial_sub hm ht hp0 hq0 a h3 hY hx hr,
        scOut_corner_radial_sub hm ht hp0 hq0 b h3 hY hx hr]
      ring
    unfold JC LC scOutCorner scOutCCoeff J
    rw [hr]
    unfold D scOutDelta
    ring
  have hCint : (fun y => ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw B a b y.1 y.2 x) =ᵐ[
      volume.restrict innerTriangle] fun y =>
        (∫ x in Ioo (0 : ℝ) 1, J y x) - ∫ x in Ioo (0 : ℝ) 1, JC (y, x) + LC (y, x) := by
    filter_upwards [hTermC, iRC1, iC.prod_right_ae] with y he hi hc
    rw [← integral_sub hi hc]
    exact integral_congr_ae he
  have eC :
      (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw R a b y.1 y.2 x) =
        (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw B a b y.1 y.2 x) +
          ∫ u, JC u + LC u ∂scOutCMeasure := by
    rw [integral_congr_ae hCint, integral_sub iRC2 iC.integral_prod_left, integral_prod _ iC]
    ring
  have iBC : IntegrableOn (fun y : ℝ × ℝ => ∫ x in Ioo (0 : ℝ) 1,
      scOutCornerRaw B a b y.1 y.2 x) innerTriangle :=
    (iRC2.sub iC.integral_prod_left).congr hCint.symm
  have e6 := uBDT_self_eq_integral_selfDressedRadial P he hm true true hp0 hpq ht hpT hqT
  have e10 := uBDT_self_eq_integral_selfDressedRadial P he hm false true hp0 hpq ht hpT hqT
  have e9 := uBDT_corner_eq_integral_cornerDressedRadial P he hm false true hp0 hpq ht hpT hqT
  change kerNorm P (uBDT P 6 p.1 p.2 T) = _ at e6
  change kerNorm P (uBDT P 10 p.1 p.2 T) = _ at e10
  change kerNorm P (uBDT P 4 p.1 p.2 T) = _ at e4
  change kerNorm P (uBDT P 9 p.1 p.2 T) = _ at e9
  have e : scOutKer P p.1 p.2 T =
      2 * (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scOutSelfRaw R a b Y x) +
      2 * (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw R a b y.1 y.2 x) := by
    have er (z w : ℂ) : kerNorm P (z + w) = kerNorm P z + kerNorm P w := by
      simp only [kerNorm, mul_add, Complex.add_re]
    rw [scOutKer, er, er, er, e4, e6, e9, e10]
    dsimp only [scOutSelfRaw, scOutCornerRaw, R, a, b]
    ring
  rw [e, eS, eC, scOutReg, ← scOut_bare_self_stage ht ha ha1 hb, ← scOut_bare_corner_stage ht iBC]
  have iJS : Integrable JS scOutSMeasure := hS
  have iJC : Integrable JC scOutCMeasure := hC
  have iLS : Integrable LS scOutSMeasure := (iSR.sub iSB).const_mul _
  have iLC : Integrable LC scOutCMeasure := (iCR.sub iCB).const_mul _
  have eLS : (∫ u, LS u ∂scOutSMeasure) =
      2 * log b * ((∫ u, scOutSCoeff R u ∂scOutSMeasure) -
        ∫ u, scOutSCoeff B u ∂scOutSMeasure) := by
    unfold LS
    rw [integral_const_mul, integral_sub iSR iSB]
  have eLC : (∫ u, LC u ∂scOutCMeasure) =
      2 * log b * ((∫ u, scOutCCoeff R u ∂scOutCMeasure) -
        ∫ u, scOutCCoeff B u ∂scOutCMeasure) := by
    unfold LC
    rw [integral_const_mul, integral_sub iCR iCB]
  rw [integral_add iJS iLS, integral_add iJC iLC, eLS, eLC]
  let W := vpInsertW T (a ^ 2) (b ^ 2)
  change _ - scMassCt a b * W =
    _ + 2 * ((∫ u, JS u ∂scOutSMeasure) + ∫ u, JC u ∂scOutCMeasure) +
      (3 * log b - scMassCt a b) * (W - selfVm (√T))
  change (∫ u, scOutSCoeff R u ∂scOutSMeasure) + (∫ u, scOutCCoeff R u ∂scOutCMeasure) = _ at eR
  change (∫ u, scOutSCoeff B u ∂scOutSMeasure) + (∫ u, scOutCCoeff B u ∂scOutCMeasure) = _ at eB
  have hh : 3 * log b * (W - selfVm (√T)) = 4 * log b *
      (((∫ u, scOutSCoeff R u ∂scOutSMeasure) + ∫ u, scOutCCoeff R u ∂scOutCMeasure) -
       ((∫ u, scOutSCoeff B u ∂scOutSMeasure) + ∫ u, scOutCCoeff B u ∂scOutCMeasure)) := by
    rw [eR, eB]
    unfold W
    ring
  change _ = ((2 * (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, scOutSelfRaw B a b Y x) -
    scMassCt a b * selfVm (√T)) +
    2 * (∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, scOutCornerRaw B a b y.1 y.2 x)) + _ + _
  linear_combination -hh

/-- At fixed spectral mass the outer placements and mass subtraction have the Stage K limit. -/
theorem tendsto_scOutKer_ct (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    {T : ℝ} (hT : 4 ≤ T) :
    Tendsto (fun p : ℝ × ℝ => scOutKer P₀ p.1 p.2 T -
        scMassCt (p.1 / P₀.m) (p.2 / P₀.m) * vpInsertW T ((p.1 / P₀.m) ^ 2) ((p.2 / P₀.m) ^ 2))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (scOutS T + scOutC T)) := by
  have ht : 0 < T := by linarith
  obtain ⟨ha, hb⟩ := scOut_mass_filters hm
  have hR := (tendsto_scOutReg ht).comp (ha.prodMk hb)
  have hS := (scOut_self_delta hm ht).2
  have hC := (scOut_corner_delta hm (by linarith : 1 ≤ T)).2
  have hW := tendsto_vpInsertW_regulators hm ht
  rw [scOut_mass_moment ht] at hW
  have hW' := hW.sub (tendsto_const_nhds (x := selfVm (√T)))
  have h := (hR.add ((hS.add hC).const_mul 2)).add
    ((tendsto_scMassCt_sub_log hm).neg.mul hW')
  simp only [add_zero, mul_zero, sub_self] at h
  refine h.congr' ?_
  filter_upwards [scOut_group_compare P₀ he hm hT] with p hp
  rw [hp]
  dsimp only [Function.comp_apply, Pi.neg_apply, Function.uncurry, scOutSMeasure,
    scOutCMeasure, scOutXMeasure]
  ring

end QED.ChainProof.SetCRegDisp

end

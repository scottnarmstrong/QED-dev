/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndSelfRadial
public import QED.ChainProof.SetCRegBndSCMass
public import QED.ChainProof.SetCRegBndLadderFrame

/-!
# The outer self-energy placements after the heavy-log subtraction

The reciprocal radial variable isolates the heavy logarithm. Its coefficient
uses the dressed derivative identity of `QED/ChainProof/SetCRegBndSCMass.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace QED.ChainProof.SetCRegDisp

open QED.WickModel (Params)
open QED.TwoLoop.UnitSCLimit (selfK1 selfK2)
open QED.TwoLoop.UnitVPLink (photonVar photonD)

/-- The factor left by the two outer electron width powers. -/
noncomputable def selfOuterRadialCorrection (R : ℝ → ℝ) (la Y x z : ℝ) : ℝ :=
  let c := Y * (1 - Y)
  let a := z + c
  ((1 - c / a) ^ 2 - 1) *
    (selfOuterPhotonSlice R Y x (shellArg 1 x + ladderOuterShift la Y x / a) / a)

private theorem selfOuter_radial_form (R : ℝ → ℝ) (la : ℝ)
    {Y x z : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    let a := z + Y * (1 - Y)
    selfDressedRadial R true (la ^ 2) Y x z =
      (1 - Y * (1 - Y) / a) ^ 2 *
        (selfOuterPhotonSlice R Y x (shellArg 1 x + ladderOuterShift la Y x / a) / a) := by
  intro a
  rw [selfDressedRadial_eq R true (la ^ 2) hY hx hz]
  let d := 1 - Y
  let v := a * (1 - x) / x
  have ha : 0 < a := add_pos hz (mul_pos hY.1 (sub_pos.mpr hY.2))
  have he := sub_pos.mpr hx.2
  have es : (Y ^ 2 + a * x + la ^ 2 * d) / v =
      shellArg 1 x + ladderOuterShift la Y x / a := by
    unfold shellArg photonVar ladderOuterShift
    rw [one_pow, one_mul]
    dsimp only [v, d]
    field_simp [ha.ne', hx.1.ne', he.ne']
    ring
  simp only [ite_true]
  change (1 - Y * d / a) ^ 2 *
    (selfK1 Y x / v * R ((Y ^ 2 + a * x + la ^ 2 * d) / v) -
      a * selfK2 Y x / v ^ 2 * deriv R ((Y ^ 2 + a * x + la ^ 2 * d) / v)) = _
  rw [es]
  congr 1
  unfold selfOuterPhotonSlice selfK1 selfK2
  generalize R (shellArg 1 x + ladderOuterShift la Y x / a) = r
  generalize deriv R (shellArg 1 x + ladderOuterShift la Y x / a) = dr
  dsimp only [v]
  field_simp [ha.ne', hx.1.ne', he.ne']
  ring

private theorem selfOuter_shift_pos (la : ℝ) {Y x : ℝ}
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    0 < ladderOuterShift la Y x := by
  unfold ladderOuterShift
  positivity [hY.1, hx.1, sub_pos.mpr hY.2, sub_pos.mpr hx.2]

private theorem selfOuter_slice_contDiffAt {p q T Y x s : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hs : 0 < s) :
    ContDiffAt ℝ 1 (selfOuterPhotonSlice (vpPhotonT 1 p q T) Y x) s := by
  let R := vpPhotonT 1 p q T
  let D := fun v : ℝ => R v *
    (2 * (p ^ 2 / (v + p ^ 2)) - 2 * (v / (v + q ^ 2)) - v / (v + T)) / v
  have hR : ContDiffAt ℝ 1 R s := by
    unfold R vpPhotonT photonD
    fun_prop (disch := positivity)
  have hD : ContDiffAt ℝ 1 D s := by
    unfold D
    fun_prop (disch := positivity)
  have hEq : deriv R =ᶠ[nhds s] D := by
    filter_upwards [Ioi_mem_nhds hs] with v hv
    simpa only [D, R, one_pow, mul_one] using
      (hasDerivAt_vpPhotonT one_pos hp (hp.trans_le hpq) hT hv).deriv
  have hD' : ContDiffAt ℝ 1 (deriv R) s := hD.congr_of_eventuallyEq hEq
  unfold selfOuterPhotonSlice
  change ContDiffAt ℝ 1 (fun s => _ * R s + _ * deriv R s) s
  fun_prop

private theorem intervalIntegrable_selfOuter_deficit {p q T Y x s b : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T) (hs : 0 < s) (hb : 0 ≤ b) :
    let Q := selfOuterPhotonSlice (vpPhotonT 1 p q T) Y x
    IntervalIntegrable (fun u => (Q s - Q (s + u)) / u) volume 0 b := by
  intro Q
  have hQ (v : ℝ) (hv : v ∈ Icc s (s + b)) : ContDiffAt ℝ 1 Q v :=
    selfOuter_slice_contDiffAt hp hpq hT (hs.trans_le hv.1)
  have hC : ContinuousOn (deriv Q) (Icc s (s + b)) := fun v hv =>
    ((hQ v hv).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  have hR : Measurable (vpPhotonT 1 p q T) := (measurable_vpPhotonT 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv (vpPhotonT 1 p q T)
  have hm : Measurable Q := by unfold Q selfOuterPhotonSlice; fun_prop
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).2
  refine Measure.integrableOn_of_bounded (M := C) (by simp)
    (show Measurable (fun u => (Q s - Q (s + u)) / u) from by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1, abs_sub_comm]
  have H := (convex_Icc s (s + b)).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (hQ v hv).differentiableAt (by norm_num)) hbound
    (left_mem_Icc.2 (le_add_of_nonneg_right hb))
    (show s + u ∈ Icc s (s + b) from
      ⟨le_add_of_nonneg_right hu.1.le, add_le_add_right hu.2.le _⟩)
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hu.1] using H


private theorem selfOuter_rpow_integral {c : ℝ} (hc : 0 < c) :
    (∫ u in Ioi c, u ^ (-(3 / 2) : ℝ)) = 2 / √c := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2) < (-1 : ℝ)) hc,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
  ring

private theorem selfOuter_rpow_eq {u : ℝ} (hu : 0 < u) :
    u ^ (-(3 / 2) : ℝ) = 1 / (u * √u) := by
  rw [show -(3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hu.le,
    Real.rpow_add hu, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

private theorem selfOuter_shift_root (la : ℝ) {Y x : ℝ}
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let c := Y * (1 - Y)
    let A := ladderOuterShift la Y x
    x ^ 2 * √Y ≤ √(A / c) := by
  intro c A
  have hd := sub_pos.mpr hY.2
  have he := sub_pos.mpr hx.2
  have hc : 0 < c := mul_pos hY.1 hd
  have hA : 0 < A := selfOuter_shift_pos la hY hx
  have hlow : x * Y ≤ A / c := by
    apply (le_div_iff₀ hc).2
    have H : x * Y ^ 2 ≤ A := by
      unfold A ladderOuterShift
      apply (le_div_iff₀ he).2
      have h := mul_le_of_le_one_right (mul_nonneg hx.1.le (sq_nonneg Y)) (sub_le_self 1 hx.1.le)
      exact h.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg la))) hx.1.le)
    have e : x * Y * c = (x * Y ^ 2) * (1 - Y) := by dsimp only [c]; ring
    rw [e]
    exact (mul_le_of_le_one_right (mul_nonneg hx.1.le (sq_nonneg Y))
      (sub_le_self 1 hY.1.le)).trans H
  have hx₂ : x ^ 2 ≤ x := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hx.2.le hx.1.le
  have hx' : x ^ 2 ≤ √x := hx₂.trans (Real.le_sqrt_of_sq_le hx₂)
  calc
    _ ≤ √x * √Y := mul_le_mul_of_nonneg_right hx' (Real.sqrt_nonneg _)
    _ = √(x * Y) := (Real.sqrt_mul hx.1.le _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hlow

private theorem selfOuter_tail_le {p q T Y x s a b : ℝ}
    (hp : 0 < p) (hreg : p ≤ q) (hT : 0 < T) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    (hs : s = shellArg 1 x) (hsa : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    let Q := selfOuterPhotonSlice (vpPhotonT 1 p q T) Y x
    |∫ v in a..b, Q (s + v) / v| ≤ 4 * x ^ 2 / (√a * √T) := by
  intro Q
  let g := fun v : ℝ => (2 * x ^ 2 / √T) * v ^ (-(3 / 2) : ℝ)
  have hg : IntegrableOn g (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).const_mul _
  have heg : (∫ v in Ioi a, g v) = 4 * x ^ 2 / (√a * √T) := by
    dsimp only [g]
    rw [integral_const_mul, selfOuter_rpow_integral ha]
    ring
  have hsub : Ioo a b ⊆ Ioi a := fun _ h => h.1
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← heg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hg.mono_set hsub) ?_).trans
    (setIntegral_mono_set hg ?_ hsub.eventuallyLE)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv' := ha.trans hv.1
    have hbound := abs_selfOuterPhotonSlice_le hp hreg hT hY hx
      (s := s + v) (hs ▸ le_add_of_nonneg_right hv'.le)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hv']
    refine (div_le_div_of_nonneg_right hbound hv'.le).trans ?_
    have e : g v = (4 * x ^ 2 * (1 / (2 * √v * √T))) / v := by
      dsimp only [g]
      rw [selfOuter_rpow_eq hv']
      ring
    rw [e]
    have hden := one_div_add_le_inv_geometric (add_pos hsa hv') hT
    have hrs := Real.sqrt_le_sqrt (le_add_of_nonneg_left hsa.le : v ≤ s + v)
    have H : 1 / (2 * √(s + v) * √T) ≤ 1 / (2 * √v * √T) := one_div_le_one_div_of_le
      (by positivity) (by gcongr)
    exact div_le_div_of_nonneg_right (by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left (hden.trans H) (by positivity : 0 ≤ 4 * x ^ 2)) hv'.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (ha.trans hv).le _)

private theorem selfOuter_correction_le {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hreg : p ≤ q) (hT : 0 < T)
    {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let f := selfOuterRadialCorrection (vpPhotonT 1 p q T) la Y x
    IntegrableOn f (Ioi 0) ∧ |∫ z in Ioi (0 : ℝ), f z| ≤ 8 / (√Y * √T) := by
  intro f
  let c := Y * (1 - Y)
  let A := ladderOuterShift la Y x
  let s := shellArg 1 x
  let R := vpPhotonT 1 p q T
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hA : 0 < A := selfOuter_shift_pos la hY hx
  have hs : 0 < s := by
    simpa only [s, shellArg, photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
  let g := fun a : ℝ => (4 * c * x ^ 2 / (√A * √T)) * a ^ (-(3 / 2) : ℝ)
  let g₀ := fun z : ℝ => g (c + z)
  have hg : IntegrableOn g (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul _
  have hg₀ : IntegrableOn g₀ (Ioi 0) := by
    have H := (measurePreserving_add_left volume c).integrableOn_comp_preimage
      (measurableEmbedding_addLeft c) (s := Ioi c) (f := g)
    rw [show (fun z => c + z) ⁻¹' Ioi c = Ioi 0 by ext z; simp] at H
    exact H.mpr hg
  have hR : Measurable R := (measurable_vpPhotonT 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv R
  have hf : Measurable f := by
    unfold f selfOuterRadialCorrection selfOuterPhotonSlice
    change Measurable fun z : ℝ => ((1 - c / (z + c)) ^ 2 - 1) *
      ((x ^ 2 * (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2 * R (s + A / (z + c)) +
        x ^ 4 * (2 + (1 - x) * (1 - Y)) / (4 * (1 - x)) * deriv R (s + A / (z + c))) / (z + c))
    fun_prop
  have hB : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), ‖f z‖ ≤ g₀ z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    let a := z + c
    let u := s + A / a
    have ha : 0 < a := add_pos hz hc
    have hu : 0 < u := add_pos hs (div_pos hA ha)
    have h₀ : 0 ≤ c / a := div_nonneg hc.le ha.le
    have h₁ : c / a ≤ 1 := (div_le_one ha).2 (le_add_of_nonneg_left (le_of_lt hz))
    have hr : |(1 - c / a) ^ 2 - 1| ≤ 2 * (c / a) := abs_le.2
      ⟨by nlinarith only [sq_nonneg (c / a)],
        by nlinarith only [h₀, mul_le_mul_of_nonneg_left h₁ h₀]⟩
    have hs' : shellArg 1 x ≤ u := le_add_of_nonneg_right (div_nonneg hA.le ha.le)
    have hQ := abs_selfOuterPhotonSlice_le hp hreg hT hY hx hs'
    have hroot : √A / √a ≤ √u := by
      rw [← Real.sqrt_div hA.le]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left hs.le)
    rw [Real.norm_eq_abs]
    change |((1 - c / a) ^ 2 - 1) * (selfOuterPhotonSlice R Y x u / a)| ≤ _
    rw [abs_mul, abs_div, abs_of_pos ha]
    calc
      _ ≤ 2 * (c / a) * ((4 * x ^ 2 / (u + T)) / a) :=
        mul_le_mul hr (div_le_div_of_nonneg_right hQ ha.le) (by positivity) (by positivity)
      _ ≤ 2 * (c / a) * ((4 * x ^ 2 * (1 / (2 * (√A / √a) * √T))) / a) := by
        have H : 1 / (u + T) ≤ 1 / (2 * (√A / √a) * √T) :=
          (one_div_add_le_inv_geometric hu hT).trans
          (one_div_le_one_div_of_le (by positivity) (by gcongr))
        apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right _ ha.le) (by positivity)
        simpa only [div_eq_mul_inv, one_mul] using
          mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 4 * x ^ 2)
      _ = g₀ z := by
        change _ = _ * (c + z) ^ (-(3 / 2) : ℝ)
        rw [add_comm c z, selfOuter_rpow_eq ha]
        field_simp [(Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hA).ne',
          (Real.sqrt_pos.2 hT).ne', ha.ne']
        rw [Real.sq_sqrt ha.le, mul_comm]
  refine ⟨hg₀.mono' hf.aestronglyMeasurable hB, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg₀ hB).trans ?_
  change photonTail g c ≤ _
  rw [photonTail_eq_Ioi, show g = fun u => (4*c*x^2/(√A*√T))*u^(-(3/2):ℝ) by rfl,
    integral_const_mul, selfOuter_rpow_integral hc]
  have h := selfOuter_shift_root la hY hx
  change x ^ 2 * √Y ≤ √(A / c) at h
  rw [Real.sqrt_div hA.le, le_div_iff₀ (Real.sqrt_pos.2 hc)] at h
  have ec : c / √c = √c := (div_eq_iff (Real.sqrt_pos.2 hc).ne').2
    (by rw [← sq, Real.sq_sqrt hc.le])
  calc
    _ = 8 * (x ^ 2 * (c / √c)) / (√A * √T) := by ring
    _ ≤ _ := by
      rw [ec]
      apply (div_le_div_iff₀ (by positivity) (by positivity [hY.1])).2
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 8 * √T by positivity)]


/-- The outer radial integral separates into the reciprocal-endpoint
logarithm, a photon tail on a finite interval, and the two width corrections. -/
theorem integral_selfOuter_radial_eq {p q T Y x : ℝ}
    (hp : 0 < p) (hreg : p ≤ q) (hT : 0 < T) (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := vpPhotonT 1 p q T
    let Q := selfOuterPhotonSlice R Y x
    let s := shellArg 1 x
    let A := ladderOuterShift p Y x
    let B := ladderOuterShift q Y x
    let c := Y * (1 - Y)
    let f := fun z => selfDressedRadial R true (p ^ 2) Y x z -
      selfDressedRadial R true (q ^ 2) Y x z
    IntegrableOn f (Ioi 0) ∧ (∫ z in Ioi (0 : ℝ), f z) =
      (Q s * Real.log (B / A) - ∫ u in A / c..B / c, Q (s + u) / u) +
        (∫ z in Ioi (0 : ℝ), selfOuterRadialCorrection R p Y x z) -
        ∫ z in Ioi (0 : ℝ), selfOuterRadialCorrection R q Y x z := by
  intro R Q s A B c f
  let L := fun z => (Q (s + A / (z + c)) - Q (s + B / (z + c))) / (z + c)
  let C := fun la => selfOuterRadialCorrection R la Y x
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hA : 0 < A := selfOuter_shift_pos p hY hx
  have hAB : A ≤ B := by
    unfold A B ladderOuterShift
    gcongr
    · exact (sub_pos.mpr hx.2).le
    · exact hx.1.le
    · exact (sub_pos.mpr hY.2).le
  have hs : 0 < s := by
    simpa only [s, shellArg, photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
  have hr := div_pos (hA.trans_le hAB) hc
  obtain ⟨hl, el⟩ := integral_ladderOuterLeading_eq hc hA hAB
    (intervalIntegrable_selfOuter_deficit (Y := Y) (x := x) hp hreg hT hs hr.le)
  change IntegrableOn L (Ioi 0) at hl
  have hC la : IntegrableOn (C la) (Ioi 0) := (selfOuter_correction_le la hp hreg hT hY hx).1
  have e : f =ᵐ[volume.restrict (Ioi 0)] fun z => L z + C p z - C q z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    dsimp only [f]
    rw [selfOuter_radial_form R p hY hx hz, selfOuter_radial_form R q hY hx hz]
    change (1 - c / (z + c)) ^ 2 * (Q (s + A / (z + c)) / (z + c)) -
      (1 - c / (z + c)) ^ 2 * (Q (s + B / (z + c)) / (z + c)) =
        L z + C p z - C q z
    dsimp only [L, C, selfOuterRadialCorrection]
    change _ = (Q (s + A / (z + c)) - Q (s + B / (z + c))) / (z + c) +
      ((1 - c / (z + c)) ^ 2 - 1) * (Q (s + A / (z + c)) / (z + c)) -
      ((1 - c / (z + c)) ^ 2 - 1) * (Q (s + B / (z + c)) / (z + c))
    ring
  refine ⟨((hl.add (hC p)).sub (hC q)).congr e.symm, ?_⟩
  rw [integral_congr_ae e]
  rw [integral_sub (f := fun z => L z + C p z) (hl.add (hC p)) (hC q), integral_add hl (hC p)]
  change (∫ z in Ioi (0 : ℝ), L z) = _ at el
  rw [el]
  have ha := div_pos hA hc
  have hab := div_le_div_of_nonneg_right hAB hc.le
  have hu {u : ℝ} (hu : u ∈ uIcc (A / c) (B / c)) : 0 < u :=
    ha.trans_le ((uIcc_of_le hab ▸ hu).1)
  have hv : ContinuousOn (fun u => Q (s + u) / u) (uIcc (A / c) (B / c)) := by
    apply ContinuousOn.div _ continuous_id.continuousOn (fun u h => (hu h).ne')
    intro u h
    exact ((selfOuter_slice_contDiffAt hp hreg hT (add_pos hs (hu h))).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (A / c) (B / c) :=
    (continuous_id.continuousOn.inv₀ (fun u h => (hu h).ne')).intervalIntegrable
  have hConst : IntervalIntegrable (fun u => Q s / u) volume (A / c) (B / c) := by
    simp only [div_eq_mul_inv]
    exact hInv.const_mul _
  have eLog : (B / c) / (A / c) = B / A := by field_simp [hc.ne', hA.ne']
  simp_rw [sub_div]
  rw [intervalIntegral.integral_sub hConst hv.intervalIntegrable]
  have ei : (∫ u in A / c..B / c, Q s / u) = Q s * Real.log (B / A) := by
    calc
      _ = Q s * ∫ u in A / c..B / c, u⁻¹ := by
        simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
      _ = _ := by rw [integral_inv_of_pos ha hr, eLog]
  rw [ei]

private theorem selfOuter_slice_centered {p q T Y x : ℝ}
    (hp : 0 < p) (hpa : p ≤ 1) (hqb : 1 ≤ q) (hT : 1 ≤ T)
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := vpPhotonT 1 p q T
    let J := ∫ z in Ioi (0 : ℝ), selfDressedRadial R true (p ^ 2) Y x z -
      selfDressedRadial R true (q ^ 2) Y x z
    |J - 2 * Real.log q * selfOuterPhotonSlice R Y x (shellArg 1 x)| ≤
      (4 * (1 - Real.log (1 - Y) - 2 * Real.log Y) + 20 / √Y) / √T := by
  intro R J
  let Q := selfOuterPhotonSlice R Y x
  let s := shellArg 1 x
  let A := ladderOuterShift p Y x
  let B := ladderOuterShift q Y x
  let c := Y * (1 - Y)
  let M := 1 - Real.log (1 - Y) - 2 * Real.log Y
  let C := fun la => ∫ z in Ioi (0 : ℝ), selfOuterRadialCorrection R la Y x z
  have hpq := hpa.trans hqb
  have ht := zero_lt_one.trans_le hT
  have hc : 0 < c := mul_pos hY.1 (sub_pos.mpr hY.2)
  have hs : 0 < s := by
    simpa only [s, shellArg, photonVar, one_pow, one_mul] using
      div_pos (sq_pos_of_pos hx.1) (sub_pos.mpr hx.2)
  have hA : 0 < A := selfOuter_shift_pos p hY hx
  have hAB : A ≤ B := by
    unfold A B ladderOuterShift
    gcongr
    · exact (sub_pos.mpr hx.2).le
    · exact hx.1.le
    · exact (sub_pos.mpr hY.2).le
  have hlog : |Real.log (B / A) - 2 * Real.log q| ≤ M :=
    abs_ladderOuter_log_ratio_le hpa hp.le hqb hY hx
  have hQ : |Q s| ≤ 4 / √T := calc
    _ ≤ 4 * x ^ 2 / (s + T) := abs_selfOuterPhotonSlice_le hp hpq ht hY hx le_rfl
    _ ≤ _ := (div_le_div_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_left hx.2.le hx.1.le, hx.2]) (add_pos hs ht).le
      ).trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 ht)
        ((Real.sqrt_le_self_iff.2 (Or.inr hT)).trans (le_add_of_nonneg_left hs.le)))
  have ht' := selfOuter_tail_le hp hpq ht hY hx rfl hs (div_pos hA hc)
    (div_le_div_of_nonneg_right hAB hc.le)
  have ht'' : |∫ u in A / c..B / c, Q (s + u) / u| ≤ 4 / (√Y * √T) := by
    refine ht'.trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity [hY.1])).2
    have H := selfOuter_shift_root p hY hx
    change x ^ 2 * √Y ≤ √(A / c) at H
    nlinarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ 4 * √T by positivity)]
  have he := (integral_selfOuter_radial_eq hp hpq ht hY hx).2
  change J = (Q s * Real.log (B / A) - ∫ u in A / c..B / c, Q (s + u) / u) + C p - C q at he
  rw [he]
  have eq (D E : ℝ) : (Q s * Real.log (B / A) - D) + E - C q - 2 * Real.log q * Q s =
      (Q s * (Real.log (B / A) - 2 * Real.log q) - D) + E - C q := by ring
  rw [eq]
  calc
    _ ≤ |Q s * (Real.log (B / A) - 2 * Real.log q)| +
        |∫ u in A / c..B / c, Q (s + u) / u| + |C p| + |C q| :=
      (abs_sub _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)) _)
    _ ≤ 4 / √T * M + 4 / (√Y * √T) + 8 / (√Y * √T) + 8 / (√Y * √T) := by
      rw [abs_mul]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul hQ hlog (abs_nonneg _) (by positivity)) ht'')
        (selfOuter_correction_le p hp hpq ht hY hx).2
        ) (selfOuter_correction_le q hp hpq ht hY hx).2
    _ = _ := by dsimp only [M]; ring


private theorem selfOuter_integral_centered {p q T : ℝ}
    (hp : 0 < p) (hpa : p ≤ 1) (hqb : 1 ≤ q) (hT : 1 ≤ T) :
    let R := vpPhotonT 1 p q T
    let F := ∫ x in (0 : ℝ)..1, QED.TwoLoop.VPUnit.regKernel T (p ^ 2) (q ^ 2) x
    let J := ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      selfDressedRadial R true (p ^ 2) Y x z - selfDressedRadial R true (q ^ 2) Y x z
    |J - Real.log q * (3 * vpInsertW T (p ^ 2) (q ^ 2) - F) / 2| ≤ 56 / √T := by
  intro R F J
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let L := fun u : ℝ × ℝ => selfOuterPhotonSlice R u.1 u.2 (shellArg 1 u.2)
  let D := fun u : ℝ × ℝ => ∫ z in Ioi (0 : ℝ),
    selfDressedRadial R true (p ^ 2) u.1 u.2 z - selfDressedRadial R true (q ^ 2) u.1 u.2 z
  let E := fun u => D u - 2 * Real.log q * L u
  let G := fun Y : ℝ => (4 * (1 - Real.log (1 - Y) - 2 * Real.log Y) +
    20 * Y ^ (-(1 / 2) : ℝ)) / √T
  have ht := zero_lt_one.trans_le hT
  obtain ⟨hl, el⟩ := integral_selfOuterPhotonSlice_coefficient hp (hpa.trans hqb) ht
  change Integrable L (ν.prod ν) at hl
  change (∫ u, L u ∂ν.prod ν) = _ at el
  rw [← vpInsertW_eq_dressed_deriv hp (zero_lt_one.trans_le hqb) ht,
    integral_ladderSoft_coefficient_eq] at el
  have hR : Measurable R := (measurable_vpPhotonT 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv R
  have hmD : Measurable D := by
    have H (la : ℝ) : Measurable fun u : (ℝ × ℝ) × ℝ =>
        selfDressedRadial R true (la ^ 2) u.1.1 u.1.2 u.2 := by
      unfold selfDressedRadial selfDocDressed selfDocA1 selfDocA2
      simp only [ite_true]
      fun_prop
    exact ((H p).sub (H q)).stronglyMeasurable.integral_prod_right'.measurable
  have hS : Measurable (shellArg 1) := by unfold shellArg photonVar; fun_prop
  have hmL : Measurable L := by
    unfold L selfOuterPhotonSlice
    fun_prop
  have hE : Measurable E := hmD.sub (hmL.const_mul _)
  have hlog : IntervalIntegrable Real.log volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'
  have hlog' : IntervalIntegrable (fun Y : ℝ => Real.log (1 - Y)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hlog.symm.comp_sub_left 1
  have hlogI : IntervalIntegrable (fun Y : ℝ => 1 - Real.log (1 - Y) - 2 * Real.log Y)
      volume 0 1 := (intervalIntegrable_const.sub hlog').sub (hlog.const_mul _)
  have hpI : IntervalIntegrable (fun Y : ℝ => Y ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hG : Integrable G ν := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (((hlogI.const_mul 4).add (hpI.const_mul 20)).div_const _)
  have eG : (∫ Y, G Y ∂ν) = 56 / √T := by
    change (∫ Y in Ioo (0 : ℝ) 1, G Y) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [G]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hlogI.const_mul _)
      (hpI.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegrable_const.sub hlog') (hlog.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const hlog',
      intervalIntegral.integral_comp_sub_left Real.log, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    norm_num [integral_log, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
  have he : ∀ᵐ u ∂ν.prod ν, ‖E u‖ ≤ G u.1 := by
    unfold ν
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with u hu
    change ‖D u - 2 * Real.log q * L u‖ ≤ G u.1
    rw [Real.norm_eq_abs]
    have h := selfOuter_slice_centered hp hpa hqb hT hu.1 hu.2
    dsimp only [G]
    rw [show u.1 ^ (-(1 / 2) : ℝ) = (√u.1)⁻¹ by
      rw [Real.rpow_neg hu.1.1.le, ← Real.sqrt_eq_rpow]]
    simpa only [one_div, div_eq_mul_inv, one_mul] using h
  have hg := hG.comp_fst ν
  have hei := hg.mono' hE.aestronglyMeasurable he
  have hd : Integrable D (ν.prod ν) := by
    refine (hei.add (hl.const_mul (2 * Real.log q))).congr (ae_of_all _ fun u => ?_)
    exact sub_add_cancel (D u) _
  have ej : J = ∫ u, D u ∂ν.prod ν := (integral_prod D hd).symm
  have ee : (∫ u, E u ∂ν.prod ν) = J -
      Real.log q * (3 * vpInsertW T (p ^ 2) (q ^ 2) - F) / 2 := by
    dsimp only [E]
    rw [integral_sub hd (hl.const_mul _), integral_const_mul, el, ej]
    ring
  rw [← ee, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg he).trans_eq ?_
  rw [integral_prod _ hg]
  simp [ν, eG]

/-- The two outer self-energy placements after removing their heavy logarithm. -/
theorem abs_uBDT_self_outer_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T) (hpa : p / P.m ≤ 1) (hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    let F := ∫ x in (0 : ℝ)..1, QED.TwoLoop.VPUnit.regKernel T (a ^ 2) (b ^ 2) x
    |64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * (uBDT P 6 p q T + uBDT P 10 p q T)).re -
      (3 * Real.log b * vpInsertW T (a ^ 2) (b ^ 2) + (-1) * Real.log b * F)| ≤ 250 / √T := by
  intro a b F
  let R := vpPhotonT 1 a b T
  let J := ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
    selfDressedRadial R true (a ^ 2) Y x z - selfDressedRadial R true (b ^ 2) Y x z
  have ht := zero_lt_one.trans_le hT
  have e₁ : 64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 6 p q T).re = J :=
    uBDT_self_eq_integral_selfDressedRadial P he hm true true hp hpq ht hpT hqT
  have e₂ : 64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 10 p q T).re = J :=
    uBDT_self_eq_integral_selfDressedRadial P he hm false true hp hpq ht hpT hqT
  rw [mul_add, Complex.add_re, mul_add, e₁, e₂]
  rw [show J + J - (3 * Real.log b * vpInsertW T (a ^ 2) (b ^ 2) +
      (-1) * Real.log b * F) =
      2 * (J - Real.log b * (3 * vpInsertW T (a ^ 2) (b ^ 2) - F) / 2) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := selfOuter_integral_centered (div_pos hp hm) hpa hqb hT
  refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

end QED.ChainProof.SetCRegDisp

end

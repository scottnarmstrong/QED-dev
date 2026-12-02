/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetCRegBndSelfRadial
public import QED.ChainProof.SetCRegBndEndpoints
public import QED.ChainProof.SetCRegBndTailWeights
import QED.ChainProof.SetCRegBndFTC
import QED.ChainProof.SetCRegBndRadial

/-!
# The inner self-energy placements after tail subtraction

The leading affine radial integrals give the tail weight of
`QED/ChainProof/SetCRegBndTailWeights.lean`. The two inverse-radial
corrections and the endpoint term are integrable uniformly in the ordinary
photon mass.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace QED.ChainProof.SetCRegDisp

open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink (ladderInnerMass oneLoopF2)
open QED.TwoLoop.UnitSCLimit (selfK1 selfK2)
open QED.TwoLoop.UnitSCClose (selfVm)

/-- The coefficient of the tail after integrating the affine radial masters. -/
noncomputable def selfInnerTailWeight (la Y x : ℝ) : ℝ :=
  let h := ladderInnerMass 1 la x / x
  (selfK1 Y x + selfK2 Y x / h) / h

/-- The lower endpoint of the affine argument of the dressed photon. -/
noncomputable def selfInnerTailShift (la Y x : ℝ) : ℝ :=
  let d := 1 - Y
  let c := Y * d
  let h := ladderInnerMass 1 la x / x
  (Y ^ 2 + c * h) / d

private theorem selfInner_width_le (la : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    x ≤ ladderInnerMass 1 la x / x := by
  apply (le_div_iff₀ hx.1).2
  unfold ladderInnerMass
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2.le) (sq_nonneg la)]

private theorem selfInner_coeff_le {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    |selfK1 Y x| ≤ 2 * x ∧ |selfK2 Y x| ≤ x ^ 2 := by
  have hd : 0 ≤ 1 - Y := sub_nonneg.mpr hY.2.le
  have hd₁ : 1 - Y ≤ 1 := sub_le_self _ hY.1.le
  have he : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have he₁ : 1 - x ≤ 1 := sub_le_self _ hx.1.le
  have hd₀ := mul_nonneg he hd
  have hd₂ := mul_le_of_le_one_left hd he₁
  have e₁ : selfK1 Y x = x * ((1 - x) * ((3 * Y + 2 * ((1 - x) * (1 - Y))) / 2)) := by
    unfold selfK1
    ring
  have e₂ : selfK2 Y x = -(x ^ 2 * ((1 - x) * ((2 + (1 - x) * (1 - Y)) / 4))) := by
    unfold selfK2
    ring
  have hY₀ := hY.1.le
  have hx₀ := hx.1.le
  have hA : 0 ≤ (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2 := by positivity
  have hB : 0 ≤ (2 + (1 - x) * (1 - Y)) / 4 := by positivity
  rw [e₁, e₂, abs_neg, abs_of_nonneg (mul_nonneg hx₀ (mul_nonneg he hA)),
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg he hB))]
  constructor
  · rw [mul_comm 2 x]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left hA he₁).trans (by linarith only [hd₂, hY.2])) hx₀
  · calc
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left hB he₁).trans (by linarith only [hd₂, hd₁])) (sq_nonneg _)
      _ = _ := mul_one _

private theorem selfInner_weight_le (la : ℝ) {Y x : ℝ}
    (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    |selfInnerTailWeight la Y x| ≤ 3 := by
  let h := ladderInnerMass 1 la x / x
  have hhx : x ≤ h := selfInner_width_le la hx
  have hh := hx.1.trans_le hhx
  obtain ⟨h₁, h₂⟩ := selfInner_coeff_le hY hx
  have h₂' : |selfK2 Y x| / h ≤ x :=
    (div_le_iff₀ hh).2 (h₂.trans (by
      simpa only [sq] using mul_le_mul_of_nonneg_left hhx hx.1.le))
  change |(selfK1 Y x + selfK2 Y x / h) / h| ≤ 3
  rw [abs_div, abs_of_pos hh]
  apply (div_le_iff₀ hh).2
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hh]
  linarith only [h₁, h₂', hhx]

/-- The two affine radial terms carrying the common tail. -/
noncomputable def selfInnerRadialHead (R : ℝ → ℝ) (la Y x z : ℝ) : ℝ :=
  let d := 1 - Y
  let c := Y * d
  let h := ladderInnerMass 1 la x / x
  let s := selfInnerTailShift la Y x + (h / d) * z
  selfK1 Y x / d * R s - (selfK2 Y x / d ^ 2) * ((z + c) * deriv R s)

/-- The integrable difference from the leading radial terms. -/
noncomputable def selfInnerRadialCorrection (R : ℝ → ℝ) (la Y x z : ℝ) : ℝ :=
  let c := Y * (1 - Y)
  ((1 - c / (z + c)) ^ 2 - 1) * selfInnerRadialHead R la Y x z

private theorem selfInnerRadial_split (R : ℝ → ℝ) (la : ℝ)
    {Y x z : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hz : 0 < z) :
    selfDressedRadial R false (la ^ 2) Y x z =
      selfInnerRadialHead R la Y x z + selfInnerRadialCorrection R la Y x z := by
  rw [selfDressedRadial_eq R false (la ^ 2) hY hx hz]
  let d := 1 - Y
  let c := Y * d
  let h := ladderInnerMass 1 la x / x
  let a := z + c
  have es : (Y ^ 2 + a * x + la ^ 2 * (a * (1 - x) / x)) / d =
      selfInnerTailShift la Y x + (h / d) * z := by
    dsimp only [selfInnerTailShift, ladderInnerMass, h, a, c, d]
    rw [one_pow, mul_one]
    field_simp [hx.1.ne', (sub_pos.mpr hY.2).ne']
    ring
  simp only [Bool.false_eq_true, ite_false, selfInnerRadialCorrection, selfInnerRadialHead]
  change (1 - c / a) ^ 2 *
    (selfK1 Y x / d * R ((Y ^ 2 + a * x + la ^ 2 * (a * (1 - x) / x)) / d) -
      a * selfK2 Y x / d ^ 2 * deriv R ((Y ^ 2 + a * x + la ^ 2 * (a * (1 - x) / x)) / d)) = _
  rw [es]
  change _ = (selfK1 Y x / d * R (selfInnerTailShift la Y x + h / d * z) -
      selfK2 Y x / d ^ 2 * (a * deriv R (selfInnerTailShift la Y x + h / d * z))) +
    ((1 - c / a) ^ 2 - 1) * (selfK1 Y x / d * R (selfInnerTailShift la Y x + h / d * z) -
      selfK2 Y x / d ^ 2 * (a * deriv R (selfInnerTailShift la Y x + h / d * z)))
  ring

private theorem selfInner_correction_slice {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let f := selfInnerRadialCorrection (vpPhotonT 1 p q T) la Y x
    IntegrableOn f (Ioi 0) ∧ |∫ z in Ioi (0 : ℝ), f z| ≤ 10 / √T := by
  intro f
  let d := 1 - Y
  let c := Y * d
  let h := ladderInnerMass 1 la x / x
  let A := selfInnerTailShift la Y x
  let R := vpPhotonT 1 p q T
  have hd : 0 < d := sub_pos.mpr hY.2
  have hc : 0 < c := mul_pos hY.1 hd
  have hhx : x ≤ h := selfInner_width_le la hx
  have hh := hx.1.trans_le hhx
  have hA : 0 < A := div_pos (by positivity) hd
  have hR : Measurable R := (measurable_vpPhotonT 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv R
  have hf : Measurable f := by
    unfold f selfInnerRadialCorrection selfInnerRadialHead
    change Measurable (fun z : ℝ =>
      ((1 - c / (z + c)) ^ 2 - 1) *
        (selfK1 Y x / d * R (A + h / d * z) -
          selfK2 Y x / d ^ 2 * ((z + c) * deriv R (A + h / d * z))))
    fun_prop
  let C := 5 * x * c / (√d * √h * √T)
  let g := fun t : ℝ => C * t ^ (-(3 / 2) : ℝ)
  let g₀ := fun z : ℝ => g (c + z)
  have hg : IntegrableOn g (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul C
  have hg₀ : IntegrableOn g₀ (Ioi 0) := by
    have H := (measurePreserving_add_left volume c).integrableOn_comp_preimage
      (measurableEmbedding_addLeft c) (s := Ioi c) (f := g)
    rw [show (fun z => c + z) ⁻¹' Ioi c = Ioi 0 by ext z; simp] at H
    exact H.mpr hg
  have hB : ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), ‖f z‖ ≤ g₀ z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    let a := z + c
    let s := A + h / d * z
    have ha : 0 < a := add_pos hz hc
    have hs : 0 < s :=
      add_pos_of_pos_of_nonneg hA (mul_nonneg (div_nonneg hh.le hd.le) (le_of_lt hz))
    have hlow : a * h / d ≤ s := by
      have es : s = (Y ^ 2 + a * h) / d := by
        dsimp only [s, A, selfInnerTailShift, a, c, d, h]
        ring
      rw [es]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hd.le
    have hroot : √a * √h / √d ≤ √s := by
      simpa only [Real.sqrt_div (mul_nonneg ha.le hh.le), Real.sqrt_mul ha.le] using
        Real.sqrt_le_sqrt hlow
    have hcA : c / a ≤ 1 := (div_le_one ha).2 (le_add_of_nonneg_left hz.le)
    have hcA₀ : 0 ≤ c / a := div_nonneg hc.le ha.le
    have hratio : |(1 - c / a) ^ 2 - 1| ≤ 2 * (c / a) := by
      refine abs_le.2 ⟨by nlinarith only [sq_nonneg (c / a)], ?_⟩
      nlinarith only [mul_le_mul_of_nonneg_left hcA hcA₀, hcA₀]
    have hR₀ := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hs.le
    have hR₁ : R s ≤ 1 / (s + T) := by
      simpa only [one_pow, mul_one] using vpPhotonT_le_single one_pos hp hpq hT hs.le
    have hD₁ : a * h / d * |deriv R s| ≤ 3 / (s + T) := by
      refine (mul_le_mul_of_nonneg_right hlow (abs_nonneg _)).trans ?_
      simpa only [one_pow, mul_one] using mul_abs_deriv_vpPhotonT_le one_pos hp hpq hT hs
    obtain ⟨h₁, h₂⟩ := selfInner_coeff_le hY hx
    have h₂' : |selfK2 Y x| / h ≤ x :=
      (div_le_iff₀ hh).2 (h₂.trans (by
        simpa only [sq] using mul_le_mul_of_nonneg_left hhx hx.1.le))
    have hx₀ := hx.1.le
    have hhead : |selfInnerRadialHead R la Y x z| ≤ 5 * x / d * (1 / (s + T)) := by
      have e : |selfK2 Y x| / d ^ 2 * (a * |deriv R s|) =
          |selfK2 Y x| / h / d * (a * h / d * |deriv R s|) := by
        field_simp [hh.ne', hd.ne']
      change |selfK1 Y x / d * R s - selfK2 Y x / d ^ 2 * (a * deriv R s)| ≤ _
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      rw [abs_mul, abs_div, abs_of_pos hd, abs_of_nonneg hR₀, abs_mul, abs_div,
        abs_of_pos (pow_pos hd 2), abs_mul, abs_of_pos ha, e]
      calc
        _ ≤ ((2 * x) / d * (1 / (s + T))) + (x / d * (3 / (s + T))) :=
          add_le_add
            (mul_le_mul (div_le_div_of_nonneg_right h₁ hd.le) hR₁ hR₀ (by positivity))
            (mul_le_mul (div_le_div_of_nonneg_right h₂' hd.le) hD₁ (by positivity)
              (by positivity))
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    change |((1 - c / a) ^ 2 - 1) * selfInnerRadialHead R la Y x z| ≤ g₀ z
    rw [abs_mul]
    calc
      _ ≤ 2 * (c / a) * (5 * x / d * (1 / (s + T))) :=
        mul_le_mul hratio hhead (abs_nonneg _) (by positivity)
      _ ≤ 2 * (c / a) * (5 * x / d * (1 / (2 * √s * √T))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (one_div_add_le_inv_geometric hs hT) (by positivity)) (by positivity)
      _ ≤ 2 * (c / a) * (5 * x / d * (1 / (2 * (√a * √h / √d) * √T))) := by
        gcongr
      _ = g₀ z := by
        change _ = C * (c + z) ^ (-(3 / 2) : ℝ)
        rw [add_comm c z, show -(3 / 2 : ℝ) = -(1 + 1 / 2) by norm_num,
          Real.rpow_neg ha.le, Real.rpow_add ha, Real.rpow_one, ← Real.sqrt_eq_rpow]
        dsimp only [C]
        field_simp [ha.ne', hd.ne', (Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hd).ne',
          (Real.sqrt_pos.2 hh).ne', (Real.sqrt_pos.2 hT).ne']
        rw [Real.sq_sqrt hd.le]
  refine ⟨hg₀.mono' hf.aestronglyMeasurable hB, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg₀ hB).trans ?_
  change (photonTail g c) ≤ _
  rw [photonTail_eq_Ioi, show g = fun u => C * u ^ (-(3 / 2) : ℝ) by rfl, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
  have hxroot : x ≤ √h :=
    (Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left hx.2.le hx.1.le])).trans
      (Real.sqrt_le_sqrt hhx)
  have hyroot : √Y ≤ 1 := by simpa using Real.sqrt_le_sqrt hY.2.le
  have ec : √c = √Y * √d := Real.sqrt_mul hY.1.le _
  have ep : x * √c ≤ √h * √d := by
    rw [ec, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hx.1.le hyroot).trans hxroot) (Real.sqrt_nonneg _)
  have hec : c / √c = √c := (div_eq_iff (Real.sqrt_pos.2 hc).ne').2
    (by rw [← sq, Real.sq_sqrt hc.le])
  have e : C * -(√c)⁻¹ / -(1 / 2 : ℝ) =
      10 * (x * √c) / (√d * √h * √T) := by
    calc
      _ = 10 * (x * (c / √c)) / (√d * √h * √T) := by dsimp only [C]; ring
      _ = _ := by rw [hec]
  rw [← mul_div_assoc, e]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ep (by norm_num))
    (by positivity)).trans_eq ?_
  field_simp [(Real.sqrt_pos.2 hd).ne', (Real.sqrt_pos.2 hh).ne', (Real.sqrt_pos.2 hT).ne']

/-- The lower endpoint term from the derivative of the dressed photon. -/
noncomputable def selfInnerEndpoint (R : ℝ → ℝ) (la Y x : ℝ) : ℝ :=
  selfK2 Y x / (ladderInnerMass 1 la x / x) * Y * R (selfInnerTailShift la Y x)

/-- The inner radial integral is the affine tail, its endpoint, and the
integrable inverse-width correction. -/
theorem integral_selfInner_radial_eq {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    let R := vpPhotonT 1 p q T
    let f := selfDressedRadial R false (la ^ 2) Y x
    IntegrableOn f (Ioi 0) ∧
      (∫ z in Ioi (0 : ℝ), f z) =
        selfInnerTailWeight la Y x * photonTail R (selfInnerTailShift la Y x) +
        selfInnerEndpoint R la Y x + ∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection R la Y x z := by
  intro R f
  let d := 1 - Y
  let c := Y * d
  let h := ladderInnerMass 1 la x / x
  let A := selfInnerTailShift la Y x
  let k := h / d
  let L := selfInnerRadialHead R la Y x
  let C := selfInnerRadialCorrection R la Y x
  have hd : 0 < d := sub_pos.mpr hY.2
  have hc : 0 < c := mul_pos hY.1 hd
  have hh : 0 < h := hx.1.trans_le (selfInner_width_le la hx)
  have hk : 0 < k := div_pos hh hd
  have hA : 0 < A := div_pos (by positivity) hd
  have hI : IntegrableOn (fun z => R (A + k * z)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun z => R (A + z)) 0 hk).2
      (by simpa only [mul_zero] using (integrableOn_vpPhotonT_shift hp (hp.trans_le hpq)
        hT one_pos hA.le))
  obtain ⟨hD, eD⟩ := integral_Ioi_add_mul_deriv_vpPhotonT c hp hpq hT hA hk
  have hL : IntegrableOn L (Ioi 0) :=
    (hI.const_mul (selfK1 Y x / d)).sub (hD.const_mul (selfK2 Y x / d ^ 2))
  have hC : IntegrableOn C (Ioi 0) := (selfInner_correction_slice la hp hpq hT hY hx).1
  have eL₁ : (∫ z in Ioi (0 : ℝ), selfK1 Y x / d * R (A + k * z)) =
      selfK1 Y x / h * photonTail R A := by
    have H := integral_affine_photon_tail R (selfK1 Y x) (Y ^ 2) c hh hd
    refine Eq.trans ?_ H
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    have e : A + k * z = (Y ^ 2 + (z + c) * h) / d := by
      change (Y ^ 2 + c * h) / d + h / d * z = _
      ring
    rw [e]
  have e : f =ᵐ[volume.restrict (Ioi 0)] fun z => L z + C z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact selfInnerRadial_split R la hY hx hz
  refine ⟨(hL.add hC).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_add hL hC]
  change ((∫ z in Ioi (0 : ℝ), selfK1 Y x / d * R (A + k * z) -
     selfK2 Y x / d ^ 2 * ((z+c) * deriv R (A+k*z))) + ∫ z in Ioi (0 : ℝ), C z) = _
  rw [integral_sub (hI.const_mul _) (hD.const_mul _), eL₁, integral_const_mul, eD]
  change selfK1 Y x / h * photonTail R A -
      selfK2 Y x / d ^ 2 * (-photonTail R A / k ^ 2 - c * R A / k) + _ =
    (selfK1 Y x + selfK2 Y x / h) / h * photonTail R A +
      selfK2 Y x / h * Y * R A + (∫ z in Ioi (0 : ℝ), C z)
  dsimp only [k, c]
  field_simp [hd.ne', hh.ne']
  ring

private theorem abs_selfInner_endpoint_le {p q T : ℝ} (la : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) (hT : 0 < T)
    {Y x : ℝ} (hY : Y ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) :
    |selfInnerEndpoint (vpPhotonT 1 p q T) la Y x| ≤ 1 / T := by
  let d := 1 - Y
  let c := Y * d
  let h := ladderInnerMass 1 la x / x
  let A := selfInnerTailShift la Y x
  have hd : 0 < d := sub_pos.mpr hY.2
  have hc : 0 < c := mul_pos hY.1 hd
  have hhx : x ≤ h := selfInner_width_le la hx
  have hh := hx.1.trans_le hhx
  have hA : 0 < A := div_pos (by positivity) hd
  have hR₀ := vpPhotonT_nonneg hp (hp.trans_le hpq) hT one_pos hA.le
  have hR₁ : vpPhotonT 1 p q T A ≤ 1 / T := calc
    _ ≤ 1 / (A + T) := by
      simpa only [one_pow, mul_one] using vpPhotonT_le_single one_pos hp hpq hT hA.le
    _ ≤ _ := one_div_le_one_div_of_le hT (le_add_of_nonneg_left hA.le)
  have h₂ : |selfK2 Y x| / h ≤ x :=
    (div_le_iff₀ hh).2 ((selfInner_coeff_le hY hx).2.trans (by
      simpa only [sq] using mul_le_mul_of_nonneg_left hhx hx.1.le))
  change |selfK2 Y x / h * Y * vpPhotonT 1 p q T A| ≤ _
  rw [abs_mul, abs_mul, abs_div, abs_of_pos hh, abs_of_pos hY.1, abs_of_nonneg hR₀]
  exact (mul_le_of_le_one_left hR₀
    ((mul_le_mul_of_nonneg_right (h₂.trans hx.2.le) hY.1.le).trans
      (by simpa using hY.2.le))).trans hR₁


private theorem selfInner_integral_centered {p q T : ℝ} {la : ℝ}
    (hla : 0 < la) (hp : 0 < p) (hpq : p ≤ q) (hT : 1 ≤ T) :
    let R := vpPhotonT 1 p q T
    let ν := volume.restrict (Ioo (0 : ℝ) 1)
    let J := fun yx : ℝ × ℝ => ∫ z in Ioi (0 : ℝ),
      selfDressedRadial R false (la ^ 2) yx.1 yx.2 z
    Integrable J (ν.prod ν) ∧
      |(∫ yx, J yx ∂ν.prod ν) -
        (-oneLoopF2 1 la / 2 + 3 * selfVm la / 2) / 2 * photonTail R 0| ≤ 39 / √T := by
  intro R ν J
  let W := fun yx : ℝ × ℝ => selfInnerTailWeight la yx.1 yx.2
  let E := fun yx => J yx - W yx * photonTail R 0
  let G := fun Y : ℝ => (11 + 14 * (1 - Y) ^ (-(1 / 2) : ℝ)) / √T
  have ht := zero_lt_one.trans_le hT
  have ht' := Real.sqrt_pos.2 ht
  have hRT : 1 / T ≤ 1 / √T :=
    one_div_le_one_div_of_le ht' (Real.sqrt_le_self_iff.2 (Or.inr hT))
  have hR : Measurable R := (measurable_vpPhotonT 1 p q).comp
    (measurable_const.prodMk measurable_id)
  have hD := measurable_deriv R
  have hrad : Measurable fun u : (ℝ × ℝ) × ℝ =>
      selfDressedRadial R false (la ^ 2) u.1.1 u.1.2 u.2 := by
    unfold selfDressedRadial selfDocDressed selfDocA1 selfDocA2
    simp only [Bool.false_eq_true, ite_false]
    fun_prop
  have hJ : Measurable J :=
    (hrad.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
  have hW : Measurable W := by
    unfold W selfInnerTailWeight ladderInnerMass selfK1 selfK2
    fun_prop
  have hE : Measurable E := hJ.sub (hW.mul_const _)
  have huv : ∀ᵐ u ∂ν.prod ν, u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2 ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hw : Integrable W (ν.prod ν) := by
    rw [← Measure.restrict_univ (μ := ν.prod ν)]
    refine Measure.integrableOn_of_bounded (s := univ) (M := 3) (by simp [ν])
      hW.aestronglyMeasurable ?_
    simpa only [Measure.restrict_univ] using huv.mono fun u hu => by
      rw [Real.norm_eq_abs]
      exact selfInner_weight_le la hu.1 hu.2
  have hGp : IntervalIntegrable (fun Y : ℝ => (1 - Y) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    have H := intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    simpa only [sub_self, sub_zero] using H.comp_sub_left 1
  have hG : Integrable G ν :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((intervalIntegrable_const.add (hGp.const_mul _)).div_const _)
  have eG : (∫ y, G y ∂ν) = 39 / √T := by
    change (∫ y in Ioo (0 : ℝ) 1, G y) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [G]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
      (hGp.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2) : ℝ))]
    norm_num [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
  have he : ∀ᵐ u ∂ν.prod ν, ‖E u‖ ≤ G u.1 := by
    filter_upwards [huv] with u hu
    have h := (integral_selfInner_radial_eq la hp hpq ht hu.1 hu.2).2
    change J u = _ at h
    change ‖J u - W u * photonTail R 0‖ ≤ _
    rw [Real.norm_eq_abs, h]
    let t := photonTail R (selfInnerTailShift la u.1 u.2)
    let b := selfInnerEndpoint R la u.1 u.2
    let c := ∫ z in Ioi (0 : ℝ), selfInnerRadialCorrection R la u.1 u.2 z
    rw [show W u * t + b + c - W u * photonTail R 0 =
      W u * (t - photonTail R 0) + b + c by ring]
    have h₁ : |W u * (t - photonTail R 0)| ≤ 14 / (√(1 - u.1) * √T) :=
      abs_self_radial_tail_sub_le la hp hpq ht hu.1 hu.2
    have h₂ : |b| ≤ 1 / T := abs_selfInner_endpoint_le la hp hpq ht hu.1 hu.2
    have h₃ : |c| ≤ 10 / √T := (selfInner_correction_slice la hp hpq ht hu.1 hu.2).2
    have hd := sub_nonneg.mpr hu.1.2.le
    calc
      _ ≤ |W u * (t - photonTail R 0)| + |b| + |c| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := add_le_add (add_le_add h₁ (h₂.trans hRT)) h₃
      _ = G u.1 := by
        dsimp only [G]
        rw [Real.rpow_neg hd, ← Real.sqrt_eq_rpow]
        ring
  have hg : Integrable (fun u : ℝ × ℝ => G u.1) (ν.prod ν) := hG.comp_fst ν
  have hei : Integrable E (ν.prod ν) := hg.mono' hE.aestronglyMeasurable he
  have hji : Integrable J (ν.prod ν) := by
    have H := hei.add (hw.mul_const (photonTail R 0))
    refine H.congr (ae_of_all _ fun u => ?_)
    change J u - W u * photonTail R 0 + W u * photonTail R 0 = J u
    exact sub_add_cancel _ _
  have ew : (∫ u, W u ∂ν.prod ν) = (-oneLoopF2 1 la / 2 + 3 * selfVm la / 2) / 2 := by
    rw [← integral_prod_swap W, integral_prod (fun u => W u.swap) hw.swap]
    have eh : (fun x Y => W (Y, x)) = fun x Y =>
        selfK1 Y x * (x / ladderInnerMass 1 la x) +
          selfK2 Y x * (x / ladderInnerMass 1 la x) ^ 2 := by
      funext x Y
      simp only [W, selfInnerTailWeight, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    simp only [Prod.swap_prod_mk, ν, show ∀ x Y : ℝ, W (Y, x) = _ from fun x Y =>
      congrFun (congrFun eh x) Y]
    have em := integral_selfTail_weight hla
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at em
    simp_rw [integral_const_mul] at em
    linarith only [em]
  refine ⟨hji, ?_⟩
  rw [← ew, ← integral_mul_const, ← integral_sub hji (hw.mul_const _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg he).trans_eq ?_
  rw [integral_prod _ hg]
  simp [ν, eG]

/-- The two inner self-energy placements after removing their common tail. -/
theorem abs_uBDT_self_inner_centered_le (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q T : ℝ} (hp : 0 < p) (hpq : p < q) (hT : 1 ≤ T)
    (_hpa : p / P.m ≤ 1) (_hqb : 1 ≤ q / P.m)
    (hpT : (p / P.m) ^ 2 ≠ T) (hqT : (q / P.m) ^ 2 ≠ T) :
    let a := p / P.m
    let b := q / P.m
    |64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * (uBDT P 7 p q T + uBDT P 11 p q T)).re -
      ((-(oneLoopF2 1 a - oneLoopF2 1 b) / 2 + 3 * (selfVm a - selfVm b) / 2) *
        photonTail (vpPhotonT 1 a b T) 0)| ≤ 200 / √T := by
  intro a b
  let R := vpPhotonT 1 a b T
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let J := fun la (u : ℝ × ℝ) => ∫ z in Ioi (0 : ℝ),
    selfDressedRadial R false (la ^ 2) u.1 u.2 z
  let F := fun la => (-oneLoopF2 1 la / 2 + 3 * selfVm la / 2) / 2 * photonTail R 0
  have ha := div_pos hp hm
  have hab := div_lt_div_of_pos_right hpq hm
  have hb := ha.trans hab
  have ht := zero_lt_one.trans_le hT
  have h₁ := uBDT_self_eq_integral_selfDressedRadial P he hm true false hp hpq ht hpT hqT
  have h₂ := uBDT_self_eq_integral_selfDressedRadial P he hm false false hp hpq ht hpT hqT
  obtain ⟨hia, ba⟩ := selfInner_integral_centered ha ha hab.le hT
  obtain ⟨hib, bb⟩ := selfInner_integral_centered hb ha hab.le hT
  change Integrable (J a) (ν.prod ν) at hia
  change Integrable (J b) (ν.prod ν) at hib
  have e : (∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
      selfDressedRadial R false (a ^ 2) Y x z - selfDressedRadial R false (b ^ 2) Y x z) =
      (∫ u, J a u ∂ν.prod ν) - ∫ u, J b u ∂ν.prod ν := by
    rw [← integral_sub hia hib]
    rw [integral_prod (fun u => J a u - J b u) (hia.sub hib)]
    refine setIntegral_congr_fun measurableSet_Ioo fun Y hY => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    exact integral_sub (integral_selfInner_radial_eq a ha hab.le ht hY hx).1
      (integral_selfInner_radial_eq b ha hab.le ht hY hx).1
  change 64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 7 p q T).re = _ at h₁
  change 64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * uBDT P 11 p q T).re = _ at h₂
  rw [e] at h₁ h₂
  rw [mul_add, Complex.add_re, mul_add, h₁, h₂]
  change |((∫ u, J a u ∂ν.prod ν) - ∫ u, J b u ∂ν.prod ν) +
      ((∫ u, J a u ∂ν.prod ν) - ∫ u, J b u ∂ν.prod ν) -
    ((-(oneLoopF2 1 a - oneLoopF2 1 b) / 2 + 3 * (selfVm a - selfVm b) / 2) *
      photonTail R 0)| ≤ _
  rw [show (-(oneLoopF2 1 a - oneLoopF2 1 b) / 2 + 3 * (selfVm a - selfVm b) / 2) *
    photonTail R 0 = 2 * (F a - F b) by dsimp only [F]; ring]
  have e' (A B C D : ℝ) : (A - B) + (A - B) - 2 * (C - D) =
      2 * ((A - C) - (B - D)) := by ring
  rw [e', abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have ba' : |(∫ u, J a u ∂ν.prod ν) - F a| ≤ 39 / √T := ba
  have bb' : |(∫ u, J b u ∂ν.prod ν) - F b| ≤ 39 / √T := bb
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ba' bb'))
    (by norm_num)).trans ?_
  have hroot := Real.sqrt_pos.2 ht
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) hroot.le

end QED.ChainProof.SetCRegDisp

end

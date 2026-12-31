module

public import QED.FourLoop.MuonTau.Kernel
public import QED.TotalProof.LeptonInt
public import QED.Polylog.ParamHPL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Mass ordering for the integrals with a positive photon weight -/

@[expose] public section

open MeasureTheory Set Real
open QED.TotalProof.LeptonInt

namespace QED.FourLoop.MuonTau

private theorem photon_nonneg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ x ^ 2 / (1 - x) := div_nonneg (sq_nonneg _) (by linarith [hx.2])

theorem bubble_nonneg (y : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ bubble y x := piHatTwo_sq_mul_nonneg y (photon_nonneg hx)

theorem bubble_le {y z x : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hx : x ∈ Ioo (0 : ℝ) 1) :
    bubble y x ≤ bubble z x :=
  piHatTwo_sq_mul_mono (by simpa [abs_of_nonneg hy, abs_of_nonneg (hy.trans hyz)] using hyz)
    (photon_nonneg hx)

theorem polarization_nonneg (y : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ polarization y x := piHatFour_sq_mul_nonneg y (photon_nonneg hx)

theorem polarization_le {y z x : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z)
    (hx : x ∈ Ioo (0 : ℝ) 1) : polarization y x ≤ polarization z x :=
  piHatFour_sq_mul_mono (by simpa [abs_of_nonneg hy, abs_of_nonneg (hy.trans hyz)] using hyz)
    (photon_nonneg hx)

private theorem bubble_meas (y : ℝ) :
    AEStronglyMeasurable (bubble y) (volume.restrict (Ioo 0 1)) := by
  apply AEMeasurable.aestronglyMeasurable
  refine aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun x hx z hz h => ?_
  unfold bubble
  refine piHatTwo_mono (mul_nonneg (sq_nonneg _) (photon_nonneg hx)) ?_
  gcongr
  · linarith [hz.2]
  · exact hx.1.le

private theorem bubble_le_log {y x : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    bubble y x ≤ |log (1 - x)| := by
  have h := bubble_le hy.1 hy.2 hx
  have h' := piHatTwo_photon_le_log hx
  simp only [bubble, one_pow, one_mul] at h ⊢
  have hl : log (1 - x) ≤ 0 := log_nonpos (by linarith [hx.2]) (by linarith [hx.1])
  rw [abs_of_nonpos hl]
  linarith

/-- Three one-loop insertions are absolutely integrable at any three ratios in `[0,1]`. -/
theorem integrable_bubble_triple {a b c : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) :
    IntervalIntegrable (fun x => (1 - x) * bubble a x * bubble b x * bubble c x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Integrable.mono' (QED.Polylog.ParamHPL.integrableOn_abs_log_one_sub_pow_Ioo 3)
    ((((aestronglyMeasurable_const.sub aestronglyMeasurable_id).mul (bubble_meas a)).mul
      (bubble_meas b)).mul (bubble_meas c)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hw : 0 ≤ 1 - x := by linarith [hx.2]
  have h1 := bubble_nonneg a hx
  have h2 := bubble_nonneg b hx
  have h3 := bubble_nonneg c hx
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 - x) * bubble a x * bubble b x * bubble c x
      ≤ 1 * |log (1 - x)| * |log (1 - x)| * |log (1 - x)| := by
        gcongr
        · linarith [hx.1]
        · exact bubble_le_log ha hx
        · exact bubble_le_log hb hx
        · exact bubble_le_log hc hx
    _ = |log (1 - x)| ^ 3 := by ring

private theorem integrable_singleIa {y : ℝ} (hy : y ∈ Icc 0 1) :
    IntervalIntegrable (fun x => (1 - x) *
      (3 * bubble 1 x ^ 2 * bubble y x + 3 * bubble 1 x * bubble y x ^ 2 + bubble y x ^ 3))
      volume 0 1 := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  refine (((integrable_bubble_triple h1 h1 hy).const_mul 3).add
    ((integrable_bubble_triple h1 hy hy).const_mul 3)).add (integrable_bubble_triple hy hy hy) |>.congr ?_
  intro x hx
  ring

private theorem integrable_mixedIa {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    IntervalIntegrable (fun x => (1 - x) *
      (6 * bubble 1 x * bubble y x * bubble z x + 3 * bubble y x ^ 2 * bubble z x +
        3 * bubble y x * bubble z x ^ 2)) volume 0 1 := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  refine (((integrable_bubble_triple h1 hy hz).const_mul 6).add
    ((integrable_bubble_triple hy hy hz).const_mul 3)).add
      ((integrable_bubble_triple hy hz hz).const_mul 3) |>.congr ?_
  intro x hx
  ring

/-- The single-species I(a) integral increases with the ratio throughout `[0,1]`. -/
theorem singleIa_mono : MonotoneOn singleIa (Icc 0 1) := by
  intro y hy z hz hyz
  unfold singleIa
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (integrable_singleIa hy)
    (integrable_singleIa hz) fun x hx => ?_
  have h := bubble_le hy.1 hyz hx
  have h1 := bubble_nonneg 1 hx
  have h2 := bubble_nonneg y hx
  have h3 := bubble_nonneg z hx
  have hw : 0 ≤ 1 - x := by linarith [hx.2]
  gcongr

/-- The mixed I(a) integral increases in each mass ratio. -/
theorem mixedIa_mono {a b c d : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1) (hab : a ≤ b) (hcd : c ≤ d) :
    mixedIa a c ≤ mixedIa b d := by
  unfold mixedIa
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (integrable_mixedIa ha hc)
    (integrable_mixedIa hb hd) fun x hx => ?_
  have h := bubble_le ha.1 hab hx
  have h' := bubble_le hc.1 hcd hx
  have h1 := bubble_nonneg 1 hx
  have h2 := bubble_nonneg a hx
  have h3 := bubble_nonneg b hx
  have h4 := bubble_nonneg c hx
  have h5 := bubble_nonneg d hx
  have hw : 0 ≤ 1 - x := by linarith [hx.2]
  gcongr

/-- One bubble and one two-loop insertion, including their photon weight, are integrable. -/
theorem integrable_bubble_polarization {y z : ℝ} (hy : y ∈ Icc 0 1) :
    IntervalIntegrable (fun x => (1 - x) * bubble y x * polarization z x) volume 0 1 := by
  obtain ⟨C, hC, hbound⟩ := piHatFour_le_mul
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine Integrable.mono' ((QED.Polylog.ParamHPL.integrableOn_abs_log_one_sub_pow_Ioo 1).const_mul
    (z ^ 2 * C)) ?_ ?_
  · have hm : AEStronglyMeasurable (polarization z) (volume.restrict (Ioo 0 1)) := by
      apply AEMeasurable.aestronglyMeasurable
      refine aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun x hx t ht h => ?_
      unfold polarization
      refine piHatFour_mono (mul_nonneg (sq_nonneg _) (photon_nonneg hx)) ?_
      gcongr
      · linarith [ht.2]
      · exact hx.1.le
    exact ((aestronglyMeasurable_const.sub aestronglyMeasurable_id).mul (bubble_meas y)).mul hm
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hw : 0 < 1 - x := by linarith [hx.2]
    have hp := bubble_nonneg y hx
    have hq := polarization_nonneg z hx
    have hh := hbound _ (mul_nonneg (sq_nonneg z) (photon_nonneg hx))
    have hq' : (1 - x) * polarization z x ≤ z ^ 2 * C := by
      calc (1 - x) * polarization z x ≤ (1 - x) * (z ^ 2 * (x ^ 2 / (1 - x)) * C) :=
            mul_le_mul_of_nonneg_left hh hw.le
        _ = z ^ 2 * x ^ 2 * C := by field_simp
        _ ≤ z ^ 2 * C := by
          have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
          calc z ^ 2 * x ^ 2 * C ≤ z ^ 2 * 1 * C := by gcongr
            _ = _ := by ring
    rw [Real.norm_of_nonneg (by positivity), pow_one]
    calc (1 - x) * bubble y x * polarization z x = ((1 - x) * polarization z x) * bubble y x := by ring
      _ ≤ (z ^ 2 * C) * |log (1 - x)| := mul_le_mul hq' (bubble_le_log hy hx) hp (by positivity)

private theorem integrable_singleIb {y : ℝ} (hy : y ∈ Icc 0 1) :
    IntervalIntegrable (fun x => 2 * (1 - x) *
      (bubble 1 x * polarization y x + bubble y x * polarization 1 x +
        bubble y x * polarization y x)) volume 0 1 := by
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  refine (((integrable_bubble_polarization (z := y) h1).add
    (integrable_bubble_polarization (z := 1) hy)).add
    (integrable_bubble_polarization (z := y) hy)).const_mul 2 |>.congr ?_
  intro x hx
  ring

private theorem integrable_mixedIb {y z : ℝ} (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    IntervalIntegrable (fun x => 2 * (1 - x) *
      (bubble y x * polarization z x + bubble z x * polarization y x)) volume 0 1 := by
  refine ((integrable_bubble_polarization (z := z) hy).add
    (integrable_bubble_polarization (z := y) hz)).const_mul 2 |>.congr ?_
  intro x hx
  ring

/-- The single-species I(b) integral increases with the ratio. -/
theorem singleIb_mono : MonotoneOn singleIb (Icc 0 1) := by
  intro y hy z hz hyz
  unfold singleIb
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (integrable_singleIb hy)
    (integrable_singleIb hz) fun x hx => ?_
  have h := bubble_le hy.1 hyz hx
  have h' := polarization_le hy.1 hyz hx
  have h1 := bubble_nonneg 1 hx
  have h2 := bubble_nonneg y hx
  have h3 := bubble_nonneg z hx
  have h4 := polarization_nonneg 1 hx
  have h5 := polarization_nonneg y hx
  have h6 := polarization_nonneg z hx
  have hw : 0 ≤ 1 - x := by linarith [hx.2]
  gcongr

/-- The mixed I(b) integral increases in both mass ratios. -/
theorem mixedIb_mono {a b c d : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1) (hab : a ≤ b) (hcd : c ≤ d) :
    mixedIb a c ≤ mixedIb b d := by
  unfold mixedIb
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (integrable_mixedIb ha hc)
    (integrable_mixedIb hb hd) fun x hx => ?_
  have h := bubble_le ha.1 hab hx
  have h' := bubble_le hc.1 hcd hx
  have h'' := polarization_le ha.1 hab hx
  have h''' := polarization_le hc.1 hcd hx
  have h1 := bubble_nonneg a hx
  have h2 := bubble_nonneg b hx
  have h3 := bubble_nonneg c hx
  have h4 := bubble_nonneg d hx
  have h5 := polarization_nonneg a hx
  have h6 := polarization_nonneg b hx
  have h7 := polarization_nonneg c hx
  have h8 := polarization_nonneg d hx
  have hw : 0 ≤ 1 - x := by linarith [hx.2]
  gcongr

end QED.FourLoop.MuonTau
end

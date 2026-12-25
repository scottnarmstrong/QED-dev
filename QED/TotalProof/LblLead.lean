/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Basic
public import QED.TotalProof.LblConstDefs
import QED.Polylog.ConstBounds
import QED.TotalProof.LblConstAngFinal
import QED.TotalProof.LblLastValue
import QED.TotalProof.LblOrderMap
import QED.TotalProof.LblRemInt
import QED.TotalProof.LblScaleReduction
import QED.TotalProof.LblTriClosed

/-!
# The leading constant of the light-by-light term

The coefficient `lblLead` of `m²` in the light-by-light integral of a heavy lepton is
`3 / 2 * ζ(3) - 19 / 16`. The proof integrates the common scale of the two photon momenta, then the
two Feynman variables, sums over the six orderings of the three momenta, and integrates the angle
and the ratio of the momenta.

## Main results

* `lblLead_eq`: the exact value.
* `abs_lblLead_sub_le`: the decimal value `0.6156`, with an error of at most `0.0025`.
-/

public section

open MeasureTheory Set
open QED.Polylog (zeta3)

namespace QED.TotalProof.Lbl

/-! ### The loop functions at the shape of a triangle -/

private theorem Shape.swap_right {a b c : ℝ} (h : Shape a b c) : Shape a c b := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨⟨h1, h3, h2⟩, ?_, ?_, h7, h6⟩
  · unfold triDisc at *; linarith
  · rwa [add_comm]

private theorem Shape.swap_left {a b c : ℝ} (h : Shape a b c) : Shape b a c := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  refine ⟨⟨h2, h1, h3⟩, ?_, h6, h5, ?_⟩
  · unfold triDisc at *; linarith
  · rwa [add_comm]

/-- The twelve integrated loop functions in closed form. -/
theorem scaleFun_eq_closedFun {a b c : ℝ} (h : Shape a b c) (i : Fin 12) :
    scaleFun a b c i = closedFun a b c i := by
  have h132 := h.swap_right
  have h312 := h132.swap_left
  have h321 := h312.swap_right
  fin_cases i
  · exact integral_scaleP h
  · exact integral_scaleP h132
  · exact integral_scaleQ h
  · exact integral_scaleQ h132
  · exact integral_scaleR h
  · exact integral_scaleR h312
  · exact integral_scaleR h132
  · exact integral_scaleS h321
  · exact integral_scaleS h
  · exact integral_scaleT h
  · have := integral_scaleU h132
    simp only [scaleFun, scaleInt, closedFun]
    simpa [intervalIntegral.integral_neg] using this
  · exact integral_scaleU h

/-- Almost every shape is a nondegenerate triangle without a right angle. -/
theorem ae_shape :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict shapeDomain, Shape (p.1 ^ 2) 1 (thirdSq p.1 1 p.2) := by
  have hm : MeasurableSet shapeDomain := measurableSet_Ioi.prod measurableSet_Ioo
  rw [ae_restrict_iff' hm]
  have key : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 ∧ p.2 ≠ -p.1 ∧ p.1 * p.2 ≠ -1 := by
    have hms : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 0 ∧ p.2 ≠ -p.1 ∧ p.1 * p.2 ≠ -1} := by
      refine (measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        ((measurableSet_eq_fun measurable_snd measurable_fst.neg).compl.inter
          (measurableSet_eq_fun (measurable_fst.mul measurable_snd) measurable_const).compl)
    rw [Measure.ae_prod_iff_ae_ae hms]
    refine Filter.Eventually.of_forall fun q => ?_
    have h1 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    have h2 : ∀ᵐ t : ℝ, t ≠ -q := by simp [ae_iff]
    have h3 : ∀ᵐ t : ℝ, t ≠ -1 / q := by simp [ae_iff]
    filter_upwards [h1, h2, h3] with t a b c
    refine ⟨a, b, fun h => ?_⟩
    have hq : q ≠ 0 := by rintro rfl; simp at h
    exact c (by field_simp; linarith)
  filter_upwards [key] with p hp hd
  obtain ⟨h1, h2, h3⟩ := hp
  have hq : 0 < p.1 := hd.1
  have ht : -1 < p.2 ∧ p.2 < 1 := hd.2
  have hd : 0 < 1 - p.2 ^ 2 := by nlinarith
  refine ⟨⟨by positivity, one_pos, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold thirdSq; nlinarith [sq_nonneg (p.1 * p.2 + 1), mul_pos (pow_pos hq 2) hd, sq_nonneg (p.1
        + p.2)]
  · unfold triDisc thirdSq; nlinarith [mul_pos (pow_pos hq 2) hd]
  · intro h; unfold thirdSq at h; exact h3 (by nlinarith)
  · intro h; unfold thirdSq at h
    have : p.1 * (p.1 + p.2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact hq.ne' h
    · exact h2 (by linarith)
  · intro h; unfold thirdSq at h
    have : p.1 * p.2 = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact hq.ne' h
    · exact h1 h

/-! ### The constant -/

/-- **The leading constant of the light-by-light term** is `3 / 2 * ζ(3) - 19 / 16`. -/
theorem lblLead_eq : lblLead = 3 / 2 * zeta3 - 19 / 16 := by
  have h0 := leadReduction integrableOn_leadKernel_mul_loopInt
  have hae : shapeInt =ᵐ[volume.restrict shapeDomain] shapeClosed := by
    filter_upwards [ae_shape] with p hp
    unfold shapeInt shapeClosed
    simp only [scaleFun_eq_closedFun hp]
  have hint : IntegrableOn shapeClosed shapeDomain := h0.1.congr hae
  rw [h0.2, integral_congr_ae hae, integral_shapeClosed hint, ← integral_lastInt,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ q : ℝ, q ≠ 1 := by simp [ae_iff]
  filter_upwards [h1] with q hq1 hq
  rw [uIoc_of_le zero_le_one] at hq
  rw [integral_angle hq.1 (lt_of_le_of_ne hq.2 hq1)]
  unfold lastInt
  field_simp

/-- The leading constant of the light-by-light term is `0.6156` up to `0.0025`. -/
theorem abs_lblLead_sub_le : |lblLead - 0.6156| ≤ 0.0025 := by
  have h1 := QED.Polylog.zeta3_gt_d18
  have h2 := QED.Polylog.zeta3_lt_d18
  rw [lblLead_eq, abs_le]
  constructor <;> norm_num <;> linarith

end QED.TotalProof.Lbl

end

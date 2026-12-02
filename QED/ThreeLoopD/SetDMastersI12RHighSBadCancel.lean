/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadChart
public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Int
import QED.ThreeLoopD.SetDMastersI12RHighSBadRho

/-!
# Set (d), master `I₁₂`: exact cancellation of the truncated negative term

The weighted `G₁` term on the chart region from
`QED/ThreeLoopD/SetDMastersI12RHighSBadPt.lean` is exactly the subtracted
`Φ₀(X,Y)` contribution of `R₁`. The two regions differ under the chart
only at the measure-zero plane `s=1`.
-/

public section

open Set Filter MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The weighted main term on the truncated chart region. -/
@[expose] noncomputable def i12HSMainWeighted (ε : ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  ((1 - p.1 * p.2.1 : ℝ) : ℂ) ^ (-ε) * (i12SecWt ε p.1 p.2.1 *
    i12HSG1 ε p.1 p.2.1 p.2.2)

private theorem measurable_i12HSChart : Measurable i12HSChart := by
  unfold i12HSChart
  fun_prop

private theorem i12HSChart_plane_null : volume {p : ℝ × ℝ × ℝ | p.2.1 = 1} = 0 := by
  have he : {p : ℝ × ℝ × ℝ | p.2.1 = 1} =
      (univ : Set ℝ) ×ˢ (({1} : Set ℝ) ×ˢ (univ : Set ℝ)) := by
    ext p
    simp
  rw [he]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    measure_singleton, zero_mul, mul_zero]

/-- The chart's preimage of the cube agrees almost everywhere with the two sectors. -/
theorem i12HSChart_preimage_cube :
    (i12HSChart ⁻¹' i12Cube) =ᵐ[(volume : Measure (ℝ × ℝ × ℝ))] i12HSReg := by
  have hn : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.2.1 ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not] using i12HSChart_plane_null
  filter_upwards [hn] with p hp
  change (i12HSChart p ∈ i12Cube) = (p ∈ i12Cube ∪ i12HSDom)
  apply propext
  rcases p with ⟨x, s, u⟩
  change (x ∈ Ioo (0 : ℝ) 1 ∧ x * s ∈ Ioo (0 : ℝ) 1 ∧ u ∈ Ioo (0 : ℝ) 1) ↔ _
  constructor
  · intro h
    obtain ⟨hx, ht, hu⟩ := h
    have hs : 0 < s := pos_of_mul_pos_right ht.1 hx.1.le
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · exact Or.inl ⟨hx, ⟨hs, hlt⟩, hu⟩
    · have hxs : x < s⁻¹ := by
        rw [← one_div, lt_div_iff₀ hs]
        exact ht.2
      exact Or.inr ⟨hgt, ⟨hx.1, hxs⟩, hu⟩
  · rintro (⟨hx, hs, hu⟩ | ⟨hs, hx, hu⟩)
    · exact ⟨hx, ⟨mul_pos hx.1 hs.1, (mul_lt_of_lt_one_right hx.1 hs.2).trans hx.2⟩, hu⟩
    · have hss : (1 : ℝ) < s := hs
      have hsp := zero_lt_one.trans hss
      have ht : x * s < 1 := by
        have h := hx.2
        rwa [← one_div, lt_div_iff₀ hsp] at h
      exact ⟨⟨hx.1, hx.2.trans (inv_lt_one_of_one_lt₀ hss)⟩, ⟨mul_pos hx.1 hsp, ht⟩, hu⟩

/-- The weighted chart integral supplies the negative term of `R₁` with the opposite sign. -/
theorem i12HS_main_weighted_integral {ε : ℂ} (hε : ‖ε‖ < 1 / 100) (h0 : 0 < ε.re) :
    IntegrableOn (i12HSMainWeighted ε) i12HSReg ∧
    (∫ p in i12HSReg, i12HSMainWeighted ε p) =
      ∫ p in i12Cube, i12HSR1Negative ε (p.1 * (1 - p.1)) p.2.1 p.2.2 := by
  let f : ℝ × ℝ × ℝ → ℂ := fun p => i12HSR1Negative ε p.1 p.2.1 p.2.2
  have hf : Measurable f := by
    dsimp [f, i12HSR1Negative, i12Wt, i12Phi0]
    fun_prop
  obtain ⟨hi, hv⟩ := i12HS_symmetrize_c hf (integrableOn_i12HSR1Phi0_terms hε h0).2
  let g : ℝ × ℝ × ℝ → ℂ := fun p => f (p.1 * i12H p.1, p.2)
  have hc : MeasurableSet i12Cube :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hs : MeasurableSet (i12HSChart ⁻¹' i12Cube) := measurable_i12HSChart hc
  have h := i12HS_chart_scale hc (fun p hp => hp.1.1) g
  have he : EqOn (fun p => (p.1 : ℂ) * g (i12HSChart p))
      (i12HSMainWeighted ε) (i12HSChart ⁻¹' i12Cube) := by
    intro p hp
    have hP : i12HSChart p ∈ i12Cube := hp
    have hx : p.1 ∈ Ioo (0 : ℝ) 1 := hP.1
    have hu : p.2.2 ∈ Ioo (0 : ℝ) 1 := hP.2.2
    have ht : 0 < p.1 * p.2.1 := hP.2.1.1
    have hs₀ : 0 < p.2.1 := pos_of_mul_pos_right ht hx.1.le
    dsimp [g, f, i12HSChart, i12HSMainWeighted]
    rw [i12HSR1Negative_eq_full, i12HS_main_chart ε hx hs₀ hu]
    ring
  have hr := Measure.restrict_congr_set i12HSChart_preimage_cube
  refine ⟨?_, ?_⟩
  · unfold IntegrableOn
    rw [← hr]
    exact IntegrableOn.congr_fun (h.1.1 hi) he hs
  · rw [← hr]
    exact (setIntegral_congr_fun hs he).symm.trans (h.2.symm.trans hv.symm)

end QED.ThreeLoopD

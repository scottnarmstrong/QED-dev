/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadR1Pt
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Set (d), master `I₁₂`: one-dimensional changes of variable in `R₁`

For fixed `u`, both maps in
`QED/ThreeLoopD/SetDMastersI12RHighSBadR1Pt.lean` are increasing on the relevant
closed interval and take its endpoints to `0` and `1`. The two slice integrals
and their integrability conditions follow by the Jacobian theorem.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The positive contribution containing `Φ₀(X/(1-X),Y)` in `R₁`. -/
@[expose] noncomputable def i12HSR1Positive (ε : ℂ) (c t u : ℝ) : ℂ :=
  i12Wt ε c t u * ((1 - u * t : ℝ) : ℂ) ^ (1 - 3 * ε) *
    i12Phi0 ε (u * t / (1 - u * t)) ((1 - u) * c)

/-- The contribution `W Φ₀(X,Y)` subtracted in `R₁`. -/
@[expose] noncomputable def i12HSR1Negative (ε : ℂ) (c t u : ℝ) : ℂ :=
  i12Wt ε c t u * i12Phi0 ε (u * t) ((1 - u) * c)

/-- The derivative of the positive slice map. -/
theorem hasDerivAt_i12HSR1PosT {u z : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hz : 0 ≤ z) :
    HasDerivAt (i12HSR1PosT u) (i12HSR1PosJ u z) z := by
  have hn := sub_pos.mpr hu.2
  have hA : 0 < 1 + z * (1 - u) := by positivity
  have hu₀ := hu.1
  have hb : u * (1 + z * (1 - u)) ≠ 0 := mul_ne_zero hu₀.ne' hA.ne'
  have d := (hasDerivAt_id z).mul_const (1 - u)
  refine (d.div ((d.const_add 1).const_mul u) hb).congr_deriv ?_
  simp only [i12HSR1PosJ, id_eq, one_mul]
  field_simp [hu₀.ne', hA.ne', hb]
  ring

/-- The positive slice map is strictly increasing on its closed interval. -/
theorem i12HSR1Pos_mono {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (i12HSR1PosT u) (Icc 0 (u / (1 - u) ^ 2)) := by
  intro z hz z' hz' hlt
  have hv := sub_pos.mpr hu.2
  have hu₀ := hu.1
  have hf : 0 < u * (1 + z * (1 - u)) := by have := hz.1; positivity
  have hg : 0 < u * (1 + z' * (1 - u)) := by have := hz'.1; positivity
  unfold i12HSR1PosT
  rw [div_lt_div_iff₀ hf hg]
  have h := mul_pos (mul_pos hu₀ hv) (sub_pos.mpr hlt)
  nlinarith only [h]

/-- The positive slice map covers the whole open unit interval. -/
theorem i12HSR1Pos_img {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    i12HSR1PosT u '' Ioo 0 (u / (1 - u) ^ 2) = Ioo 0 1 := by
  have hu₀ := hu.1
  have hv := sub_pos.mpr hu.2
  have hR : 0 ≤ u / (1 - u) ^ 2 := by positivity
  have hc : ContinuousOn (i12HSR1PosT u) (Icc 0 (u / (1 - u) ^ 2)) :=
    fun z hz => (hasDerivAt_i12HSR1PosT hu hz.1).continuousAt.continuousWithinAt
  have ht : i12HSR1PosT u (u / (1 - u) ^ 2) = 1 := by
    have ha : 0 < 1 + u / (1 - u) ^ 2 * (1 - u) := by positivity
    unfold i12HSR1PosT
    field_simp [hu₀.ne', hv.ne', ha.ne']
    ring
  rw [hc.image_Ioo_of_strictMonoOn hR (i12HSR1Pos_mono hu), ht]
  simp only [i12HSR1PosT, zero_mul, zero_div]

private theorem hasDerivAt_i12HSR1NegT (u z : ℝ) :
    HasDerivAt (i12HSR1NegT u) ((1 - u) / u) z := by
  change HasDerivAt (fun x : ℝ => x * (1 - u) / u) ((1 - u) / u) z
  simpa only [id_eq, one_mul] using (((hasDerivAt_id z).mul_const (1 - u)).div_const u)

private theorem i12HSR1Neg_img {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    i12HSR1NegT u '' Ioo 0 (u / (1 - u)) = Ioo 0 1 := by
  have hu₀ := hu.1
  have hv := sub_pos.mpr hu.2
  have hc : Continuous (i12HSR1NegT u) := continuous_iff_continuousAt.2 fun z =>
    (hasDerivAt_i12HSR1NegT u z).continuousAt
  have hm : StrictMono (i12HSR1NegT u) := by
    intro x y h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h hv) hu₀
  rw [hc.image_Ioo_of_strictMono hm]
  simp only [i12HSR1NegT, zero_mul, zero_div]
  have he : u / (1 - u) * (1 - u) / u = 1 := by field_simp [hu₀.ne', hv.ne']
  rw [he]

/-- The pullback with absolute Jacobian for the positive slice. -/
theorem i12HSR1Pos_pulled_eq (ε : ℂ) {c u : ℝ} (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1) :
    EqOn (fun z => |i12HSR1PosJ u z| • i12HSR1Positive ε c (i12HSR1PosT u z) u)
      (fun z => i12HSR1Mellin ε c z * i12HSURaw ε z u) (Ioo 0 (u / (1 - u) ^ 2)) := by
  intro z hz
  have hz₀ := hz.1
  have hu₀ := hu.1
  have hv := sub_pos.mpr hu.2
  have hJ : 0 < i12HSR1PosJ u z := by unfold i12HSR1PosJ; positivity
  have hb : 0 < u - z * (1 - u) ^ 2 := sub_pos.mpr ((lt_div_iff₀ (by positivity)).1 hz.2)
  dsimp only
  rw [abs_of_pos hJ, Complex.real_smul, i12HSR1Positive]
  have h := i12HSR1Pos_transport ε hc hz.1 hu hb
  dsimp only at h
  linear_combination h

private theorem i12HSR1Neg_pulled_eq (ε : ℂ) {c u : ℝ} (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1) :
    EqOn (fun z => |(1 - u) / u| • i12HSR1Negative ε c (i12HSR1NegT u z) u)
      (fun z => i12HSR1Mellin ε c z * ((u - z * (1 - u) : ℝ) : ℂ) ^ (-ε))
      (Ioo 0 (u / (1 - u))) := by
  intro z hz
  have hv := sub_pos.mpr hu.2
  have hb : 0 < u - z * (1 - u) := sub_pos.mpr ((lt_div_iff₀ hv).1 hz.2)
  dsimp only
  rw [abs_of_pos (div_pos hv hu.1), Complex.real_smul, i12HSR1Negative]
  have h := i12HSR1Neg_transport ε hc hz.1 hu hb
  dsimp only at h
  linear_combination h

/-- Transport of the positive slice, with integrability on both sides equivalent. -/
theorem i12HSR1Pos_cov (ε : ℂ) {c u : ℝ} (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (IntegrableOn (fun t => i12HSR1Positive ε c t u) (Ioo 0 1) ↔
      IntegrableOn (fun z => i12HSR1Mellin ε c z * i12HSURaw ε z u)
        (Ioo 0 (u / (1 - u) ^ 2))) ∧
    (∫ t in Ioo (0 : ℝ) 1, i12HSR1Positive ε c t u) =
      ∫ z in Ioo (0 : ℝ) (u / (1 - u) ^ 2), i12HSR1Mellin ε c z * i12HSURaw ε z u := by
  let s := Ioo (0 : ℝ) (u / (1 - u) ^ 2)
  have hs : MeasurableSet s := measurableSet_Ioo
  have hd : ∀ z ∈ s, HasDerivWithinAt (i12HSR1PosT u) (i12HSR1PosJ u z) s z :=
    fun z hz => (hasDerivAt_i12HSR1PosT hu hz.1.le).hasDerivWithinAt
  have hinj := ((i12HSR1Pos_mono hu).mono Ioo_subset_Icc_self).injOn
  have he := i12HSR1Pos_pulled_eq ε hc hu
  constructor
  · rw [← i12HSR1Pos_img hu, integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hinj]
    exact ⟨fun h => h.congr_fun he hs, fun h => h.congr_fun he.symm hs⟩
  · rw [← i12HSR1Pos_img hu, integral_image_eq_integral_abs_deriv_smul hs hd hinj]
    exact setIntegral_congr_fun hs he

/-- Transport of the subtracted slice, with integrability on both sides equivalent. -/
theorem i12HSR1Neg_cov (ε : ℂ) {c u : ℝ} (hc : 0 < c) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (IntegrableOn (fun t => i12HSR1Negative ε c t u) (Ioo 0 1) ↔
      IntegrableOn
        (fun z => i12HSR1Mellin ε c z * ((u - z * (1 - u) : ℝ) : ℂ) ^ (-ε))
        (Ioo 0 (u / (1 - u)))) ∧
    (∫ t in Ioo (0 : ℝ) 1, i12HSR1Negative ε c t u) =
      ∫ z in Ioo (0 : ℝ) (u / (1 - u)), i12HSR1Mellin ε c z *
        ((u - z * (1 - u) : ℝ) : ℂ) ^ (-ε) := by
  let s := Ioo (0 : ℝ) (u / (1 - u))
  have hs : MeasurableSet s := measurableSet_Ioo
  have hd : ∀ z ∈ s, HasDerivWithinAt (i12HSR1NegT u) ((1 - u) / u) s z :=
    fun z _ => (hasDerivAt_i12HSR1NegT u z).hasDerivWithinAt
  have hv := sub_pos.mpr hu.2
  have hinj : InjOn (i12HSR1NegT u) s := by
    have hm : StrictMono (i12HSR1NegT u) := fun _ _ h =>
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h hv) hu.1
    exact hm.injective.injOn
  have he := i12HSR1Neg_pulled_eq ε hc hu
  constructor
  · rw [← i12HSR1Neg_img hu, integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hinj]
    exact ⟨fun h => h.congr_fun he hs, fun h => h.congr_fun he.symm hs⟩
  · rw [← i12HSR1Neg_img hu, integral_image_eq_integral_abs_deriv_smul hs hd hinj]
    exact setIntegral_congr_fun hs he

/-- Equivalent orderings of the positive term's slice region. -/
theorem i12HSR1Pos_slice_iff {w u : ℝ} (hw : 0 ≤ w) (hu : u ∈ Ioo (0 : ℝ) 1) :
    w * (1 + w) < u / (1 - u) ^ 2 ↔ w / (1 + w) < u := by
  have h₁ : 0 < 1 + w := by linarith
  have h₂ := sub_pos.mpr hu.2
  have h₃ : 0 < (1 + w) * (1 + w * (1 - u)) := by positivity
  rw [lt_div_iff₀ (sq_pos_of_pos h₂), div_lt_iff₀ h₁]
  have he : u - w * (1 + w) * (1 - u) ^ 2 =
      (u * (1 + w) - w) * (1 + w * (1 - u)) := by ring
  have hf : 0 < 1 + w * (1 - u) := by positivity
  rw [← sub_pos, he, mul_pos_iff_of_pos_right hf, sub_pos]

/-- Equivalent orderings of the subtracted term's slice region. -/
theorem i12HSR1Neg_slice_iff {z u : ℝ} (hz : 0 ≤ z) (hu : u ∈ Ioo (0 : ℝ) 1) :
    z < u / (1 - u) ↔ z / (1 + z) < u := by
  have h₁ : 0 < 1 + z := by linarith
  rw [lt_div_iff₀ (sub_pos.mpr hu.2), div_lt_iff₀ h₁]
  constructor <;> intro h <;> linarith only [h]

end QED.ThreeLoopD

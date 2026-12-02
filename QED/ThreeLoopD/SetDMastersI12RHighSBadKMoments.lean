/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKParts

/-!
# Set (d), master I₁₂: reduction to one quadratic beta moment

The contiguous identities express both neighbouring powers of
(1-sigma^2) by the central moment and its scale derivative.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

/-- The regulator beta weight integrated over the angular coordinate. -/
@[expose] noncomputable def i12HSBadKBase (ε : ℂ) : ℂ :=
  ∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (2 * ε - 1) σ

/-- The central quadratic beta moment. -/
@[expose] noncomputable def i12HSBadKMoment (ε : ℂ) (x : ℝ) : ℂ :=
  ∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (2 * ε - 1) σ * i12HSBadKPower (-3 * ε) x σ

/-- The pointwise scale derivative integrated over the angular coordinate. -/
@[expose] noncomputable def i12HSBadKMomentSlope (ε : ℂ) (x : ℝ) : ℂ :=
  (-2 * (-3 * ε) * (x : ℂ)) *
    (∫ σ in Ioo (0 : ℝ) 1, ((σ ^ 2 : ℝ) : ℂ) *
      i12HSBadKWeight (2 * ε - 1) σ * i12HSBadKPower (-3 * ε - 1) x σ)

/-- The subtracted central moment. -/
@[expose] noncomputable def i12HSBadKMomentDelta (ε : ℂ) (x : ℝ) : ℂ :=
  ∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (2 * ε - 1) σ * i12HSBadKDifference (-3 * ε) x σ

/-- The lower subtracted moment. -/
@[expose] noncomputable def i12HSBadKMomentLower (ε : ℂ) (x : ℝ) : ℂ :=
  ∫ σ in Ioo (0 : ℝ) 1,
    i12HSBadKWeight (2 * ε - 1 - 1) σ * i12HSBadKDifference (-3 * ε) x σ

/-- The higher ordinary moment. -/
@[expose] noncomputable def i12HSBadKMomentHigher (ε : ℂ) (x : ℝ) : ℂ :=
  ∫ σ in Ioo (0 : ℝ) 1,
    i12HSBadKWeight (2 * ε - 1 + 1) σ * i12HSBadKPower (-3 * ε) x σ

theorem i12HSBadKMomentDelta_eq {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadKMomentDelta ε x =
      i12HSBadKMoment ε x - i12HSBadKWeight (-3 * ε) x * i12HSBadKBase ε := by
  let b := 2 * ε - 1
  let a := -3 * ε
  have hb : -1 < b.re := by unfold b; simp; linarith
  have h := integrableOn_i12HSBadKMoment hb a hx
  have hW := integrableOn_i12HSBadKWeight hb
  unfold i12HSBadKMomentDelta i12HSBadKDifference
  simp_rw [mul_sub]
  rw [integral_sub h (hW.mul_const _), integral_mul_const, mul_comm
    (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ)]
  rfl

theorem i12HSBadKMomentLower_mul {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    2 * (2 * ε - 1) * i12HSBadKMomentLower ε x =
      (2 * (2 * ε - 1) + 1) * i12HSBadKMomentDelta ε x +
        (x : ℂ) * i12HSBadKMomentSlope ε x := by
  have hb : -1 < (2 * ε - 1).re := by simp; linarith
  have ha : (-3 * ε).re ≤ 1 := by simp; linarith
  have h := i12HSBadK_contiguous hb ha hx
  unfold i12HSBadKMomentLower i12HSBadKMomentDelta i12HSBadKMomentSlope
  push_cast at h ⊢
  linear_combination h

private theorem i12HSBadKD_succ (a : ℂ) {x σ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : σ ∈ Ioo (0 : ℝ) 1) :
    i12HSBadKDifference (a + 1) x σ =
      (i12HSBadKUnit x : ℂ) * i12HSBadKDifference a x σ +
        (x : ℂ) ^ 2 * (i12HSBadKUnit σ : ℂ) * i12HSBadKPower a x σ := by
  obtain ⟨hq, hg, -⟩ := i12HSBadK_base_bounds hx (Ioo_subset_Icc_self hs)
  have he : (i12HSBadKQuadratic x σ : ℂ) =
      (i12HSBadKUnit x : ℂ) + (x : ℂ) ^ 2 * (i12HSBadKUnit σ : ℂ) := by
    unfold i12HSBadKQuadratic i12HSBadKUnit
    push_cast
    ring
  unfold i12HSBadKDifference i12HSBadKWeight i12HSBadKPower
  rw [cpow_add _ _ (ofReal_ne_zero.mpr (hq.trans_le hg).ne'),
    cpow_add _ _ (ofReal_ne_zero.mpr hq.ne'), cpow_one, cpow_one]
  linear_combination ((i12HSBadKQuadratic x σ : ℝ) : ℂ) ^ a * he

theorem i12HSBadKWeight_succ (b : ℂ) {σ : ℝ} (hs : σ ∈ Ioo (0 : ℝ) 1) :
    i12HSBadKWeight (b + 1) σ = i12HSBadKWeight b σ * (i12HSBadKUnit σ : ℂ) := by
  unfold i12HSBadKWeight
  rw [cpow_add _ _ (ofReal_ne_zero.mpr (i12HSBadKUnit_pos hs).ne'), cpow_one]

private theorem i12HSBadK_contiguous_shift_integral {b : ℂ} (hb : -2 < b.re) {a : ℂ}
    (ha : a.re ≤ 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ * i12HSBadKDifference (a + 1) x σ) =
      (i12HSBadKUnit x : ℂ) *
        (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ * i12HSBadKDifference a x σ) +
      (x : ℂ) ^ 2 *
        (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (b + 1) σ * i12HSBadKPower a x σ) := by
  have hb' : -1 < (b + 1).re := by simp; linarith
  have he : EqOn (fun σ => i12HSBadKWeight b σ * i12HSBadKDifference (a + 1) x σ)
      (fun σ => (i12HSBadKUnit x : ℂ) *
        (i12HSBadKWeight b σ * i12HSBadKDifference a x σ) +
        (x : ℂ) ^ 2 * (i12HSBadKWeight (b + 1) σ * i12HSBadKPower a x σ)) (Ioo 0 1) := by
    intro σ hs
    dsimp only
    rw [i12HSBadKD_succ a hx hs, i12HSBadKWeight_succ b hs]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo he, integral_add
    ((integrableOn_i12HSBadKDelta hb ha hx).const_mul _)
    ((integrableOn_i12HSBadKMoment hb' a hx).const_mul _),
    integral_const_mul, integral_const_mul]

private theorem i12HSBadK_contiguous_sq_integral {b : ℂ} (hb : -1 < b.re) (a : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ σ in Ioo (0 : ℝ) 1, ((σ ^ 2 : ℝ) : ℂ) * i12HSBadKWeight b σ * i12HSBadKPower a x σ) =
      (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight b σ * i12HSBadKPower a x σ) -
      (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (b + 1) σ * i12HSBadKPower a x σ) := by
  have hb' : -1 < (b + 1).re := by simp; linarith
  rw [← integral_sub (integrableOn_i12HSBadKMoment hb a hx)
    (integrableOn_i12HSBadKMoment hb' a hx)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro σ hs
  dsimp only
  rw [i12HSBadKWeight_succ b hs, i12HSBadKUnit]
  push_cast
  ring

/-- The upper moment is determined by the central moment and its scale derivative. -/
theorem i12HSBadKMomentHigher_mul {ε : ℂ} (h0 : 0 < ε.re) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - 2 * ε) * (x : ℂ) ^ 2 * i12HSBadKMomentHigher ε x =
      (i12HSBadKUnit x : ℂ) * (x : ℂ) * i12HSBadKMomentSlope ε x -
        2 * ε * (x : ℂ) ^ 2 * i12HSBadKMoment ε x := by
  let b := 2 * ε - 1
  let a := -3 * ε
  have hb : -1 < b.re := by dsimp [b]; simp; linarith
  have hb' : -2 < (b - 1).re := by simp; linarith
  have ha : a.re ≤ 1 := by dsimp [a]; simp; linarith
  have ha' : (a + 1).re ≤ 1 := by dsimp [a]; simp; linarith
  have h := i12HSBadK_contiguous hb ha' hx
  rw [i12HSBadK_contiguous_shift_integral hb' ha hx,
    i12HSBadK_contiguous_shift_integral (show -2 < b.re by linarith) ha hx,
    sub_add_cancel, show a + 1 - 1 = a by ring,
    i12HSBadK_contiguous_sq_integral hb a hx] at h
  change 2 * b * ((i12HSBadKUnit x : ℂ) * i12HSBadKMomentLower ε x +
      (x : ℂ) ^ 2 * i12HSBadKMoment ε x) =
    (2 * b + 1) * ((i12HSBadKUnit x : ℂ) * i12HSBadKMomentDelta ε x +
      (x : ℂ) ^ 2 * i12HSBadKMomentHigher ε x) -
    2 * (a + 1) * ((x ^ 2 : ℝ) : ℂ) *
      (i12HSBadKMoment ε x - i12HSBadKMomentHigher ε x) at h
  have hR := i12HSBadKMomentLower_mul h0 hx
  unfold a b at h
  push_cast at h
  linear_combination (i12HSBadKUnit x : ℂ) * hR - h

end QED.ThreeLoopD

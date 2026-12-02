/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI12RHighSBadKMoments
import QED.DimReg.BetaPrimeNested

/-!
# Set (d), master I₁₂: exact reduction of the scale fibre

Expanding the square of the quadratic base places the subtracted
ratio kernel in the span of the three adjacent moments. The two
contiguous identities then leave just the central moment and its slope.
-/

public section

open Set MeasureTheory Complex

namespace QED.ThreeLoopD

private theorem i12HSBadKSigma_expand (ε : ℂ) {x σ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : σ ∈ Ioo (0 : ℝ) 1) :
    let b := 2 * ε - 1
    let a := -3 * ε
    let q := (i12HSBadKUnit x : ℂ)
    let k := (x : ℂ) ^ 2
    i12HSBadKSigma ε x σ =
      q ^ 2 * (i12HSBadKWeight (b - 1) σ * i12HSBadKDifference a x σ) +
      (2 * q * k) * (i12HSBadKWeight b σ * i12HSBadKDifference a x σ) -
      (a * k * q * i12HSBadKWeight a x) * i12HSBadKWeight b σ +
      k ^ 2 * (i12HSBadKWeight (b + 1) σ * i12HSBadKPower a x σ) -
      k ^ (2 + a) * i12HSBadKWeight (-ε) σ := by
  let b := 2 * ε - 1
  let a := -3 * ε
  let t := i12HSBadKUnit σ
  let q := i12HSBadKUnit x
  let k := x ^ 2
  let g := i12HSBadKQuadratic x σ
  obtain ⟨hq, hg, -⟩ := i12HSBadK_base_bounds hx (Ioo_subset_Icc_self hs)
  have ht := i12HSBadKUnit_pos hs
  have hk := sq_pos_of_pos hx.1
  have hg' := hq.trans_le hg
  have hgE : (g : ℂ) = (q : ℂ) + (k : ℂ) * (t : ℂ) := by
    unfold g q k t i12HSBadKQuadratic i12HSBadKUnit
    push_cast
    ring
  have hτ : 2 * ε - 2 = b - 1 := by unfold b; ring
  have ha : 2 - 3 * ε = a + 2 := by unfold a; ring
  have hA : a + 2 - 1 = a + 1 := by ring
  have hB : b - 1 + (a + 2) = -ε := by unfold a b; ring
  have ht' := ofReal_ne_zero.mpr ht.ne'
  have hgC := ofReal_ne_zero.mpr hg'.ne'
  have hqC := ofReal_ne_zero.mpr hq.ne'
  have e₁ : (t : ℂ) ^ b = (t : ℂ) ^ (b - 1) * (t : ℂ) := by
    simpa only [sub_add_cancel, cpow_one] using cpow_add (b - 1) 1 ht'
  have e₂ : (t : ℂ) ^ (b + 1) = (t : ℂ) ^ (b - 1) * (t : ℂ) ^ 2 := by
    rw [← cpow_two, ← cpow_add _ _ ht']
    congr 1
    ring
  have e₃ : (t : ℂ) ^ (-ε) = (t : ℂ) ^ (b - 1) * (t : ℂ) ^ (a + 2) := by
    rw [← cpow_add _ _ ht', hB]
  unfold i12HSBadKSigma i12HSBadKDifference i12HSBadKWeight i12HSBadKPower
  dsimp only
  simp only [← ofReal_pow x 2]
  change (t : ℂ) ^ (2 * ε - 2) *
    ((g : ℂ) ^ (2 - 3 * ε) - (q : ℂ) ^ (2 - 3 * ε) -
      (2 - 3 * ε) * ((k * t : ℝ) : ℂ) * (q : ℂ) ^ (2 - 3 * ε - 1) -
      ((k * t : ℝ) : ℂ) ^ (2 - 3 * ε)) =
    (q : ℂ) ^ 2 * ((t : ℂ) ^ (b - 1) * ((g : ℂ) ^ a - (q : ℂ) ^ a)) +
    (2 * (q : ℂ) * (k : ℂ)) * ((t : ℂ) ^ b * ((g : ℂ) ^ a - (q : ℂ) ^ a)) -
    (a * (k : ℂ) * (q : ℂ) * (q : ℂ) ^ a) * (t : ℂ) ^ b +
    (k : ℂ) ^ 2 * ((t : ℂ) ^ (b + 1) * (g : ℂ) ^ a) -
    (k : ℂ) ^ (2 + a) * (t : ℂ) ^ (-ε)
  rw [hτ, ha, hA, DimReg.cpow_ofReal_mul hk.le ht.le, ofReal_mul,
    cpow_add _ _ hgC, cpow_add a 2 hqC, cpow_add a 1 hqC, cpow_two, cpow_two, cpow_one,
    e₂, e₁, e₃, add_comm 2 a]
  linear_combination
    ((t : ℂ) ^ (b - 1) * (g : ℂ) ^ a * ((g : ℂ) + (q : ℂ) + (k : ℂ) * (t : ℂ))) * hgE

/-- The scale fibre is a combination of the adjacent quadratic moments. -/
theorem integral_i12HSBadKSigma_eq_adjacent {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let a := -3 * ε
    let q := (i12HSBadKUnit x : ℂ)
    let k := (x : ℂ) ^ 2
    (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKSigma ε x σ) =
      q ^ 2 * i12HSBadKMomentLower ε x + 2 * q * k * i12HSBadKMomentDelta ε x -
      a * k * q * i12HSBadKWeight a x * i12HSBadKBase ε +
      k ^ 2 * i12HSBadKMomentHigher ε x -
      k ^ (2 + a) * (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (-ε) σ) := by
  let b := 2 * ε - 1
  let a := -3 * ε
  let q := (i12HSBadKUnit x : ℂ)
  let k := (x : ℂ) ^ 2
  have hb : -1 < b.re := by unfold b; simp; linarith
  have hb' : -1 < (b + 1).re := by simp; linarith
  have hc : -2 < (b - 1).re := by simp; linarith
  have ha : a.re ≤ 1 := by unfold a; simp; linarith
  let F : ℝ → ℂ := fun σ => q ^ 2 * (i12HSBadKWeight (b - 1) σ * i12HSBadKDifference a x σ)
  let G : ℝ → ℂ := fun σ => (2 * q * k) * (i12HSBadKWeight b σ * i12HSBadKDifference a x σ)
  let H : ℝ → ℂ := fun σ => (a * k * q * i12HSBadKWeight a x) * i12HSBadKWeight b σ
  let J : ℝ → ℂ := fun σ => k ^ 2 * (i12HSBadKWeight (b + 1) σ * i12HSBadKPower a x σ)
  let V : ℝ → ℂ := fun σ => k ^ (2 + a) * i12HSBadKWeight (-ε) σ
  have hF : IntegrableOn F (Ioo 0 1) := (integrableOn_i12HSBadKDelta hc ha hx).const_mul _
  have hG : IntegrableOn G (Ioo 0 1) :=
    (integrableOn_i12HSBadKDelta (show -2 < b.re by linarith) ha hx).const_mul _
  have hH : IntegrableOn H (Ioo 0 1) := (integrableOn_i12HSBadKWeight hb).const_mul _
  have hJ : IntegrableOn J (Ioo 0 1) := (integrableOn_i12HSBadKMoment hb' a hx).const_mul _
  have hV : IntegrableOn V (Ioo 0 1) :=
    (integrableOn_i12HSBadKWeight (b := -ε) (by simp; linarith)).const_mul _
  have he : EqOn (i12HSBadKSigma ε x) (F + G - H + J - V) (Ioo 0 1) :=
    fun σ hs => i12HSBadKSigma_expand ε hx hs
  dsimp only
  rw [setIntegral_congr_fun measurableSet_Ioo he]
  change (∫ σ in Ioo (0 : ℝ) 1, F σ + G σ - H σ + J σ - V σ) = _
  have iFG : IntegrableOn (fun σ => F σ + G σ) (Ioo 0 1) := hF.add hG
  have iFGH : IntegrableOn (fun σ => F σ + G σ - H σ) (Ioo 0 1) := iFG.sub hH
  have iAll : IntegrableOn (fun σ => F σ + G σ - H σ + J σ) (Ioo 0 1) := iFGH.add hJ
  rw [integral_sub iAll hV, integral_add iFGH hJ, integral_sub iFG hH, integral_add hF hG]
  unfold F G H J V
  simp only [integral_const_mul]
  rfl

/-- The integral of the quadratic density uses the central moment and its slope only. -/
theorem integral_i12HSBadKSigma_eq_central {ε : ℂ} (h0 : 0 < ε.re) (h1 : ε.re < 1 / 2)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let a := -3 * ε
    let q := (i12HSBadKUnit x : ℂ)
    let k := (x : ℂ) ^ 2
    let D := i12HSBadKMoment ε x - i12HSBadKWeight a x * i12HSBadKBase ε
    (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKSigma ε x σ) =
      q ^ 2 * (((2 * (2 * ε - 1) + 1) * D + (x : ℂ) * i12HSBadKMomentSlope ε x) /
        (2 * (2 * ε - 1))) + 2 * q * k * D -
      a * k * q * i12HSBadKWeight a x * i12HSBadKBase ε +
      k * ((q * (x : ℂ) * i12HSBadKMomentSlope ε x - 2 * ε * k * i12HSBadKMoment ε x) /
        (1 - 2 * ε)) - k ^ (2 + a) * (∫ σ in Ioo (0 : ℝ) 1, i12HSBadKWeight (-ε) σ) := by
  have ha : 2 * ε - 1 ≠ 0 := by
    intro h
    have H := congrArg Complex.re h
    simp at H
    linarith
  have hb : 1 - 2 * ε ≠ 0 := by
    intro h
    have H := congrArg Complex.re h
    simp at H
    linarith
  have hL := i12HSBadKMomentLower_mul h0 hx
  have hH := i12HSBadKMomentHigher_mul h0 hx
  have hl : i12HSBadKMomentLower ε x =
      ((2 * (2 * ε - 1) + 1) * i12HSBadKMomentDelta ε x +
        (x : ℂ) * i12HSBadKMomentSlope ε x) / (2 * (2 * ε - 1)) := by
    apply (eq_div_iff (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) ha)).2
    linear_combination hL
  have hh : (x : ℂ) ^ 2 * i12HSBadKMomentHigher ε x =
      ((i12HSBadKUnit x : ℂ) * (x : ℂ) * i12HSBadKMomentSlope ε x -
        2 * ε * (x : ℂ) ^ 2 * i12HSBadKMoment ε x) / (1 - 2 * ε) := by
    apply (eq_div_iff hb).2
    linear_combination hH
  rw [integral_i12HSBadKSigma_eq_adjacent h0 h1 hx]
  dsimp only
  rw [hl, i12HSBadKMomentDelta_eq h0 hx]
  rw [show ((x : ℂ) ^ 2) ^ 2 * i12HSBadKMomentHigher ε x =
    (x : ℂ) ^ 2 * ((x : ℂ) ^ 2 * i12HSBadKMomentHigher ε x) by ring, hh]

end QED.ThreeLoopD

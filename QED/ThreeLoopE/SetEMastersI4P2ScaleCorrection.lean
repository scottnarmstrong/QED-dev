/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RadialIntegrable
import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic
import QED.Polylog.Deriv

/-!
# Set (e), master I₄: differentiation of the quadratic scale correction

The dilogarithm in the photon moment depends on the scale through
`r=s(K/p)X/Y`. The logarithm of its complement is a sum of three affine
logarithms. Differentiating the correction removes the dilogarithm and is
the step needed to integrate its double pole by parts.
-/

@[expose] public section

open MeasureTheory Set Real QED.Polylog

namespace QED.ThreeLoopE

/-- The photon ratio with the scale factors written in affine form. -/
noncomputable def i4P2ScaleRatio (z p s : ℝ) : ℝ :=
  let H := z * (1 - z) / p
  s * H * (1 - p * s) / (1 - (1 - H) * s)

/-- The shifted log offset in the quadratic photon moment. -/
noncomputable def i4P2ScaleB (z p s : ℝ) : ℝ :=
  let H := z * (1 - z) / p
  2 * log s + 2 * log H + log (1 - p * s) + 4

/-- The log complement of the photon ratio as affine logarithms. -/
noncomputable def i4P2ScaleL (z p s : ℝ) : ℝ :=
  let d := 1 - z * (1 - z) / p
  log (1 - z * s) + log (1 - (1 - z) * s) - log (1 - d * s)

/-- The quadratic photon correction before multiplying by ((1-r)/r). -/
noncomputable def i4P2ScaleCorrection (z p s : ℝ) : ℝ :=
  let lo := max 0 (1 - (1 - z) / p)
  let hi := min 1 (z / p)
  let w := hi - lo
  let j := i4P2SectionLog lo hi
  let B := i4P2ScaleB z p s
  let L := i4P2ScaleL z p s
  (w * B - j) * L - 2 * w * L ^ 2 - w * Li₂ (i4P2ScaleRatio z p s)

/-- The derivative of the quadratic correction in the electron scale. -/
noncomputable def i4P2ScaleCorrectionDeriv (z p s : ℝ) : ℝ :=
  let lo := max 0 (1 - (1 - z) / p)
  let hi := min 1 (z / p)
  let w := hi - lo
  let j := i4P2SectionLog lo hi
  let B := i4P2ScaleB z p s
  let L := i4P2ScaleL z p s
  let d := 1 - z * (1 - z) / p
  let X := 1 - p * s
  let Y := 1 - d * s
  w * L * (3 / s - 2 * p / X + d / Y) +
    (w * B - j - 4 * w * L) * (-z / (1 - z * s) - (1 - z) / (1 - (1 - z) * s) + d / Y)

theorem i4P2_scale_ratio_mem {z p s : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hs : s ∈ Ioo 0 1) : i4P2ScaleRatio z p s ∈ Ioo 0 1 := by
  obtain ⟨_, _, _, hr, _, _, _⟩ := i4_radial_domain hz hs hp
  convert hr using 2
  unfold i4P2ScaleRatio
  ring

theorem i4P2_scale_log_complement {z p s : ℝ} (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1)
    (hs : s ∈ Ioo 0 1) :
    log (1 - i4P2ScaleRatio z p s) = i4P2ScaleL z p s := by
  let d := 1 - z * (1 - z) / p
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hY := i4_scale_affine_pos hd (Ioo_subset_Icc_self hs)
  have hZ1 := i4_scale_affine_pos hz.2 (Ioo_subset_Icc_self hs)
  have hZ2 := i4_scale_affine_pos (sub_lt_self (1 : ℝ) hz.1) (Ioo_subset_Icc_self hs)
  have e : 1 - i4P2ScaleRatio z p s = (1 - z * s) * (1 - (1 - z) * s) / (1 - d * s) := by
    unfold i4P2ScaleRatio
    dsimp only
    rw [sub_div' hY.ne']
    congr 1
    unfold d
    field_simp [hp.1.ne']
    ring
  rw [e, log_div (mul_pos hZ1 hZ2).ne' hY.ne', log_mul hZ1.ne' hZ2.ne']
  rfl

private theorem i4P2_scale_ratio_deriv_aux {H s X Y p d : ℝ} (hs : s ≠ 0)
    (hX : X ≠ 0) (hY : Y ≠ 0) :
    ((H * X + s * H * (-p)) * Y - s * H * X * (-d)) / Y ^ 2 =
      (s * H * X / Y) * (1 / s - p / X + d / Y) := by
  field_simp
  ring

private theorem i4_hasDerivAt_scale_ratio {z p s : ℝ}
    (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    let d := 1 - z * (1 - z) / p
    HasDerivAt (i4P2ScaleRatio z p)
      (i4P2ScaleRatio z p s * (1 / s - p / (1 - p * s) + d / (1 - d * s))) s := by
  dsimp only
  let H := z * (1 - z) / p
  let d := 1 - H
  have hH : 0 < H := div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1
  have hX := i4_scale_affine_pos hp.2 (Ioo_subset_Icc_self hs)
  have hY := i4_scale_affine_pos (sub_lt_self 1 hH) (Ioo_subset_Icc_self hs)
  have hX' : HasDerivAt (fun s => 1 - p * s) (-p) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul p).const_sub 1
  have hY' : HasDerivAt (fun s => 1 - d * s) (-d) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul d).const_sub 1
  have hn := ((hasDerivAt_id' s).mul_const H).mul hX'
  have h := (hn.div hY' hY.ne').congr_deriv
    (by simpa only [Pi.mul_apply, one_mul] using
      i4P2_scale_ratio_deriv_aux (H := H) hs.1.ne' hX.ne' hY.ne' (p := p) (d := d))
  exact h

theorem i4_hasDerivAt_quadratic_scale_correction {z p s : ℝ}
    (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    HasDerivAt (i4P2ScaleCorrection z p) (i4P2ScaleCorrectionDeriv z p s) s := by
  let H := z * (1 - z) / p
  let d := 1 - H
  let X := 1 - p * s
  let Y := 1 - d * s
  let w := min 1 (z / p) - max 0 (1 - (1 - z) / p)
  let j := i4P2SectionLog (max 0 (1 - (1 - z) / p)) (min 1 (z / p))
  let r := i4P2ScaleRatio z p s
  let B := i4P2ScaleB z p s
  let L := i4P2ScaleL z p s
  have hH : 0 < H := div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1
  have hX := i4_scale_affine_pos hp.2 (Ioo_subset_Icc_self hs)
  have hY := i4_scale_affine_pos (sub_lt_self 1 hH) (Ioo_subset_Icc_self hs)
  have hZ1 := i4_scale_affine_pos hz.2 (Ioo_subset_Icc_self hs)
  have hZ2 := i4_scale_affine_pos (sub_lt_self (1 : ℝ) hz.1) (Ioo_subset_Icc_self hs)
  have hB : HasDerivAt (i4P2ScaleB z p) (2 / s - p / X) s := by
    have h := (((hasDerivAt_log hs.1.ne').const_mul 2).add_const (2 * log H)).add
      (i4_hasDerivAt_scale_log hX) |>.add_const 4
    exact h.congr_deriv (by unfold X; simp only [div_eq_mul_inv, sub_eq_add_neg]; ring)
  let D := -z / (1 - z * s) - (1 - z) / (1 - (1 - z) * s) + d / Y
  have hL : HasDerivAt (i4P2ScaleL z p) D s := by
    have h := ((i4_hasDerivAt_scale_log hZ1).add (i4_hasDerivAt_scale_log hZ2)).sub
      (i4_hasDerivAt_scale_log hY)
    exact h.congr_deriv (by unfold D Y; simp only [neg_div]; ring)
  have hr : r ∈ Ioo 0 1 := i4P2_scale_ratio_mem hz hp hs
  have hQ : HasDerivAt (fun u => Li₂ (i4P2ScaleRatio z p u))
      (-L * (1 / s - p / X + d / Y)) s := by
    have h := (hasDerivAt_Li₂ (by rw [abs_of_pos hr.1]; exact hr.2) hr.1.ne').comp s
      (i4_hasDerivAt_scale_ratio hz hp hs)
    refine h.congr_deriv ?_
    change -log (1 - r) / r * (r * (1 / s - p / X + d / Y)) = _
    rw [i4P2_scale_log_complement hz hp hs, ← mul_assoc, div_mul_cancel₀ _ hr.1.ne']
  have h := ((((hB.const_mul w).sub_const j).mul hL).sub ((hL.pow 2).const_mul (2 * w))).sub
    (hQ.const_mul w)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change ((w * (2 / s - p / X)) * L + (w * B - j) * D) -
    (2 * w) * (2 * L * D) - w * (-L * (1 / s - p / X + d / Y)) = _
  change _ = w * L * (3 / s - 2 * p / X + d / Y) + (w * B - j - 4 * w * L) * D
  ring

end QED.ThreeLoopE

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2ScaleCorrection
public import QED.ThreeLoopE.SetEMastersI4P2ScaleRatioSq
import QED.ThreeLoopE.SetEMastersI4P1ScaleBasic
import QED.Polylog.Deriv

/-!
# Set (e), master I₄: the dilogarithmic scale primitive

Integration by parts differentiates the dilogarithm of the photon ratio.
Its derivative consists of three simple poles times the logarithm of the
complement. The logarithm of the complement splits into affine logarithms,
so the remaining primitives are products of two affine logarithms.
-/

@[expose] public section

open Real QED.Polylog Set Filter

namespace QED.ThreeLoopE

/-- Products with the three affine factors in the photon log complement. -/
noncomputable def i4ScaleLogComplementPole (z p u v q s : ℝ) : ℝ :=
  let d := 1 - z * (1 - z) / p
  i4LogProductPolePrim u v 1 (-z) q s +
    i4LogProductPolePrim u v 1 (-(1 - z)) q s -
    i4LogProductPolePrim u v 1 (-d) q s

private theorem i4_deriv_scale_log_complement_pole {z p u v q s : ℝ}
    (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (huv : 0 < u + v * s) (hq : s ≠ q) :
    HasDerivAt (i4ScaleLogComplementPole z p u v q)
      (log (u + v * s) * i4P2ScaleL z p s / (s - q)) s := by
  let d := 1 - z * (1 - z) / p
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hc := Ioo_subset_Icc_self hs
  have hpos {a : ℝ} (ha : a < 1) : 0 < 1 + (-a) * s := by
    simpa only [neg_mul, ← sub_eq_add_neg] using i4_scale_affine_pos ha hc
  have h₁ := i4_hasDerivAt_log_product_pole huv (hpos hz.2) hq
  have h₂ := i4_hasDerivAt_log_product_pole huv (hpos (sub_lt_self 1 hz.1)) hq
  have h₃ := i4_hasDerivAt_log_product_pole huv (hpos hd) hq
  refine ((h₁.add h₂).sub h₃).congr_deriv ?_
  simp only [neg_mul, ← sub_eq_add_neg, i4P2ScaleL, d]
  ring

/-- The primitive with a signed, positive argument in the pole logarithm. -/
noncomputable def i4ScaleDilogPoleSigned (z p e k s : ℝ) : ℝ :=
  let d := 1 - z * (1 - z) / p
  let J := i4ScaleLogComplementPole z p (-k * e) k
  log (-k * e + k * s) * Li₂ (i4P2ScaleRatio z p s) +
    J 0 s + J (1 / p) s - (if d = 0 then 0 else J (1 / d) s)

private theorem i4_pole_affine {a s : ℝ} (ha : a ≠ 0) :
    -a / (1 - a * s) = 1 / (s - 1 / a) := by
  have hv : 1 - a * s = -a * (s - 1 / a) := by
    field_simp [ha]
    ring
  rw [hv]
  simpa only [mul_one] using mul_div_mul_left 1 (s - 1 / a) (neg_ne_zero.mpr ha)

private theorem i4_hasDerivAt_scale_dilog {z p s : ℝ}
    (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    let d := 1 - z * (1 - z) / p
    HasDerivAt (fun t => Li₂ (i4P2ScaleRatio z p t))
      (-i4P2ScaleL z p s * (1 / s - p / (1 - p * s) + d / (1 - d * s))) s := by
  dsimp only
  let H := z * (1 - z) / p
  let d := 1 - H
  let X (t : ℝ) := 1 - p * t
  let Y (t : ℝ) := 1 - d * t
  have hH : 0 < H := div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1
  have hX : 0 < X s := i4_scale_affine_pos hp.2 (Ioo_subset_Icc_self hs)
  have hY : 0 < Y s := i4_scale_affine_pos (sub_lt_self 1 hH) (Ioo_subset_Icc_self hs)
  have hX' : HasDerivAt X (-p) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul p).const_sub 1
  have hY' : HasDerivAt Y (-d) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul d).const_sub 1
  have hn := ((hasDerivAt_id' s).mul_const H).mul hX'
  have h := hn.div hY' hY.ne'
  have hr : i4P2ScaleRatio z p s ∈ Ioo 0 1 := i4P2_scale_ratio_mem hz hp hs
  have hq := (hasDerivAt_Li₂ (by rw [abs_of_pos hr.1]; exact hr.2) hr.1.ne').comp s h
  refine hq.congr_deriv ?_
  let L := i4P2ScaleL z p s
  change (-log (1 - i4P2ScaleRatio z p s) / i4P2ScaleRatio z p s) *
    (((1 * H * X s + s * H * -p) * Y s - s * H * X s * -d) / Y s ^ 2) =
      -L * (1 / s - p / X s + d / Y s)
  rw [i4P2_scale_log_complement hz hp hs]
  change (-L / (s * H * X s / Y s)) *
    (((1 * H * X s + s * H * -p) * Y s - s * H * X s * -d) / Y s ^ 2) = _
  field_simp [hH.ne', hs.1.ne', hX.ne', hY.ne']
  ring

private theorem i4_hasDerivAt_scale_dilog_pole_signed {z p e k s : ℝ}
    (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (hk : k ≠ 0) (hkpos : 0 < -k * e + k * s) :
    HasDerivAt (i4ScaleDilogPoleSigned z p e k)
      (Li₂ (i4P2ScaleRatio z p s) / (s - e)) s := by
  let d := 1 - z * (1 - z) / p
  let J := i4ScaleLogComplementPole z p (-k * e) k
  let A := log (-k * e + k * s)
  let L := i4P2ScaleL z p s
  have hd : d < 1 := sub_lt_self 1 (div_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) hp.1)
  have hc := Ioo_subset_Icc_self hs
  have hX := i4_scale_affine_pos hp.2 hc
  have hY := i4_scale_affine_pos hd hc
  have hsep {a : ℝ} (ha : a ≠ 0) (h : 0 < 1 - a * s) : s ≠ 1 / a := by
    intro e
    have h' := (eq_div_iff ha).1 e
    linarith only [h, mul_comm a s, h']
  have h₁ := i4_deriv_scale_log_complement_pole hz hp hs hkpos hs.1.ne'
  have h₂ := i4_deriv_scale_log_complement_pole hz hp hs hkpos (hsep hp.1.ne' hX)
  have h₃ : HasDerivAt (fun t => if d = 0 then 0 else J (1 / d) t)
      (-(A * L) * (d / (1 - d * s))) s := by
    by_cases h : d = 0
    · simpa only [h, ite_true, zero_div, mul_zero] using hasDerivAt_const s (0 : ℝ)
    · simp only [ite_eq_right h]
      refine (i4_deriv_scale_log_complement_pole hz hp hs hkpos (hsep h hY)).congr_deriv ?_
      change A * L / (s - 1 / d) = _
      rw [div_eq_mul_inv, ← one_div (s - 1 / d), ← i4_pole_affine h]
      ring
  have hlog : HasDerivAt (fun t => log (-k * e + k * t)) (1 / (s - e)) s := by
    have h := (((hasDerivAt_id' s).const_mul k).const_add (-k * e)).log hkpos.ne'
    refine h.congr_deriv ?_
    have hfac : -k * e + k * s = k * (s - e) := by ring
    rw [mul_one, hfac]
    simpa only [mul_one] using mul_div_mul_left 1 (s - e) hk
  have hq := i4_hasDerivAt_scale_dilog hz hp hs
  have h := (((hlog.mul hq).add h₁).add h₂).sub h₃
  refine h.congr_deriv ?_
  change (1 / (s - e) * Li₂ (i4P2ScaleRatio z p s) +
    A * (-L * (1 / s - p / (1 - p * s) + d / (1 - d * s)))) +
    A * L / (s - 0) + A * L / (s - 1 / p) - -(A * L) * (d / (1 - d * s)) = _
  rw [sub_zero, div_eq_mul_inv (A * L) (s - 1 / p), ← one_div (s - 1 / p),
    ← i4_pole_affine hp.1.ne']
  ring

/-- A primitive of the quadratic photon dilogarithm over a simple scale pole. -/
noncomputable def i4ScaleDilogPolePrim (z p e s : ℝ) : ℝ :=
  if e < s then i4ScaleDilogPoleSigned z p e 1 s else i4ScaleDilogPoleSigned z p e (-1) s

theorem i4_hasDerivAt_scale_dilog_pole {z p e s : ℝ}
    (hz : z ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) (he : s ≠ e) :
    HasDerivAt (i4ScaleDilogPolePrim z p e) (Li₂ (i4P2ScaleRatio z p s) / (s - e)) s := by
  rcases lt_or_gt_of_ne he with h | h
  · have hd := i4_hasDerivAt_scale_dilog_pole_signed hz hp hs
      (show (-1 : ℝ) ≠ 0 by norm_num) (by linarith : 0 < -(-1 : ℝ) * e + (-1) * s)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [i4ScaleDilogPolePrim, ite_eq_right (not_lt.mpr ht.le)]
  · have hd := i4_hasDerivAt_scale_dilog_pole_signed hz hp hs
      (show (1 : ℝ) ≠ 0 by norm_num) (by linarith : 0 < -(1 : ℝ) * e + 1 * s)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [i4ScaleDilogPolePrim, ite_eq_left (mem_Ioi.mp ht)]

end QED.ThreeLoopE

end

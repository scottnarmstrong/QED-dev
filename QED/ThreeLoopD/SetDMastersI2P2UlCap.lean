/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlTheta
public import QED.Polylog.Basic
import QED.Polylog.Deriv

/-!
# Capped angular integrals below the simplex threshold

For fixed `u` and `q < u (1-u)`, the clipped angular endpoint stays below
one throughout the simplex slice. The substitution `s = q-u v` makes its
complement `D/(s+D)`, with constant `D = u(1-u)-q`. This yields a
dilogarithmic primitive of the angular logarithm and an elementary one
for the angular length.
-/

public section

open Set Real MeasureTheory QED.Polylog
open scoped Interval

namespace QED.ThreeLoopD

private theorem i2P2Ul_cap_algebra {s D : ℝ} (hs : 0 < s) (hD : 0 < D) :
    i2P2UlThetaPrim s (s / (s + D)) / s =
      (log (s + D) + 2) / (s + D) + (D / (s * (s + D))) * log (D / (s + D)) := by
  have hsum : 0 < s + D := add_pos hs hD
  have hcmp : 1 - s / (s + D) = D / (s + D) := by
    field_simp
    ring
  unfold i2P2UlThetaPrim
  rw [hcmp, log_div hs.ne' hsum.ne']
  field_simp [hs.ne', hsum.ne']
  ring

private noncomputable def i2P2Ul_capPrim (D s : ℝ) : ℝ :=
  log (s + D)^2 / 2 + 2 * log (s + D) - Li₂ (s / (s + D))

private theorem i2P2Ul_capPrim_deriv {s D : ℝ} (hs : 0 < s) (hD : 0 < D) :
    HasDerivAt (i2P2Ul_capPrim D)
      (i2P2UlThetaPrim s (s / (s + D)) / s) s := by
  have hsum : 0 < s + D := add_pos hs hD
  have hp0 : 0 < s / (s + D) := div_pos hs hsum
  have hp1 : s / (s + D) < 1 := (div_lt_one hsum).2 (by linarith)
  have hc : 1 - s / (s + D) = D / (s + D) := by
    field_simp
    ring
  have hL := ((hasDerivAt_id' s).add_const D).log hsum.ne'
  have har := (hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const D) hsum.ne'
  have hDilog := (hasDerivAt_Li₂ (by simpa only [abs_of_pos hp0] using hp1) hp0.ne').comp s har
  have hf := (((hL.pow 2).div_const 2).add (hL.const_mul 2)).sub hDilog
  convert hf using 1
  · rfl
  · rw [i2P2Ul_cap_algebra hs hD, hc]
    simp only [one_mul, mul_one, Nat.cast_ofNat]
    field_simp [hs.ne', hsum.ne']
    ring

private theorem i2P2Ul_cap_limits {u q : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hq : 0 < q)
    (hK : q < u * (1 - u)) :
    let K := u * (1 - u)
    let V := q * u / (u - q)
    let T := (K - q) / (1 - q / u)
    0 < V ∧ 0 < q - u * V ∧
      q - u * V + (K - q) = T ∧ (q - u * V) / T = q / u := by
  dsimp only
  have hu0 := hu.1
  have huq : q < u := hK.trans (by nlinarith [sq_pos_of_pos hu0])
  have hd := sub_pos.mpr huq
  have hT : 0 < 1 - q / u := sub_pos.mpr ((div_lt_one hu0).2 huq)
  have he : q - u * (q * u / (u - q)) = q * (u * (1 - u) - q) / (u - q) := by
    field_simp
    ring
  have he' : (u * (1 - u) - q) / (1 - q / u) =
      u * (u * (1 - u) - q) / (u - q) := by
    rw [show 1 - q / u = (u - q) / u by field_simp]
    rw [div_div_eq_mul_div, mul_comm]
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [he]
    exact div_pos (mul_pos hq (sub_pos.mpr hK)) hd
  · rw [he, he']
    field_simp [hd.ne']
    ring
  · rw [he, he']
    have hD := sub_pos.mpr hK
    field_simp [hd.ne', hu0.ne', hD.ne']

/-- The nonempty simplex slice below `q = u(1-u)`. -/
theorem i2P2Ul_low_slice {u v q : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo 0 (1 - u)) (hK : q < u * (1 - u)) :
    u * v / (u + v) < q ↔ v < q * u / (u - q) := by
  have hu0 := hu.1
  have hv0 := hv.1
  have huq : 0 < u - q := by nlinarith [sq_pos_of_pos hu0]
  rw [div_lt_iff₀ (add_pos hu0 hv0), lt_div_iff₀ huq]
  constructor <;> intro h <;> linarith

/-- The capped logarithmic angular contribution integrated in the simplex coordinate. -/
theorem integral_i2P2Ul_low_cap {u q : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hq : 0 < q)
    (hK : q < u * (1 - u)) :
    let K := u * (1 - u)
    let V := q * u / (u - q)
    let T := (K - q) / (1 - q / u)
    (∫ v in Ioo 0 V,
      i2P2UlThetaPrim (q - u * v) ((q - u * v) / (K - u * v)) / (q - u * v)) =
      ((log K ^ 2 - log T ^ 2) / 2 + 2 * (log K - log T) +
        Li₂ (q / u) - Li₂ (q / K)) / u := by
  let K := u * (1 - u)
  let V := q * u / (u - q)
  let T := (K - q) / (1 - q / u)
  let D := K - q
  have hD : 0 < D := sub_pos.mpr hK
  obtain ⟨hV, hS, hE, hR⟩ := i2P2Ul_cap_limits hu hq hK
  change 0 < V at hV
  change 0 < q - u * V at hS
  change q - u * V + D = T at hE
  change (q - u * V) / T = q / u at hR
  change (∫ v in Ioo 0 V,
      i2P2UlThetaPrim (q - u * v) ((q - u * v) / (K - u * v)) / (q - u * v)) =
    ((log K ^ 2 - log T ^ 2) / 2 + 2 * (log K - log T) +
      Li₂ (q / u) - Li₂ (q / K)) / u
  let P (v : ℝ) := -i2P2Ul_capPrim D (q - u * v) / u
  have hs v (hv : v ∈ Icc 0 V) : 0 < q - u * v :=
    hS.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hv.2 hu.1.le) q)
  have hd v (hv : v ∈ Icc 0 V) :
      HasDerivAt P
        (i2P2UlThetaPrim (q - u * v) ((q - u * v) / (K - u * v)) / (q - u * v)) v := by
    have he : q - u * v + D = K - u * v := by unfold D; ring
    have hv' := ((hasDerivAt_id' v).const_mul u).const_sub q
    have hv'' : HasDerivAt (fun v => q - u * v) (-u) v := by
      simpa only [mul_one] using hv'
    have h := (((i2P2Ul_capPrim_deriv (hs v hv) hD).comp v hv'').neg).div_const u
    refine h.congr_deriv ?_
    rw [he]
    calc
      _ = (i2P2UlThetaPrim (q - u * v) ((q - u * v) / (K - u * v)) / (q - u * v)) *
          u / u := by ring
      _ = _ := mul_div_cancel_right₀ _ hu.1.ne'
  have hc : ContinuousOn (fun v : ℝ =>
      i2P2UlThetaPrim (q - u * v) ((q - u * v) / (K - u * v)) / (q - u * v)) (Icc 0 V) := by
    have hsd v (hv : v ∈ Icc 0 V) : 0 < K - u * v := by linarith [hs v hv, hD]
    have hb v (hv : v ∈ Icc 0 V) : 0 < 1 - (q - u * v) / (K - u * v) := by
      apply sub_pos.mpr
      exact (div_lt_one (hsd v hv)).2 (by linarith)
    have hcs : ContinuousOn (fun v : ℝ => q - u * v) (Icc 0 V) := by fun_prop
    have hcA : ContinuousOn (fun v : ℝ => K - u * v) (Icc 0 V) := by fun_prop
    have hm := hcs.div hcA (fun v hv => (hsd v hv).ne')
    have hcm := (continuousOn_const (c := (1 : ℝ))).sub hm
    have hLs := hcs.log (fun v hv => (hs v hv).ne')
    have hLm := hm.log (fun v hv => (div_pos (hs v hv) (hsd v hv)).ne')
    have hLc := hcm.log (fun v hv => (hb v hv).ne')
    unfold i2P2UlThetaPrim
    exact ((((hm.mul hLs).sub (hm.mul hLm)).add (hcm.mul hLc)).add
      (continuousOn_const.mul hm)).div hcs (fun v hv => (hs v hv).ne')
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hV.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hV.le] using hd) (hc.intervalIntegrable_of_Icc hV.le)]
  simp only [P, i2P2Ul_capPrim, mul_zero, sub_zero, hE, hR]
  rw [show q + D = K by unfold D; ring]
  ring

/-- The capped angular length integrated in the simplex coordinate. -/
theorem integral_i2P2Ul_low_length {u q : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hq : 0 < q)
    (hK : q < u * (1 - u)) :
    let K := u * (1 - u)
    let V := q * u / (u - q)
    let T := (K - q) / (1 - q / u)
    (∫ v in Ioo 0 V, ((q - u * v) / (K - u * v)) / (q - u * v)) =
      (log K - log T) / u := by
  let K := u * (1 - u)
  let V := q * u / (u - q)
  let T := (K - q) / (1 - q / u)
  obtain ⟨hV, hS, hE, -⟩ := i2P2Ul_cap_limits hu hq hK
  change 0 < V at hV
  change 0 < q - u * V at hS
  change q - u * V + (K - q) = T at hE
  change (∫ v in Ioo 0 V, ((q - u * v) / (K - u * v)) / (q - u * v)) = _
  have hs v (hv : v ∈ Icc 0 V) : 0 < q - u * v :=
    hS.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hv.2 hu.1.le) q)
  have hk v (hv : v ∈ Icc 0 V) : 0 < K - u * v := by linarith [hs v hv]
  have hc : ContinuousOn (fun v : ℝ => (K - u * v)⁻¹) (Icc 0 V) :=
    (by fun_prop : ContinuousOn (fun v : ℝ => K - u * v) (Icc 0 V)).inv₀
      (fun v hv => (hk v hv).ne')
  let P (v : ℝ) := -log (K - u * v) / u
  have hd v (hv : v ∈ Icc 0 V) : HasDerivAt P (K - u * v)⁻¹ v := by
    have hv' : HasDerivAt (fun v : ℝ => K - u * v) (-u) v := by
      simpa only [mul_one] using ((hasDerivAt_id' v).const_mul u).const_sub K
    have h := ((hv'.log (hk v hv).ne').neg).div_const u
    refine h.congr_deriv ?_
    field_simp [hu.1.ne', (hk v hv).ne']
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hV.le,
    intervalIntegral.integral_congr_Ioo_of_le hV.le
      (g := fun v => (K - u * v)⁻¹) (fun v hv => by
        rw [div_right_comm, div_self (hs v (Ioo_subset_Icc_self hv)).ne', one_div]),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hV.le] using hd) (hc.intervalIntegrable_of_Icc hV.le)]
  have he' : K - u * V = T := by linarith
  simp only [P, mul_zero, sub_zero, he']
  ring

end QED.ThreeLoopD

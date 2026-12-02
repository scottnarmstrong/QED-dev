/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3Deriv
public import QED.ThreeLoopD.SetDMastersI3FValCoV

/-!
# Photon parameters for the logarithmic I₃ density

The change of variables used at order zero also transports both parts of the
signed density. The logarithm in the new variables is 4 log U - 3 log F.
-/

public section

open Real Set MeasureTheory QED.ThreeLoopD
open scoped ENNReal

namespace QED.ThreeLoopE

/-- The signed density in photon and electron parameters. -/
@[expose] noncomputable def i3ePhotonWeight (c d1 e1 d3 e3 : ℝ) : ℝ :=
  i3VDens c d1 e1 d3 e3 * (4 * log (i3VU c d1 e1 d3 e3) - 3 * log (i3VF c d1 e1 d3 e3))

private theorem i3e_log_cov {x s u v t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : 0 < t) :
    let c := x * (1 - x)
    let σ := s * (1 - s)
    let l := c / σ / t
    4 * log (i3VU c (l * s * (1 - u)) (l * s * u) (l * (1 - s) * (1 - v)) (l * (1 - s) * v)) -
      3 * log (i3VF c (l * s * (1 - u)) (l * s * u) (l * (1 - s) * (1 - v)) (l * (1 - s) * v)) =
    2 * log (c * σ) + log t + 4 * log (1 + t) - 3 * log (i3FPoly x s u v t) := by
  intro c σ l
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hσ : 0 < σ := mul_pos hs.1 (sub_pos.mpr hs.2)
  have hl : 0 < l := div_pos (div_pos hc hσ) ht
  have hT : 0 < 1 + t := by positivity
  have hN := i3FPoly_pos (u := u) (v := v) hx hs ht
  have hU :
      i3VU c (l * s * (1 - u)) (l * s * u) (l * (1 - s) * (1 - v)) (l * (1 - s) * v) =
        l * c * (1 + t) / t := by
    simp only [i3VU, l, σ]
    field_simp [hs.1.ne', (sub_pos.mpr hs.2).ne', ht.ne']
    ring
  have hF :
      i3VF c (l * s * (1 - u)) (l * s * u) (l * (1 - s) * (1 - v)) (l * (1 - s) * v) =
        l * c * i3FPoly x s u v t / (σ * t ^ 2) := by
    rw [i3VF, hU]
    simp only [i3FPoly, l, σ, c]
    field_simp [hs.1.ne', (sub_pos.mpr hs.2).ne', ht.ne']
    ring
  rw [hU, hF]
  simp only [log_div (by positivity : l * c * (1 + t) ≠ 0) ht.ne',
    log_div (by positivity : l * c * i3FPoly x s u v t ≠ 0)
      (by positivity : σ * t ^ 2 ≠ 0),
    log_mul (mul_pos hl hc).ne' hT.ne', log_mul (mul_pos hl hc).ne' hN.ne',
    log_mul hl.ne' hc.ne', log_mul hσ.ne' (pow_ne_zero _ ht.ne'), log_mul hc.ne' hσ.ne',
    log_pow]
  have hlog : log l = log c - log σ - log t := by
    rw [show l = c / σ / t from rfl, log_div (div_pos hc hσ).ne' ht.ne', log_div hc.ne' hσ.ne']
  rw [hlog]
  ring

/-- The change of variables transports either signed part, selected by the multiplier k. -/
theorem i3e_photon_signed_part {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (k : ℝ) :
    ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (k * i3eLogWeight (x, s, u, v, t)) =
    ∫⁻ e1 in Ioi (0 : ℝ), ∫⁻ e3 in Ioi (0 : ℝ), ∫⁻ d3 in Ioi (0 : ℝ),
      ∫⁻ d1 in Ioi (0 : ℝ), ENNReal.ofReal (k * i3ePhotonWeight (x * (1 - x)) d1 e1 d3 e3) := by
  have hm : Measurable fun p : ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (k * i3ePhotonWeight (x * (1 - x)) p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold i3ePhotonWeight i3VDens i3VF i3VU
    fun_prop
  rw [i3V_lintegral_cov4 hm]
  have hc : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
  have hs1 := sub_pos.mpr hs.2
  have hk := div_pos hc (mul_pos hs.1 hs1)
  conv_rhs => rw [i3V_lintegral_inv hk]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hl := div_pos hk ht0
  dsimp only
  rw [← ENNReal.ofReal_mul (mul_pos hl hs1).le, ← ENNReal.ofReal_mul (mul_pos hl hs.1).le,
    ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold i3ePhotonWeight
  rw [i3e_log_cov hx hs ht0]
  have h := i3V_dens_cov (u := u) (v := v) hx hs ht0
  unfold i3eLogWeight
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination -k * (2 * log (x * (1 - x) * (s * (1 - s))) + log t +
    4 * log (1 + t) - 3 * log (i3FPoly x s u v t)) * h

/-- The nonnegative part selected by k, integrated also in the bubble parameter x. -/
theorem i3e_photon_signed_part_all (k : ℝ) :
    ∫⁻ z in i3FDom, ENNReal.ofReal (k * i3eLogWeight z) =
    ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ e1 in Ioi (0 : ℝ), ∫⁻ e3 in Ioi (0 : ℝ),
      ∫⁻ d3 in Ioi (0 : ℝ), ∫⁻ d1 in Ioi (0 : ℝ),
        ENNReal.ofReal (k * i3ePhotonWeight (x * (1 - x)) d1 e1 d3 e3) := by
  let g := fun z => ENNReal.ofReal (k * i3eLogWeight z)
  have hg : Measurable g := by
    unfold g i3eLogWeight i3FPoly
    fun_prop
  change ∫⁻ z in i3FDom, g z = _
  unfold i3FDom
  rw [volume_restrict_prod5, lintegral_prod _ hg.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [← i3e_photon_signed_part hx k,
    lintegral_prod _ (show Measurable (fun y => g (x, y)) by fun_prop).aemeasurable]
  refine lintegral_congr fun s => ?_
  rw [lintegral_prod _ (show Measurable (fun y => g (x, s, y)) by fun_prop).aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [lintegral_prod _ (show Measurable (fun y => g (x, s, u, y)) by fun_prop).aemeasurable]

end QED.ThreeLoopE

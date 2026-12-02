/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1Def
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The middle-photon integral of the triple-cross period

The two Symanzik polynomials are affine in the parameter on `D₇`, and the numerator
is constant along this direction. The determinant of the affine coefficients is the
square of the numerator. The coincident case therefore gives a zero slice.
-/

public section

open MeasureTheory Set Filter Topology Real

namespace QED.ThreeLoopE

private noncomputable def i1PhotonPrimitive (a b c d t : ℝ) : ℝ :=
  a / (a * d - b * c) ^ 2 * log ((a * t + b) / (c * t + d)) +
    1 / ((a * d - b * c) * (c * t + d))

private theorem hasDerivAt_i1PhotonPrimitive {a b c d t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a * d - b * c ≠ 0) (ht : 0 ≤ t) :
    HasDerivAt (i1PhotonPrimitive a b c d) (1 / ((a * t + b) * (c * t + d) ^ 2)) t := by
  have hu : 0 < a * t + b := by positivity
  have hf : 0 < c * t + d := by positivity
  have hU : HasDerivAt (fun t => a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hF : HasDerivAt (fun t => c * t + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  have hlog := ((hU.div hF hf.ne').log (div_pos hu hf).ne').const_mul
    (a / (a * d - b * c) ^ 2)
  have hdiv := (hasDerivAt_const t (1 : ℝ)).div (hF.const_mul (a * d - b * c))
    (mul_ne_zero he hf.ne')
  convert hlog.add hdiv using 1
  · rfl
  · simp only [Pi.div_apply]
    field_simp [hu.ne', hf.ne', he]
    ring

private theorem tendsto_i1PhotonPrimitive {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (i1PhotonPrimitive a b c d) atTop
      (𝓝 (a / (a * d - b * c) ^ 2 * log (a / c))) := by
  have htinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun t : ℝ => a + b * t⁻¹) atTop (𝓝 a) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (htinv.const_mul b)
  have h2 : Tendsto (fun t : ℝ => c + d * t⁻¹) atTop (𝓝 c) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (htinv.const_mul d)
  have hquot : Tendsto (fun t : ℝ => (a * t + b) / (c * t + d)) atTop (𝓝 (a / c)) := by
    refine (h1.div h2 hc.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hz : 0 < c * t + d := by positivity
    have hnz : 0 < c + d * t⁻¹ := by positivity
    change (a + b * t⁻¹) / (c + d * t⁻¹) = (a * t + b) / (c * t + d)
    field_simp [ht.ne', hz.ne', hnz.ne']

  have hF : Tendsto (fun t : ℝ => c * t + d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hc)
  have hinv : Tendsto (fun t : ℝ => (c * t + d)⁻¹) atTop (𝓝 0) := hF.inv_tendsto_atTop
  have hlog : Tendsto (fun t => log ((a * t + b) / (c * t + d))) atTop (𝓝 (log (a / c))) :=
    (continuousAt_log (div_pos ha hc).ne').tendsto.comp hquot
  unfold i1PhotonPrimitive
  simp_rw [one_div, mul_inv]
  simpa only [mul_zero, add_zero] using
    (hlog.const_mul (a / (a * d - b * c) ^ 2)).add
      (hinv.const_mul (a * d - b * c)⁻¹)

/-- The integral of an affine denominator times a squared affine denominator. -/
theorem integral_Ioi_i1PhotonAffine {a b c d q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a * d - b * c = q ^ 2) :
    (∫ t in Ioi (0 : ℝ), q / ((a * t + b) * (c * t + d) ^ 2)) =
      q * (a / (a * d - b * c) ^ 2 * log (a * d / (b * c)) -
        1 / (d * (a * d - b * c))) := by
  by_cases hq : q = 0
  · simp [hq]
  have he : a * d - b * c ≠ 0 := h ▸ pow_ne_zero _ hq
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 / ((a * t + b) * (c * t + d) ^ 2) := by
    intro t ht
    have ht' : 0 < t := ht
    positivity
  have hv := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht => hasDerivAt_i1PhotonPrimitive ha hb hc hd he ht) hpos
    (tendsto_i1PhotonPrimitive (b := b) ha hc hd)
  simp only [div_eq_mul_inv, one_mul] at hv
  rw [show (fun t : ℝ => q / ((a * t + b) * (c * t + d) ^ 2)) =
      (fun t : ℝ => q * (((a * t + b) * (c * t + d) ^ 2)⁻¹)) by
        simp only [div_eq_mul_inv],
    integral_const_mul, hv]
  simp only [i1PhotonPrimitive, mul_zero, zero_add]
  have hlog : log (a * d / (b * c)) = log (a / c) - log (b / d) := by
    rw [← log_div (div_pos ha hc).ne' (div_pos hb hd).ne']
    congr 1
    field_simp [hc.ne', hb.ne', hd.ne']
  rw [hlog]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem i1PhotonBlock_resultant (a c d e f g h i : ℝ) :
    let α := a * f - c ^ 2
    let β := f * d ^ 2 - 2 * c * d * e + a * e ^ 2
    let γ := f * g ^ 2 - 2 * c * g * i + a * i ^ 2
    let δ := f * d * g - c * (d * i + e * g) + a * e * i
    let H := α * h ^ 2 - 2 * h * δ - (e * g - d * i) ^ 2
    α * H + β * γ = (α * h - δ) ^ 2 := by
  dsimp
  ring

private theorem i1PhotonCoeffs (y : Fin 8 → ℝ) (t : ℝ) :
    let a := y 0 + y 1 + y 2 + y 5
    let b := y 1 + y 2 + y 3
    let c := y 2
    let d := y 1 + y 2
    let e := y 2 + y 3
    let f := y 2 + y 3 + y 4 + y 7
    let g := y 0 + y 1 + y 2
    let h := y 1 + y 2 + y 3
    let i := y 2 + y 3 + y 4
    let α := a * f - c ^ 2
    let β := f * d ^ 2 - 2 * c * d * e + a * e ^ 2
    let γ := f * g ^ 2 - 2 * c * g * i + a * i ^ 2
    let δ := f * d * g - c * (d * i + e * g) + a * e * i
    let H := α * h ^ 2 - 2 * h * δ - (e * g - d * i) ^ 2
    i1U (Function.update y 6 t) = α * (b + t) - β ∧
    i1F (Function.update y 6 t) = γ * (b + t) + H ∧
    i1Q (Function.update y 6 t) = α * h - δ := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · norm_num [i1U, Function.update]
    ring
  · norm_num [i1F, Function.update]
    ring
  · norm_num [i1Q, Function.update]
    ring

private theorem i1PhotonAffines (y : Fin 8 → ℝ) :
    let b := i1U (Function.update y 6 0)
    let d := i1F (Function.update y 6 0)
    let a := i1U (Function.update y 6 1) - b
    let c := i1F (Function.update y 6 1) - d
    let q := i1Q (Function.update y 6 0)
    (∀ t, i1U (Function.update y 6 t) = a * t + b ∧
          i1F (Function.update y 6 t) = c * t + d ∧
          i1Q (Function.update y 6 t) = q) ∧ a * d - b * c = q ^ 2 := by
  dsimp
  constructor
  · intro t
    obtain ⟨hU, hF, hQ⟩ := i1PhotonCoeffs y t
    obtain ⟨hU0, hF0, hQ0⟩ := i1PhotonCoeffs y 0
    obtain ⟨hU1, hF1, -⟩ := i1PhotonCoeffs y 1
    refine ⟨?_, ?_, hQ.trans hQ0.symm⟩
    · rw [hU, hU0, hU1]
      ring
    · rw [hF, hF0, hF1]
      ring
  · obtain ⟨hU0, hF0, hQ0⟩ := i1PhotonCoeffs y 0
    obtain ⟨hU1, hF1, -⟩ := i1PhotonCoeffs y 1
    rw [hU0, hF0, hQ0, hU1, hF1]
    have h := i1PhotonBlock_resultant (y 0 + y 1 + y 2 + y 5) (y 2) (y 1 + y 2)
      (y 2 + y 3) (y 2 + y 3 + y 4 + y 7) (y 0 + y 1 + y 2) (y 1 + y 2 + y 3)
      (y 2 + y 3 + y 4)
    dsimp only at h
    linear_combination h

private theorem i1PhotonCoeffs_pos {y : Fin 8 → ℝ} (hy : ∀ i, i ≠ 6 → 0 < y i) :
    let b := i1U (Function.update y 6 0)
    let d := i1F (Function.update y 6 0)
    let a := i1U (Function.update y 6 1) - b
    let c := i1F (Function.update y 6 1) - d
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  dsimp
  have h0 := hy 0 (by decide)
  have h1 := hy 1 (by decide)
  have h2 := hy 2 (by decide)
  have h3 := hy 3 (by decide)
  have h4 := hy 4 (by decide)
  have h5 := hy 5 (by decide)
  have h7 := hy 7 (by decide)
  obtain ⟨hU0, hF0, -⟩ := i1PhotonCoeffs y 0
  obtain ⟨hU1, hF1, -⟩ := i1PhotonCoeffs y 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU0, hU1]
    convert (show 0 < (y 0 + y 1 + y 5) * (y 3 + y 4 + y 7) +
        y 2 * (y 0 + y 1 + y 5 + (y 3 + y 4 + y 7)) by positivity) using 1
    ring
  · norm_num [i1U, Function.update]
    positivity
  · rw [hF0, hF1]
    convert (show 0 < (y 3 + y 4 + y 7) * (y 0 + y 1 + y 2) ^ 2 +
        (y 0 + y 1 + y 5) * (y 2 + y 3 + y 4) ^ 2 +
        y 2 * ((y 0 + y 1 + y 2) - (y 2 + y 3 + y 4)) ^ 2 by positivity) using 1
    ring
  · norm_num [i1F, Function.update]
    positivity

/-- The projective density integrated in the middle-photon coordinate over the positive ray. -/
theorem integral_Ioi_i1Photon {y : Fin 8 → ℝ} (hy : ∀ i, i ≠ 6 → 0 < y i) :
    let b := i1U (Function.update y 6 0)
    let d := i1F (Function.update y 6 0)
    let a := i1U (Function.update y 6 1) - b
    let c := i1F (Function.update y 6 1) - d
    let q := i1Q (Function.update y 6 0)
    (∫ t in Ioi (0 : ℝ), i1Q (Function.update y 6 t) /
      (i1U (Function.update y 6 t) * i1F (Function.update y 6 t) ^ 2)) =
      q * (a / (a * d - b * c) ^ 2 * log (a * d / (b * c)) -
        1 / (d * (a * d - b * c))) := by
  dsimp
  obtain ⟨hAff, hdet⟩ := i1PhotonAffines y
  obtain ⟨ha, hb, hc, hd⟩ := i1PhotonCoeffs_pos hy
  refine (setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)).trans
    (integral_Ioi_i1PhotonAffine ha hb hc hd hdet)
  obtain ⟨hU, hF, hQ⟩ := hAff t
  exact congrArg₂ (· / ·) hQ (congrArg₂ (fun u f : ℝ => u * f ^ 2) hU hF)

end QED.ThreeLoopE

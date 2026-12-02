/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3ElectronColumns

/-!
# The boundary dilogarithm in the electron variable

At the compact photon endpoint the argument and its complement are positive
ratios of the same affine factors used in the electron moment columns.
-/

public section

open Real Set QED.ThreeLoopD QED.Polylog

namespace QED.ThreeLoopE

/-- The boundary dilogarithm argument. -/
@[expose] noncomputable def i3eElectronBoundaryArg (c e f : ℝ) : ℝ :=
  i3VDel c e f / ((c + f) * (1 + e + f))

/-- Minus the logarithm of the complement of the boundary argument. -/
@[expose] noncomputable def i3eElectronBoundaryLog (c e f : ℝ) : ℝ :=
  log (c + f) + log (1 + e + f) - log (c + f + f ^ 2)

/-- The coefficient of the logarithm in the boundary term. -/
@[expose] noncomputable def i3eElectronBoundaryFactor (c e f : ℝ) : ℝ :=
  2 * (log (c + f) - log (c + f + f ^ 2)) + log (i3VDel c e f) - log (1 + e + f)

/-- The compact photon boundary in the electron letters. -/
@[expose] noncomputable def i3eElectronBoundary (c e f : ℝ) : ℝ :=
  Li₂ (i3eElectronBoundaryArg c e f) +
    i3eElectronBoundaryLog c e f * i3eElectronBoundaryFactor c e f

/-- The complement of the boundary argument. -/
theorem one_sub_i3eElectronBoundaryArg {c e f : ℝ} (hc : 0 < c) (he : 0 < e) (hf : 0 < f) :
    1 - i3eElectronBoundaryArg c e f = (c + f + f ^ 2) / ((c + f) * (1 + e + f)) := by
  unfold i3eElectronBoundaryArg
  have ha : 0 < c + f := add_pos hc hf
  have hb : 0 < 1 + e + f := by positivity
  field_simp [ha.ne', hb.ne']
  unfold i3VDel
  ring

/-- The boundary expression agrees with the previous compact photon definition. -/
theorem i3eElectronBoundary_eq_compact {c e f : ℝ} (hc : 0 < c) (he : 0 < e) (hf : 0 < f) :
    i3eElectronBoundary c e f = i3eCompactPhoton c e f 1 := by
  let δ := i3VDel c e f
  let A := c + f
  let C := c + f + f ^ 2
  let G := 1 + e + f
  have hδ : 0 < δ := by unfold δ i3VDel; positivity
  have hA : 0 < A := add_pos hc hf
  have hC : 0 < C := by unfold C; positivity
  have hG : 0 < G := by unfold G; positivity
  unfold i3eElectronBoundary i3eElectronBoundaryArg i3eElectronBoundaryLog
    i3eElectronBoundaryFactor i3eCompactPhoton
  simp only [sub_self, mul_zero, zero_add, mul_one, log_one, sub_zero]
  change Li₂ (δ / (A * G)) + (log A + log G - log C) *
    (2 * (log A - log C) + log δ - log G) =
    Li₂ (δ ^ 2 / (A * (G * δ))) + log (A * (G * δ) / (C * δ)) *
      (2 * log (A / C) + 2 * log δ - log (G * δ))
  rw [show δ ^ 2 / (A * (G * δ)) = δ / (A * G) by field_simp [hδ.ne', hA.ne', hG.ne'],
    show A * (G * δ) / (C * δ) = A * G / C by field_simp [hδ.ne', hC.ne'],
    log_div hA.ne' hC.ne', log_div (mul_pos hA hG).ne' hC.ne',
    log_mul hA.ne' hG.ne', log_mul hG.ne' hδ.ne']
  ring

/-- Derivative of the compact boundary in the simple electron letters. -/
theorem hasDerivAt_i3eElectronBoundary {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) :
    let c := x * (1 - x)
    let r := (c + f)⁻¹
    let s := (f + x)⁻¹ + (f + (1 - x))⁻¹
    let v := (f + c * e / (c + e))⁻¹
    let t := (1 + e + f)⁻¹
    HasDerivAt (fun y => i3eElectronBoundary c e y)
      (i3eElectronBoundaryLog c e f * (r - 2 * s + 2 * v - 2 * t) +
        (r + t - s) * i3eElectronBoundaryFactor c e f) f := by
  intro c r s v t
  let δ := i3VDel c e f
  let A := c + f
  let C := c + f + f ^ 2
  let G := 1 + e + f
  let k := i3eElectronBoundaryArg c e f
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hδ : 0 < δ := by unfold δ i3VDel; positivity
  have hA : 0 < A := add_pos hc hf
  have hC : 0 < C := by unfold C; positivity
  have hG : 0 < G := by unfold G; positivity
  have hk : k ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hδ (mul_pos hA hG), sub_pos.mp ?_⟩
    change 0 < 1 - i3eElectronBoundaryArg c e f
    rw [one_sub_i3eElectronBoundaryArg hc he hf]
    exact div_pos hC (mul_pos hA hG)
  have hId := hasDerivAt_id f
  have hA' : HasDerivAt (fun y => c + y) 1 f := hId.const_add c
  have hG' : HasDerivAt (fun y => 1 + e + y) 1 f := hId.const_add (1 + e)
  have hδ' := hasDerivAt_i3e_delta c e f
  have hδrate := (hδ'.log hδ.ne').unique (hasDerivAt_i3e_delta_log hc he hf)
  have hk' : HasDerivAt (i3eElectronBoundaryArg c e) (k * (v - r - t)) f := by
    refine (hδ'.div (hA'.mul hG') (mul_ne_zero hA.ne' hG.ne')).congr_deriv ?_
    change ((c + e) * (A * G) - δ * (1 * G + A * 1)) / (A * G) ^ 2 =
      (δ / (A * G)) * (v - A⁻¹ - G⁻¹)
    change (c + e) / δ = v at hδrate
    rw [← hδrate]
    field_simp [hδ.ne', hA.ne', hG.ne']
    ring
  have hLi := (hasDerivAt_Li₂' hk).comp f hk'
  have hAlog := (hA'.log hA.ne').congr_deriv (show 1 / A = r from one_div A)
  have hGlog := (hG'.log hG.ne').congr_deriv (show 1 / G = t from one_div G)
  have hClog := hasDerivAt_i3eElectronEnd_log hx he hf .c
  have hδlog := hasDerivAt_i3e_delta_log hc he hf
  have hL : HasDerivAt (i3eElectronBoundaryLog c e) (r + t - s) f :=
    (hAlog.add hGlog).sub hClog
  have hB : HasDerivAt (i3eElectronBoundaryFactor c e) (2 * (r - s) + v - t) f :=
    (((hAlog.sub hClog).const_mul 2).add hδlog).sub hGlog
  refine (hLi.add (hL.mul hB)).congr_deriv ?_
  have hlog : -log (1 - k) = i3eElectronBoundaryLog c e f := by
    change -log (1 - i3eElectronBoundaryArg c e f) = _
    rw [one_sub_i3eElectronBoundaryArg hc he hf, log_div hC.ne' (mul_pos hA hG).ne',
      log_mul hA.ne' hG.ne']
    unfold i3eElectronBoundaryLog
    change -(log C - (log A + log G)) = log A + log G - log C
    ring
  rw [hlog]
  field_simp [hk.1.ne']
  ring

end QED.ThreeLoopE

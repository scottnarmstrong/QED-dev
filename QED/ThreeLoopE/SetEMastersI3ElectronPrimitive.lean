/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3ElectronRateTable

/-!
# An explicit third-electron primitive

Integrating the grouped poles by parts reduces their dilogarithmic
coefficients to products of affine logarithms. The finite interval
primitive uses real dilogarithms and trilogarithms.
-/

public section

open Real Set QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- An explicit primitive on either component of the positive electron domain. -/
@[expose] noncomputable def i3eElectronPrimitive (x e f : ℝ) : ℝ :=
  let c := x * (1 - x)
  let p := c / e
  let q := c * e / (c + e)
  (-(i3eElectronGroupP c e f * log f) -
    i3eElectronGroupQ c e f * log (f + q) +
    i3eElectronGroupR c e f * log (f - p) +
    i3eElectronLogRatePrim (i3eElectronPTable x e) x e .zero f +
    i3eElectronLogRatePrim (i3eElectronQTable x e) x e .plusQ f -
    i3eElectronLogRatePrim (i3eElectronRTable x e) x e .minusP f) / (c * e)

/-- The primitive differentiates to the subtracted photon period. -/
theorem hasDerivAt_i3eElectronPrimitive {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) :
    HasDerivAt (i3eElectronPrimitive x e)
      (i3eElectronPartialFractions (x * (1 - x)) e f) f := by
  let c := x * (1 - x)
  let p := c / e
  let q := c * e / (c + e)
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hNZ := i3eElectronFactor_ne_zero hx he hf hne
  have hp : f - p ≠ 0 := by simpa only [i3eElectronOffset, ← sub_eq_add_neg, p, c] using hNZ .minusP
  have hq : f + q ≠ 0 := hNZ .plusQ
  have hL₁ := (hasDerivAt_id f).log hf.ne'
  have hL₂ := ((hasDerivAt_id f).add_const q).log hq
  have hL₃ := ((hasDerivAt_id f).sub_const p).log hp
  have hP := (hasDerivAt_i3eElectronGroupP_table hx he hf hne).mul hL₁
  have hQ := (hasDerivAt_i3eElectronGroupQ_table hx he hf hne).mul hL₂
  have hR := (hasDerivAt_i3eElectronGroupR_table hx he hf hne).mul hL₃
  have h₁ := hasDerivAt_i3eElectronLogRatePrim hx he hf hne (i3eElectronPTable x e) .zero
  have h₂ := hasDerivAt_i3eElectronLogRatePrim hx he hf hne (i3eElectronQTable x e) .plusQ
  have h₃ := hasDerivAt_i3eElectronLogRatePrim hx he hf hne (i3eElectronRTable x e) .minusP
  have h := ((((hP.neg.sub hQ).add hR).add h₁).add h₂).sub h₃
  refine (h.div_const (c * e)).congr_deriv ?_
  rw [i3eElectronPartialFractions_eq_groups hc he hf hne]
  simp only [i3eElectronOffset, add_zero, ← sub_eq_add_neg, id_eq]
  dsimp only [p, q, c]
  ring

/-- Exact evaluation over a finite interval contained in one pole-free component. -/
theorem intervalIntegral_i3eElectronPartialFractions {x e a b : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (he : 0 < e) (ha : 0 < a) (hab : a ≤ b)
    (hne : ∀ f ∈ Icc a b, x * (1 - x) ≠ e * f) :
    (∫ f in a..b, i3eElectronPartialFractions (x * (1 - x)) e f) =
      i3eElectronPrimitive x e b - i3eElectronPrimitive x e a := by
  let c := x * (1 - x)
  let p := c / e
  let q := c * e / (c + e)
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hpos (f : ℝ) (hf : f ∈ Icc a b) : 0 < f := ha.trans_le hf.1
  have hP : ContinuousOn (i3eElectronGroupP c e) (Icc a b) := fun f hf =>
    (hasDerivAt_i3eElectronGroupP hx he (hpos f hf) (hne f hf)).continuousAt.continuousWithinAt
  have hQ : ContinuousOn (i3eElectronGroupQ c e) (Icc a b) := fun f hf =>
    (hasDerivAt_i3eElectronGroupQ hx he (hpos f hf) (hne f hf)).continuousAt.continuousWithinAt
  have hR : ContinuousOn (i3eElectronGroupR c e) (Icc a b) := fun f hf =>
    (hasDerivAt_i3eElectronGroupR hx he (hpos f hf) (hne f hf)).continuousAt.continuousWithinAt
  have hq : 0 < q := by unfold q; positivity
  have h₁ := (hP.div continuous_id.continuousOn (fun f hf => (hpos f hf).ne')).neg
  have cq : Continuous (fun f : ℝ => f + q) := by fun_prop
  have cp : Continuous (fun f : ℝ => f - p) := by fun_prop
  have h₂ := hQ.div cq.continuousOn
    (fun f hf => (add_pos (hpos f hf) hq).ne')
  have h₃ := hR.div cp.continuousOn (fun f hf => by
    have hh := i3eElectronFactor_ne_zero hx he (hpos f hf) (hne f hf) .minusP
    simpa only [i3eElectronOffset, ← sub_eq_add_neg, p, c] using hh)
  have hG : ContinuousOn (i3eElectronPartialFractions c e) (Icc a b) :=
    (((h₁.sub h₂).add h₃).div_const (c * e)).congr fun f hf =>
      i3eElectronPartialFractions_eq_groups hc he (hpos f hf) (hne f hf)
  have hD (f : ℝ) (hf : f ∈ Icc a b) :=
    hasDerivAt_i3eElectronPrimitive hx he (hpos f hf) (hne f hf)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun f hf => (hD f hf).continuousAt.continuousWithinAt)
    (fun f hf => hD f ⟨hf.1.le, hf.2.le⟩) (hG.intervalIntegrable_of_Icc hab)

end QED.ThreeLoopE

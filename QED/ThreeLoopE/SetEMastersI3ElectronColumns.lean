/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI3ElectronMoments

/-!
# The four electron moment columns and their derivatives

The moment table after the photon integrations is sparse. Summing its
differentials leaves only log-linear kernels in the third electron variable.
-/

public section

open Real Set QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The four columns of affine endpoint differences after photon integration. -/
@[expose] noncomputable def i3eElectronColumn (c e f : ℝ) (k : I3eElectronFactor) : ℝ :=
  let N := i3eElectronMoment c e f
  let R := i3eElectronMomentR c e f
  match k with
  | .a => 3 * N .a .a + N .b .a - 3 * N .c .a - R .a
  | .b => -4 * N .b .b + 3 * N .d .b + R .b
  | .c => -4 * N .a .c + 4 * N .c .c - N .d .c + R .c
  | .d => 4 * N .b .d - 3 * N .d .d - R .d

/-- The column derivative written in the simple electron letters. -/
@[expose] noncomputable def i3eElectronColumnRate (x e f : ℝ) (k : I3eElectronFactor) : ℝ :=
  let c := x * (1 - x)
  let u := f⁻¹
  let v := (f + c * e / (c + e))⁻¹
  let w := (f - c / e)⁻¹
  let r := (c + f)⁻¹
  let s := (f + x)⁻¹ + (f + (1 - x))⁻¹
  let t := (1 + e + f)⁻¹
  let L := i3eElectronLogRatio c e f
  let J := fun i => log (i3eElectronEnd c e f i)
  match k with
  | .a => -3 * L .c * w + r * (3 * J .a + J .b - 3 * J .c) +
      u * (-3 * L .a + 3 * L .c) + v * (-3 * J .a - J .b + 3 * J .c + L .b)
  | .b => 3 * L .d * w + v * (2 * L .b - 3 * L .d)
  | .c => s * (-4 * J .a + 4 * J .c - J .d) + u * (4 * L .a - 4 * L .c) +
      v * (4 * J .a - 4 * J .c + J .d - L .d) + w * (2 * L .c + L .d)
  | .d => -3 * L .d * w + t * (4 * J .b - 3 * J .d) + v * (-4 * L .b + 5 * L .d)

/-- Differentiation of each column away from the coincidence. -/
theorem hasDerivAt_i3eElectronColumn {x e f : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (he : 0 < e) (hf : 0 < f) (hne : x * (1 - x) ≠ e * f) (k : I3eElectronFactor) :
    HasDerivAt (fun y => i3eElectronColumn (x * (1 - x)) e y k)
      (i3eElectronColumnRate x e f k) f := by
  let c := x * (1 - x)
  have hc : 0 < c := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hD := hasDerivAt_i3eElectronMoment_diagonal hx he hf hne
  have hR := hasDerivAt_i3eElectronMomentR hc he hf hne
  have hAB := hasDerivAt_i3eElectronMoment_pair hx he hf hne .ab
  have hAC := hasDerivAt_i3eElectronMoment_pair hx he hf hne .ac
  have hBD := hasDerivAt_i3eElectronMoment_pair hx he hf hne .bd
  have hCD := hasDerivAt_i3eElectronMoment_pair hx he hf hne .cd
  cases k
  · exact ((((hD .a).const_mul 3).add hAB.2).sub ((hAC.2).const_mul 3)).sub
        (hR .a) |>.congr_deriv (by
          simp only [i3eElectronColumnRate, i3eElectronMomentRate, I3eElectronPair.factors,
            i3eElectronPairRate, i3eElectronEndRate, i3eElectronSlopeRate, div_eq_mul_inv]
          ring)
  · exact ((((hD .b).const_mul (-4)).add ((hBD.2).const_mul 3)).add
        (hR .b)).congr_deriv (by
          simp only [i3eElectronColumnRate, i3eElectronMomentRate, I3eElectronPair.factors,
            i3eElectronPairRate, i3eElectronEndRate, i3eElectronSlopeRate]
          ring)
  · exact (((((hAC.1).const_mul (-4)).add ((hD .c).const_mul 4)).sub hCD.2).add
        (hR .c)).congr_deriv (by
          simp only [i3eElectronColumnRate, i3eElectronMomentRate, I3eElectronPair.factors,
            i3eElectronPairRate, i3eElectronEndRate, i3eElectronSlopeRate, div_eq_mul_inv]
          ring)
  · exact ((((hBD.1).const_mul 4).sub ((hD .d).const_mul 3)).sub
        (hR .d)).congr_deriv (by
          simp only [i3eElectronColumnRate, i3eElectronMomentRate, I3eElectronPair.factors,
            i3eElectronPairRate, i3eElectronEndRate, i3eElectronSlopeRate]
          ring)

end QED.ThreeLoopE

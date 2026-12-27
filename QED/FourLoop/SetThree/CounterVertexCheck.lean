/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.CounterVertexInner
public import QED.ChainProof.SetECtSkelValue
import all QED.ChainProof.SetECtMassValue

/-!
# The counterterm graphs with plain photons: comparison with the known values

If every photon is the regulated propagator, the values of the graphs with counterterms are known as
parametric integrals `onePv` and `twoPv`.

* `oneW_plain`, `twoW_plain`: the integrals of the densities against the plain weights are the known
  integrals against the photon regulators.
* `inner_onePv`, `double_onePv`: the values at rest of the graphs with one photon are the known
  ones, `m⁴ e⁻¹ onePv` with the coefficients of the counterterms.
* `plain_twoPv`: the plain value in the formula for the graphs with two photons is `m⁸ e⁻¹` times
  the known sum of `twoPv` over the two skeletons.
-/

@[expose] public section

open Complex
open QED.WickModel QED.OrderNine QED.ThreeLoopE
open QED.ChainProof.SetECtProj
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Link
open QED.FourLoop.SetThree

namespace QED.FourLoop.Rows

variable {X : Params}

theorem oneW_plain (g : ℝ → ℂ) : oneW (plainWeight X) g = regOne X g := by rfl

theorem twoW_plain (g : ℝ → ℝ → ℂ) : twoW (plainWeight X) (plainWeight X) g = regTwo X g := by
  rfl

private theorem one_eq (h : Physical X) (he : X.e ≠ 0) (c : Fin 3 → ℂ) :
    I * loopUnit X / 48 * (c 0 * oneW (plainWeight X) (ctV0One 4) +
        c 1 * oneW (plainWeight X) (ctV1One 4) + c 2 * oneW (plainWeight X) (ctV2One 4)) =
      (X.e : ℂ)⁻¹ * ((X.m : ℂ) ^ 4 * onePv X c) := by
  have h2 : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  rw [onePv_value he h.hm h.hγ h.hL c, oneW_plain, oneW_plain, oneW_plain, loopUnit]
  push_cast
  field_simp

/-- **The graphs with one counterterm of level `1` and a plain photon** have the known value. -/
theorem inner_onePv (h : Physical X) (he : X.e ≠ 0) {D : Ct} (hd : lower X D) {E : Ct}
    (hE : E.d₁ electron 1 = E.d₂ electron 1) :
    HasRestValue X (plainRows innerGraphs X E) ((X.e : ℂ)⁻¹ *
      ((X.m : ℂ) ^ 4 * onePv X ![kineticPart X E 1, massPart X E 1, 0])) := by
  have h1 := (innerFormula h he hd hE).1
  rw [← one_eq h he]
  simpa using h1

/-- **The graphs with two counterterms of level `0` and a plain photon** have the known value. -/
theorem double_onePv (h : Physical X) (he : X.e ≠ 0) {D : Ct} (hd : lower X D) {E : Ct}
    (hE : E.d₁ electron 0 = E.d₂ electron 0) :
    HasRestValue X (plainRows doubleGraphs X E) ((X.e : ℂ)⁻¹ *
      ((X.m : ℂ) ^ 4 * onePv X ![0, 0, (massPart X E 0 : ℂ) ^ 2])) := by
  have h1 := (doubleFormula h he hd hE).1
  rw [← one_eq h he]
  simpa using h1

/-- The plain value in the formula for the graphs with two photons, in terms of the known values of
the two skeletons. -/
theorem plain_twoPv (h : Physical X) (he : X.e ≠ 0) (c : Fin 2 → ℂ) :
    I * (loopUnit X : ℂ) ^ 2 / 48 *
        (c 0 * twoW (plainWeight X) (plainWeight X) (ctV0Two 4) +
          c 1 * twoW (plainWeight X) (plainWeight X) (ctV1Two 4)) =
      (X.e : ℂ)⁻¹ * ((X.m : ℂ) ^ 8 * ∑ s, twoPv X s c) := by
  have h2 : (X.e : ℂ) ≠ 0 := ofReal_ne_zero.2 he
  rw [twoPv_value he h.hm h.hγ h.hL c, twoW_plain, twoW_plain, loopUnit]
  push_cast
  field_simp

end QED.FourLoop.Rows

end

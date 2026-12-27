/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ValueTotal

/-!
# The Euclidean form from the photon counterterm

`Subtraction` is the statement that the photon counterterm is the integral of half the second
derivative of `tensorDensity` at zero momentum. It is proved as `Euclid.subtraction` in
ShiftValue.lean. `euclideanForm_of_subtraction` proves that it implies `EuclideanForm`.
-/

@[expose] public section
open QED.WickModel
namespace QED.FourLoop.QuenchedLoop.Euclid
noncomputable section
open Complex MeasureTheory Set
open QED.Graded QED.OrderNine QED.Numerical.Level
open QED.FourLoop.QuenchedLoop.Rows QED.FourLoop.Nested
open QED.ChainProof.SetANestedAt (spVec)
open QED.ChainPilot.KS (Physical)

/-- **The photon counterterm as an integral over photon parameters**, as a statement. It is proved
as `Euclid.subtraction` in ShiftValue.lean. -/
def Subtraction (X : Params) : Prop :=
  IntegrableOn (fun t => pairWeight X t * iteratedDeriv 2 (tensorDensity X t) 0) quadrant ∧
    ∀ s : ℝ, 0 < s → (((X.e ^ 6 * (quenchedShare X (someLower X)).2 : ℝ) : ℂ) *
      GradedProof.VP2.vpT (spVec (X.m ^ 2 * s)) 2 2).re = X.m ^ 2 * s * coupling X ^ 3 *
        ((∫ t in quadrant, pairWeight X t * iteratedDeriv 2 (tensorDensity X t) 0) / 2)

/-- The regulated polarization is the integral of `loopDensity`, if the photon counterterm is
given by `Subtraction`. -/
theorem regulatedPol_density {X : Params} (hX : Physical X) (h : Subtraction X) {s : ℝ}
    (hs : 0 < s) : IntegrableOn (fun t => pairWeight X t * loopDensity X t s) quadrant ∧
      regulatedPol X s = ∫ t in quadrant, pairWeight X t * loopDensity X t s := by
  have hm := hX.toRegulated.hm
  have he := hX.toRegulated.he
  have i1 := (density_integral 2 hX (Real.sqrt_pos.mpr hs)).1
  simp only [tensorDensityAt_two] at i1
  have e : (fun t => pairWeight X t * loopDensity X t s) = fun t =>
      s⁻¹ * (pairWeight X t * tensorDensity X t √s) -
        1 / 2 * (pairWeight X t * iteratedDeriv 2 (tensorDensity X t) 0) := by
    funext t
    rw [loopDensity]
    ring
  rw [e]
  refine ⟨(i1.const_mul _).sub (h.1.const_mul _), ?_⟩
  rw [integral_sub (i1.const_mul _) (h.1.const_mul _), integral_const_mul, integral_const_mul,
    regulatedPol_total hX hs, h.2 s hs, coupling]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The Euclidean form follows from the photon counterterm.** -/
theorem euclideanForm_of_subtraction (h : ∀ X : Params, Physical X → Subtraction X) :
    EuclideanForm := by
  intro X hX a b ha ham hmb s hs
  have hP : Physical (withPhoton X a b) := physical_withPhoton hX ha ham hmb
  have := regulatedPol_density hP (h _ hP) hs
  simpa only [pairWeight, loopDensity_withPhoton] using this

end
end QED.FourLoop.QuenchedLoop.Euclid
end

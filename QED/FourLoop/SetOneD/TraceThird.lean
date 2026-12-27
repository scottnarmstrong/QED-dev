/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.TraceComponent
public import QED.FourLoop.SetOneD.ShiftWard

/-!
# A component orthogonal to the external momentum is a third of the trace

`componentStatement` proves `ComponentStatement`. The identity does not need the integrability of
the integrand, because the Bochner integral of a function that is not integrable is zero by
definition; it has its intended meaning only for integrable integrands. For positive photon
parameters the integrability is `loop_integrable` in ElectronLeg.lean.
-/

@[expose] public section
open QED.WickModel QED.OrderNine
namespace QED.FourLoop.QuenchedLoop.Trace
noncomputable section
open MeasureTheory QED.Numerical.Level
open QED.FourLoop.QuenchedLoop.Electron

variable {n r : ℕ} {X : Params}

/-- The component along the external momentum vanishes. If the integrand is not integrable, this
holds by the convention for the integral. -/
theorem component_leg (hX : Regulated X) (h : Inserts n r)
    (hd : ∀ q, Decays 4 (plainLoop X n r q)) (t : Fin n → ℝ) {κ : ℝ} (h0 : κ ≠ 0) :
    loopTensorAt 1 X n r t κ = 0 := by
  by_cases hi : Integrable (loopIntegrandAt 1 X n r t κ)
  · exact leg_zero hX h hd h0 hi
  · rw [loopTensorAt, integral_undef hi, Complex.zero_re, mul_zero]

/-- **A component orthogonal to the external momentum is a third of the trace.** -/
theorem componentStatement : ComponentStatement := by
  intro X hX n r hnr t _ κ hκ
  apply component_third
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnr
  rcases hnr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact component_leg hX inserts_two (plainLoop_long hX long_two) t hκ
  · exact component_leg hX inserts_one (plainLoop_long hX long_one) t hκ
  · exact component_leg hX inserts_mass (plainLoop_mass hX) t hκ
  · exact component_leg hX inserts_masses (plainLoop_masses hX) t hκ

end
end QED.FourLoop.QuenchedLoop.Trace
end

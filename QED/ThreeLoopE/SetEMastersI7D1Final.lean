/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI7D1Outer
public import QED.ThreeLoopE.SetEMastersI7D1Compact
public import QED.ThreeLoopE.SetEMastersI7D1Linear

/-!
# The derivative of the dotted I7 from its fiber identity

The derivative equals its closed form once the two-dimensional integral at fixed `b` is
identified with the explicit fiber function. That identity is a hypothesis here.
-/

public section

open MeasureTheory Set Real

namespace QED.ThreeLoopE

private theorem i7d1_deriv_of_fiberIntegral
    (h : ∀ᵐ b ∂volume.restrict (Ioo (0 : ℝ) 1), i7d1FiberIntegral b = i7d1Fiber b) :
    deriv setEI7F 0 = setEI7F1 := by
  rw [i7d1_deriv_eq_fiber, integral_congr_ae h, i7d1_integral_fiber.2]
  unfold setEI7F1
  push_cast
  ring

/-- **Conditional.** The linear coefficient of the dotted master, from the two-dimensional fiber
identity at almost every `b`. -/
theorem i7d1_deriv_setEI7F_zero_of_fiber
    (h : ∀ᵐ b ∂volume.restrict (Ioo (0 : ℝ) 1),
      (∫ p in Ioi (0 : ℝ), ∫ v in Ioo (0 : ℝ) 1, i7d1Density b p v) = i7d1Fiber b) :
    deriv setEI7F 0 = setEI7F1 := by
  refine i7d1_deriv_of_fiberIntegral ?_
  filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with b hb hm
  rw [i7d1_fiber_eq_compact hm, hb]

/-- **Conditional.** The same reduction with the fiber in the logarithmic chart, where the
density has only logarithms and one dilogarithm of arguments linear in `σ`. -/
theorem i7d1_deriv_setEI7F_zero_of_linear
    (h : ∀ᵐ b ∂volume.restrict (Ioo (0 : ℝ) 1),
      (∫ a in Ioi (0 : ℝ), ∫ V in Ioo 0 (a / b), ∫ σ in Ioo 0 ((1 + V) / (a - b * V)),
        i7d1LinDensity b a V σ) = i7d1Fiber b) :
    deriv setEI7F 0 = setEI7F1 := by
  refine i7d1_deriv_of_fiberIntegral ?_
  filter_upwards [h, i7d1_fiber_eq_linear] with b hb hm
  rw [hm, hb]

end QED.ThreeLoopE

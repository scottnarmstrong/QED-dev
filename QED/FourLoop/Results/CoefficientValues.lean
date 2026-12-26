/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.Coefficients
public import QED.FourLoop.Results.Precision
public import QED.FourLoop.Results.FiftyFiveBase
public import QED.TotalProof.LeptonCValue

/-!
# The coefficients of the groups and the constants of the proofs

The constants `a1EightSetIa`, `a1EightSetIb`, `a1EightSetIIa`, `a1EightSetIIc` are the constants
`moment 3`, `KS.mixed`, `QFT.Corner.result`, `Same.value` of the proofs.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop

theorem a1EightSetIa_eq_moment : a1EightSetIa = ChainPilot.moment 3 :=
  ChainPilot.eight_chain_value.2.symm

/-- The coefficient of I(a) as an integral over the cube of the one-loop vacuum polarization. -/
theorem a1EightSetIa_eq_integral :
    a1EightSetIa = ∫ x in (0 : ℝ)..1, (1 - x) * ThreeLoop.piHatTwo (x ^ 2 / (1 - x)) ^ 3 :=
  a1EightSetIa_eq_moment

theorem a1EightSetIb_eq_mixed : a1EightSetIb = ChainPilot.KS.mixed :=
  ChainPilot.KS.exact_value.symm

/-- The coefficient of I(b) as an integral over the product of the one- and two-loop vacuum
polarizations. -/
theorem a1EightSetIb_eq_integral :
    a1EightSetIb = ∫ x in (0 : ℝ)..1, 2 * (1 - x) * ThreeLoop.piHatTwo (x ^ 2 / (1 - x)) *
      ThreeLoop.piHatFour (x ^ 2 / (1 - x)) :=
  a1EightSetIb_eq_mixed

theorem a1EightSetIIa_eq_result : a1EightSetIIa = QFT.Corner.result := by
  have h : (∫ x in Ioo (0 : ℝ) 1, QFT.Corner.euclidean x) = QFT.Corner.result :=
    QFT.Corner.representation.1.2
  rw [a1EightSetIIa, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [TotalProof.LeptonC.kappaFour_eq]
  rfl

/-- The integral that defines the coefficient of II(a) converges. -/
theorem a1EightSetIIa_integrable :
    IntervalIntegrable (fun x : ℝ =>
      (ThreeLoop.kappaFour x - 2 * (1 - x) * ThreeLoop.piHatTwo (x ^ 2 / (1 - x))) *
        ThreeLoop.piHatFour (x ^ 2 / (1 - x))) volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 ?_
  refine (QFT.Corner.scalar.1).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [TotalProof.LeptonC.kappaFour_eq]
  rfl

theorem a1EightSetIIc_eq_value : a1EightSetIIc = ChainPilot.Same.value := rfl

end QED.FourLoop

end

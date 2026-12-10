/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.LadderBridgeNumerator
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.Ring

/-!
# UV and soft subtractions in the hierarchical ladder

Use the frame and variables of `QED/TwoLoop/UnitLGraphReduceChengWu.lean`.
The radial variable here is (u=bx/Y²). The subtraction at radial infinity
keeps the constant term of the one-contraction numerator. The outer-soft
subtraction keeps the (x=0) term of the zero-contraction numerator, with
the same damping factor as in the model. The auxiliary line parameter (l)
uses the direction of `QED/DimReg/TwoLoopRainbowFamily.lean`.

The inner-soft term is part of the one-loop counterterm. Its pole cancels
the outer-soft pole after integration. The finite (Y log Y) term from
the radial UV subtraction is assigned to the explicit part to match the
remainder in `QED/TwoLoop/UnitLLinkOuter.lean`.
-/

public section

open Complex Filter Topology MeasureTheory Set

namespace QED.DimReg.LadderBridge

/-- Polynomial from the zero-contraction term at the outer-soft face, including damping. -/
@[expose] noncomputable def ladderOuterSoftCoeff (d : ℂ) (Y x : ℝ) : ℂ :=
  -((Y : ℂ) * (1 - Y) + ladderEpsilon d * (Y : ℂ) ^ 2) * (1 - (x : ℂ)) ^ 3

/-- The (b^0) term of the one-contraction numerator after removing (x/2). -/
@[expose] noncomputable def ladderUVPoly (d : ℂ) (x : ℝ) : ℂ :=
  (1 - ladderEpsilon d) ^ 2 * (1 - (x : ℂ) + ladderEpsilon d * x)

/-- The (b^{-1}) term of the one-contraction numerator after removing (x/2). -/
@[expose] noncomputable def ladderInverseRadialPoly (d : ℂ) (Y x : ℝ) : ℂ :=
  let ε := ladderEpsilon d
  let Y : ℂ := Y
  let x : ℂ := x
  9 * Y * (1 - x) * (1 - Y) -
    ε * (Y - 1) * (12 * x * Y + 9 * x - 13 * Y - 4) +
    ε ^ 2 * (Y - 1) * (3 * x * Y + 3 * x - 5 * Y) + ε ^ 3 * Y ^ 2

/-- The separation into a constant UV term and an inverse radial term. -/
theorem ladderNumeratorOnePair_radial (d : ℂ) (Y x : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ladderNumeratorOnePair d (Y + (1 - Y) * x) x (x / b) ((1 - Y) * x / b)
      (1 + (1 - Y) ^ 2 * x / b) =
      (x : ℂ) / 2 * (ladderUVPoly d x + ladderInverseRadialPoly d Y x / b) := by
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb
  simp only [ladderNumeratorOnePair, ladderUVPoly, ladderInverseRadialPoly]
  push_cast
  field_simp
  ring

/-- At the outer-soft face the projected coefficient agrees with its subtraction. -/
theorem ladderNumeratorNoPair_outer (d : ℂ) (Y : ℝ) :
    ladderNumeratorNoPair d Y 0 = ladderOuterSoftCoeff d Y 0 := by
  simp only [ladderNumeratorNoPair, ladderOuterSoftCoeff, ofReal_zero]
  ring

/-- The radial support and electron weight, with the auxiliary line continuation. -/
@[expose] noncomputable def ladderRadialGate (l : ℂ) (r u : ℝ) : ℂ :=
  if r < u then ((1 - r / u : ℝ) : ℂ) ^ (1 + 8 * l) else 0

/-- The subtracted graph in the variables (Y,x,u), before the finite UV adjustment.
Here (l) is the auxiliary line variable and (d) is the physical dimension. -/
@[expose] noncomputable def ladderRadialRemainder (d l : ℂ) (Y x u : ℝ) : ℂ :=
  let ε := ladderEpsilon d
  let k := ladderRadialGate l (x * (1 - Y) / Y) u
  let p := ladderUVPoly d x
  let q := ladderInverseRadialPoly d Y x
  let t := ladderOuterSoftCoeff d Y x
  let n := ladderNumeratorNoPair d (Y + (1 - Y) * x) x
  let common := (x : ℂ) ^ (-2 * ε + 8 * l) * (Y : ℂ) ^ (-2 * ε - l) *
    ((1 - Y : ℝ) : ℂ) ^ (6 * l) * ((1 - x : ℝ) : ℂ) ^ (3 * l) * (u : ℂ) ^ ε
  common *
    (Gamma (2 + 2 * ε + 6 * l) * (1 + (u : ℂ)) ^ (-2 - 2 * ε - 6 * l) *
        (k * (n - t) + (k - 1) * t) / ((x : ℂ) * Y) +
      Gamma (1 + 2 * ε + 6 * l) * (1 + (u : ℂ)) ^ (-1 - 2 * ε - 6 * l) *
        (Y : ℂ) / 2 * ((k - 1) * p + k * (x : ℂ) * q / ((Y : ℂ) ^ 2 * u)))

/-- The finite density assigned to the explicit term to match the model's UV convention. -/
@[expose] noncomputable def ladderFiniteUV (d : ℂ) (Y x : ℝ) : ℂ :=
  let ε := ladderEpsilon d
  Gamma (1 + ε) ^ 2 * (x : ℂ) ^ (-2 * ε) * (1 - (x : ℂ) + ε * x) *
    (Y : ℂ) ^ (1 - 2 * ε) * Real.log Y

/-- The radial remainder after the finite UV adjustment, including the DR measure conversion. -/
@[expose] noncomputable def ladderRemainder (d : ℂ) (Y x : ℝ) : ℂ :=
  (4 * Real.pi : ℂ) ^ (4 - d) *
    ((∫ u in Ioi (0 : ℝ), ladderRadialRemainder d 0 Y x u) - ladderFiniteUV d Y x)

/-- The integrated outer-soft and inner counterterm contributions after UV pole cancellation.
The two soft poles have been combined by the beta-function recurrence. -/
@[expose] noncomputable def ladderExplicitPart (d : ℂ) : ℂ :=
  let ε := ladderEpsilon d
  (4 * Real.pi : ℂ) ^ (4 - d) * Gamma (1 + ε) ^ 2 *
    ((1 / (1 - 2 * ε) - 1 / 2) *
      ((11 - 12 * ε + 4 * ε ^ 2) / ((1 - 2 * ε) * (2 - 2 * ε) * (3 - 2 * ε)) -
        1 / (1 - 2 * ε) - 1 / 4 - 1 / (2 - 2 * ε) ^ 2))

/-- The separate face terms, after cancellation, give (1/6) in the limit. -/
theorem ladderExplicitPart_four : ladderExplicitPart 4 = 1 / 6 := by
  norm_num [ladderExplicitPart, ladderEpsilon, Gamma_one, cpow_zero]

/-- Continuity of the combined face contribution at four dimensions. -/
theorem tendsto_ladderExplicitPart :
    Tendsto ladderExplicitPart (𝓝 4) (𝓝 (1 / 6)) := by
  rw [← ladderExplicitPart_four]
  have hε : ladderEpsilon 4 = 0 := by norm_num [ladderEpsilon]
  have hreg : ContinuousAt ladderEpsilon 4 := by unfold ladderEpsilon; fun_prop
  have hc : ContinuousAt (fun d : ℂ => Gamma (1 + ladderEpsilon d)) 4 := by
    exact continuousAt_Gamma_one.comp_of_eq (continuousAt_const.add hreg) (by simp [hε])
  have hs : ContinuousAt (fun d : ℂ => (4 * Real.pi : ℂ) ^ (4 - d)) 4 :=
    ContinuousAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast (by positivity :
      (4 * Real.pi : ℝ) ≠ 0)))
  let r : ℂ → ℂ := fun e => (1 / (1 - 2 * e) - 1 / 2) *
    ((11 - 12 * e + 4 * e ^ 2) / ((1 - 2 * e) * (2 - 2 * e) * (3 - 2 * e)) -
      1 / (1 - 2 * e) - 1 / 4 - 1 / (2 - 2 * e) ^ 2)
  have hr : ContinuousAt r 0 := by unfold r; fun_prop (disch := norm_num)
  exact ((hs.mul (hc.pow 2)).mul (hr.comp_of_eq hreg hε)).tendsto

end QED.DimReg.LadderBridge

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumDefs

/-!
# Group I(c), decimals: the outer functions

The functions of the squared momentum `K` that are integrals over `L > 0` of the inner functions
`funE`, `funN`, `funF`, `funQ`, `funA`, times powers of `loopJ L`, `L` and `L + 4`.
Definitions only.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.FourLoop.DressedLoop.Num

noncomputable section

/-- `e = ∫ E / (L + 4) dL`. -/
def outE (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funE K L / (L + 4)

/-- `n2 = ∫ N / (L + 4)² dL`. -/
def outN2 (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funN K L / (L + 4) ^ 2

/-- `n1 = ∫ N / (L + 4) dL`. -/
def outN1 (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funN K L / (L + 4)

/-- `nl = ∫ N / L dL`. -/
def outNl (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funN K L / L

/-- `u0 = ∫ E J(L) dL`. -/
def outU0 (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funE K L * loopJ L

/-- `u1 = ∫ E J(L) / (L + 4) dL`. -/
def outU1 (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funE K L * loopJ L / (L + 4)

/-- `v0 = ∫ N J(L) dL`. -/
def outV0 (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funN K L * loopJ L

/-- `v1 = ∫ N J(L) / (L + 4) dL`. -/
def outV1 (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funN K L * loopJ L / (L + 4)

/-- `f = ∫ F J(L) / (L + 4) dL`. -/
def outF (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funF K L * loopJ L / (L + 4)

/-- `ql = ∫ Q J(L) L dL`. -/
def outQl (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funQ K L * loopJ L * L

/-- `xx = ∫ (Q L² - J(K) / 2) J(L) dL`. -/
def outXx (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), (funQ K L * L ^ 2 - loopJ K / 2) * loopJ L

/-- `q0 = ∫ Q J(L) dL`. -/
def outQ0 (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funQ K L * loopJ L

/-- `b0 = ∫ A J(L) dL`. -/
def outB0 (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funA K L * loopJ L

/-- `sg = ∫ A (1 + J(L)) / (L + 4) dL`. -/
def outSg (K : ℝ) : ℝ := ∫ L in Ioi (0 : ℝ), funA K L * (1 + loopJ L) / (L + 4)

end

end QED.FourLoop.DressedLoop.Num

end

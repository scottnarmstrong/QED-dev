/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblRemInt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The parts of the remainder estimate of the light-by-light integral

The target is `|lblMaster y - lblLead y²| ≤ 0.028 y²` for `0 < y ≤ 1/200`. This file contains only
definitions and the statements (`Prop`s) of independent parts; nothing is assumed anywhere.

With `S = Q₃²` and `M = max Q₁ Q₂`, the twelve terms of the difference are
`y² √(1 - t²) (num_i - lead_i) / S · Π_i` (without `S` for `i = 9`).

* `PartAngle`, `PartPair`, `PartPairFree`: the integral over `t`; the terms of relative order `y`
  are odd in `t` and gain a factor by pairing `t` with `-t`;
* `PartDirichlet`: the integral of `x^a y^b (1 - x - y)^c` over the triangle, for part `PartLoopBound`;
* `PartLoopBound i`: size of the loop function `Π_i`, and its difference between `t` and `-t`;
* `PartMomOne`, `PartMomThree`: the integrals over `Q₁, Q₂`;
* `PartCoef i`: the numerators.
-/

@[expose] public section

open MeasureTheory Set

namespace QED.TotalProof.Lbl

/-! ### A. The angle -/

/-- Part A1. The exact value is `π / (2 max(Q₁,Q₂)²)`; only the upper bound is needed. -/
def PartAngle : Prop := ∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ →
  IntegrableOn (fun t => √(1 - t ^ 2) / thirdSq Q₁ Q₂ t) (Ioo (-1) 1) ∧
  ∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) / thirdSq Q₁ Q₂ t ≤ Real.pi / (2 * max Q₁ Q₂ ^ 2)

/-- The hypotheses on the functions of `t` in the pairing lemmas: `P` is a loop function with bound
`G`, `g` and `h` are odd, `r` is the rest. -/
structure PairData (Q₁ Q₂ G k mg mh W : ℝ) (P g h r : ℝ → ℝ) : Prop where
  hQ₁ : 0 < Q₁
  hQ₂ : 0 < Q₂
  hk : 0 ≤ k
  measP : Measurable P
  measg : Measurable g
  meash : Measurable h
  measr : Measurable r
  oddg : ∀ t, g (-t) = -g t
  oddh : ∀ t, h (-t) = -h t
  boundP : ∀ t ∈ Ioo (-1 : ℝ) 1, |P t| ≤ G
  diffP : ∀ t ∈ Ioo (0 : ℝ) 1, |P t - P (-t)| ≤ 4 * k * (Q₁ * Q₂) * t / max Q₁ Q₂ ^ 2 * G
  boundg : ∀ t ∈ Ioo (-1 : ℝ) 1, |g t| ≤ mg
  boundh : ∀ t ∈ Ioo (-1 : ℝ) 1, |h t| ≤ mh
  boundr : ∀ t ∈ Ioo (-1 : ℝ) 1, |r t| ≤ W

/-- Part A2: one term with the denominator `S`. Write `Q₂²/S = 1 - (Q₁² + 2 Q₁ Q₂ t)/S`; in the
first part pair `t` with `-t` (`∫₀¹ t √(1-t²) = 1/3`, and `8/(3π) ≤ 0.85`), in the second use
`PartAngle`. -/
def PartPair : Prop := ∀ (Q₁ Q₂ G k mg mh W a b : ℝ) (P g h r : ℝ → ℝ),
  PairData Q₁ Q₂ G k mg mh W P g h r → 0 ≤ a → 0 ≤ b →
  |∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) *
      ((a * g t * Q₂ ^ 2 + b * h t * Q₁ ^ 2 + r t) / thirdSq Q₁ Q₂ t) * P t| ≤
    Real.pi / 2 * (G / max Q₁ Q₂ ^ 2 *
      (a * mg * ((2 + 0.85 * k) * (Q₁ * Q₂) + Q₁ ^ 2) +
        b * mh * ((2 + 0.85 * k) * (Q₁ * Q₂) + Q₂ ^ 2) + W))

/-- Part A3: the same without the denominator (term 9). -/
def PartPairFree : Prop := ∀ (Q₁ Q₂ G k mg mh W a b : ℝ) (P g h r : ℝ → ℝ),
  PairData Q₁ Q₂ G k mg mh W P g h r → 0 ≤ a → 0 ≤ b →
  |∫ t in Ioo (-1 : ℝ) 1, √(1 - t ^ 2) * (a * g t * Q₂ ^ 2 + b * h t * Q₁ ^ 2 + r t) * P t| ≤
    Real.pi / 2 * (G * (0.85 * k * (Q₁ * Q₂) * (a * mg + b * mh) + W))

/-! ### D. Dirichlet integrals -/

/-- Part D. Used for half-integer exponents `a, b, c ≥ -1/2` only. -/
def PartDirichlet : Prop := ∀ a b c : ℝ, -1 < a → -1 < b → -1 < c →
  IntegrableOn (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c) feynTri ∧
  ∫ p in feynTri, p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c =
    Real.Gamma (a + 1) * Real.Gamma (b + 1) * Real.Gamma (c + 1) / Real.Gamma (a + b + c + 3)

/-! ### C. The loop functions -/

/-- Bound of the loop functions at small momenta. -/
noncomputable def loopCap : Fin 12 → ℝ :=
  ![0.88, 0.88, 1.52, 1.52, 0.112, 0.112, 0.112, 0.2, 0.2, 0.17, 0.2, 0.2]

/-- Decay constant of the loop functions for `Q₂ < Q₁`. -/
noncomputable def loopDecOne : Fin 12 → ℝ :=
  ![2.6, 2.6, 3.2, 3.2, 1.45, 1.45, 1.45, 2.3, 4.6, 2.6, 2.05, 2.05]

/-- Decay constant of the loop functions for `Q₁ ≤ Q₂`. -/
noncomputable def loopDecTwo : Fin 12 → ℝ :=
  ![2.6, 1.45, 3.6, 4.2, 1.45, 2.3, 2.3, 4.6, 4.6, 2.6, 11.5, 2.05]

/-- The power of the decay. -/
def loopPow : Fin 12 → ℕ := ![1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3]

/-- The Lipschitz factor of the loop functions with respect to `log S`. -/
noncomputable def loopLip : Fin 12 → ℝ := ![2, 2, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3]

/-- `min (F, K / M ^ p)`, `K` depending on which momentum is the larger one. -/
noncomputable def capDecay (F K₁ K₂ : ℝ) (p : ℕ) (Q₁ Q₂ : ℝ) : ℝ :=
  min F ((if Q₁ ≤ Q₂ then K₂ else K₁) / max Q₁ Q₂ ^ p)

/-- The majorant of the loop function `Π_i`. -/
noncomputable def loopMaj (Q₁ Q₂ : ℝ) (i : Fin 12) : ℝ :=
  capDecay (loopCap i) (loopDecOne i) (loopDecTwo i) (loopPow i) Q₁ Q₂

/-- Part C for the term `i`. -/
def PartLoopBound (i : Fin 12) : Prop := ∀ Q₁ Q₂ : ℝ, 0 < Q₁ → 0 < Q₂ →
  (∀ t ∈ Ioo (-1 : ℝ) 1, |loopFun Q₁ Q₂ t i| ≤ loopMaj Q₁ Q₂ i) ∧
  ∀ t ∈ Ioo (0 : ℝ) 1, |loopFun Q₁ Q₂ t i - loopFun Q₁ Q₂ (-t) i| ≤
    4 * loopLip i * (Q₁ * Q₂) * t / max Q₁ Q₂ ^ 2 * loopMaj Q₁ Q₂ i

/-! ### E. The momentum integrals -/

/-- `e/(e + Q²)` at the largest mass `e = 1/40000`; it bounds `1 - shrink Q y` for `y ≤ 1/200`. -/
noncomputable def massCut (Q : ℝ) : ℝ := (1 / 40000) / (1 / 40000 + Q ^ 2)

/-- The momentum weight of a remainder term. -/
noncomputable def momWeight (la lb oa ob Q₁ Q₂ : ℝ) : ℝ :=
  massCut Q₁ * (la * (Q₁ * Q₂) + oa * Q₁ ^ 2) + massCut Q₂ * (lb * (Q₁ * Q₂) + ob * Q₂ ^ 2)

/-- Part E1: the first four terms. -/
def PartMomOne : Prop := ∀ F K₁ K₂ la lb oa ob : ℝ, 0 ≤ F → 0 ≤ K₁ → 0 ≤ K₂ →
  0 ≤ la → 0 ≤ lb → 0 ≤ oa → 0 ≤ ob →
  IntegrableOn (fun q : ℝ × ℝ => momWeight la lb oa ob q.1 q.2 / max q.1 q.2 ^ 2 *
    capDecay F K₁ K₂ 1 q.1 q.2) (Ioi 0 ×ˢ Ioi 0) ∧
  ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), momWeight la lb oa ob q.1 q.2 / max q.1 q.2 ^ 2 *
    capDecay F K₁ K₂ 1 q.1 q.2 ≤
    1 / 40000 * (F * (24 * (la + lb) + 14.3 * (oa + ob)) +
      K₂ * (3.9 * la + 0.28 * lb + 0.55 * (oa + ob)) +
      K₁ * (0.28 * la + 3.9 * lb + 0.55 * (oa + ob)))

/-- Part E2: the other eight terms. -/
def PartMomThree : Prop := ∀ F K₁ K₂ la lb oa ob : ℝ, 0 ≤ F → 0 ≤ K₁ → 0 ≤ K₂ →
  0 ≤ la → 0 ≤ lb → 0 ≤ oa → 0 ≤ ob →
  IntegrableOn (fun q : ℝ × ℝ => momWeight la lb oa ob q.1 q.2 *
    capDecay F K₁ K₂ 3 q.1 q.2) (Ioi 0 ×ˢ Ioi 0) ∧
  ∫ q in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), momWeight la lb oa ob q.1 q.2 *
    capDecay F K₁ K₂ 3 q.1 q.2 ≤
    1 / 40000 * (F * (34 * (la + lb) + 10 * (oa + ob)) +
      K₂ * (2.75 * la + 0.19 * lb + 0.37 * (oa + ob)) +
      K₁ * (0.19 * la + 2.75 * lb + 0.37 * (oa + ob)))

/-! ### B. The numerators -/

/-- Bounds of the odd main coefficients at `(1 - A) Q₂^d`. -/
noncomputable def coefMa : Fin 12 → ℝ := ![0, 6.5, 6, 13, 0, 13, 0, 0, 6, 0, 0, 0]

/-- Bounds of the odd main coefficients at `(1 - B) Q₁^d`. -/
noncomputable def coefMb : Fin 12 → ℝ := ![0, 0, 6, 0, 12, 9.5, 9.5, 13, 6, 0, 25, 0]

/-- Coefficients of the rest at `(1 - A) Q₁ Q₂`. -/
noncomputable def coefLa : Fin 12 → ℝ := ![8, 32, 12, 32, 12, 64, 16, 24, 12, 8, 64, 7]

/-- Coefficients of the rest at `(1 - B) Q₁ Q₂`. -/
noncomputable def coefLb : Fin 12 → ℝ := ![8, 32, 14, 28, 28, 28, 18, 24, 14, 6, 68, 7]

/-- Coefficients of the rest at `(1 - A) Q₁²`. -/
noncomputable def coefOa : Fin 12 → ℝ := ![20, 16, 32, 40, 124, 253, 91, 102, 32, 51, 367, 33]

/-- Coefficients of the rest at `(1 - B) Q₂²`. -/
noncomputable def coefOb : Fin 12 → ℝ := ![24, 64, 56, 120, 90, 439, 81, 58, 48, 49, 373, 44]

/-- Part B for the term `i`: the numerator minus its leading part consists of main terms odd in `t`
and a rest that is small in both momentum regions. -/
def PartCoef (i : Fin 12) : Prop := ∃ g h : ℝ → ℝ → ℝ,
  (∀ A, Measurable (g A)) ∧ (∀ B, Measurable (h B)) ∧
  (∀ A t, g A (-t) = -g A t) ∧ (∀ B t, h B (-t) = -h B t) ∧
  ∀ A B z w t Q₁ Q₂ : ℝ, A ∈ Icc (0 : ℝ) 1 → B ∈ Icc (0 : ℝ) 1 → 0 ≤ z →
    z ^ 2 = (1 - A) * (1 - B) → w ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 → 0 < Q₁ → 0 < Q₂ →
    |g A t| ≤ coefMa i ∧ |h B t| ≤ coefMb i ∧
    |numer A B z w t Q₁ Q₂ i - numer 1 1 0 0 t Q₁ Q₂ i -
        ((1 - A) * g A t * Q₂ ^ (2 * halfDeg i) + (1 - B) * h B t * Q₁ ^ (2 * halfDeg i))| ≤
      max Q₁ Q₂ ^ (2 * halfDeg i - 2) *
        ((1 - A) * (coefLa i * (Q₁ * Q₂) + coefOa i * Q₁ ^ 2) +
          (1 - B) * (coefLb i * (Q₁ * Q₂) + coefOb i * Q₂ ^ 2))

/-- The target of the remainder estimate. -/
def TargetRem : Prop := ∀ y : ℝ, 0 < y → y ≤ 1 / 200 →
  |lblMaster y - lblLead * y ^ 2| ≤ 0.028 * y ^ 2

end QED.TotalProof.Lbl

end

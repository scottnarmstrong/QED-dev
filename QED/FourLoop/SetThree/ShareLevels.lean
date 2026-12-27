/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.PhotonDressed
public import QED.FourLoop.Results.GroupLimitThree
public import QED.ChainProof.SetECtDensModel
import all QED.ChainProof.SetECtMassValue
import Mathlib.Tactic.LinearCombination

/-!
# The shares of group III as functionals of the photon weights: the statement

The electron counterterms of the theory without closed loops are polynomials in one- and two-loop
integrals of the photon regulator (`onShellδ₂_eq`, `onShell_mass_eq`, `ctSplitTotal_charge_eq`,
`ctSplitTotal_mass_eq`). This file defines the same integrals for arbitrary photon weights and the
two bilinear forms `chargeTwo`, `massTwo` that belong to the two-loop constants.

* `LevelOneFormula X D`, `LevelTwoFormula X D`: the formulas for the two shares
  `dressedLineShare X D`. **They are definitions of statements. Nothing in this file proves them.**
  They are proved as `levelOneFormula` in ShareOne.lean, and as `levelTwo_of_long` in
  MetricShare.lean with `longHalf` in LevelLongRest.lean.
* `ctSplitTotal_charge_forms`, `ctSplitTotal_mass_forms`: for two equal photons with the plain
  regulator the forms give the known two-loop constants. This is proved.
-/

@[expose] public section

open Complex MeasureTheory Set
open QED.WickModel QED.OrderNine QED.ThreeLoopE
open QED.ChainProof.SetECtProj QED.ChainProof.SetEFixed
open QED.ChainPilot.KS (Physical onePol)
open QED.FourLoop.Link
open QED.TwoLoop.UnitVPLink (photonD)

namespace QED.FourLoop.SetThree

/-! ### Integrals of the densities against photon weights -/

/-- The integral of a one-loop density against the weight of its photon. -/
noncomputable def oneW (w : ℝ → ℝ) (g : ℝ → ℂ) : ℂ := ∫ a in Ioi (0 : ℝ), (w a : ℂ) * g a

/-- The integral of a two-loop density against the weights of its two photons. -/
noncomputable def twoW (w v : ℝ → ℝ) (g : ℝ → ℝ → ℂ) : ℂ :=
  ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ((w p.1 : ℂ) * v p.2) * g p.1 p.2

/-- The bilinear form of the two-loop constant `d₂`. The densities are not symmetric in the two
photons, so both assignments of the weights occur. -/
noncomputable def chargeTwo (w v : ℝ → ℝ) : ℂ :=
  -(twoW w v (ctF₂ 4) + twoW v w (ctF₂ 4)) + 2 * (oneW w (ctF₁ 4) * oneW v (ctF₁ 4)) +
    (oneW w (ctS₁ 4) * oneW v (ctF₁' 4) + oneW v (ctS₁ 4) * oneW w (ctF₁' 4))

/-- The bilinear form of the two-loop constant `d_m - d₂`. -/
noncomputable def massTwo (w v : ℝ → ℝ) : ℂ :=
  -(twoW w v (ctS₂ 4) + twoW v w (ctS₂ 4)) +
    (oneW w (ctS₁ 4) * oneW v (ctS₁' 4) + oneW v (ctS₁ 4) * oneW w (ctS₁' 4)) +
    (oneW w (ctF₁ 4) * oneW v (ctS₁ 4) + oneW v (ctF₁ 4) * oneW w (ctS₁ 4))

/-! ### The formulas for the shares -/

/-- The factor `e² / (16 π²)` of one loop. -/
noncomputable def loopUnit (X : Params) : ℝ := X.e ^ 2 / (16 * Real.pi ^ 2)

/-- The weight of the regulated photon in units of the electron mass. -/
noncomputable def plainWeight (X : Params) : ℝ → ℝ := ctReg (X.mγ / X.m) (X.Λ / X.m)

/-- The share of the longitudinal part of the photon with one renormalized vacuum polarization. It
is the same for `d₁`, `d₂` and `d_m` at level `1`. -/
noncomputable def longShare (X : Params) : ℝ :=
  loopUnit X * ∫ s in Ioi (0 : ℝ), s * (photonD X.mγ X.Λ s ^ 2 * onePol X s)

/-- **The formula for the level-`1` share.** A statement, proved as `levelOneFormula` in
ShareOne.lean. -/
def LevelOneFormula (X : Params) (D : Ct) : Prop :=
  let s := (dressedLineShare X D).1
  s.1 = s.2.1 ∧
    ((X.e ^ 4 * s.2.1 : ℝ) : ℂ) =
      -(4 * (loopUnit X : ℂ) ^ 2 * oneW (metricWeight X) (ctF₁ 4)) + longShare X ∧
    ((X.e ^ 4 * (s.2.2 - s.2.1) : ℝ) : ℂ) =
      -(4 * (loopUnit X : ℂ) ^ 2 * oneW (metricWeight X) (ctS₁ 4))

/-- **The formula for the level-`2` share.** A statement, proved as `levelTwo_of_long` in
MetricShare.lean with `longHalf` in LevelLongRest.lean. The first term is the two-loop constant with
one plain photon and one photon with the weight `metricWeight X`. The second term comes from the
longitudinal part. -/
def LevelTwoFormula (X : Params) (D : Ct) : Prop :=
  let σ := (dressedLineShare X D).2
  σ.1 = σ.2.1 ∧
    ((X.e ^ 6 * σ.2.1 : ℝ) : ℂ) =
      4 * (loopUnit X : ℂ) ^ 3 * chargeTwo (plainWeight X) (metricWeight X) +
        longShare X * onShellδ₂ X ∧
    ((X.e ^ 6 * (σ.2.2 - σ.2.1) : ℝ) : ℂ) =
      4 * (loopUnit X : ℂ) ^ 3 * massTwo (plainWeight X) (metricWeight X) +
        longShare X * ((onShellδm X : ℂ) - onShellδ₂ X)

/-! ### Two equal photons with the plain regulator -/

section Check

variable {X : Params}

/-- Twice the known two-loop constant `d₂` is the form `chargeTwo` at two plain photons. -/
theorem ctSplitTotal_charge_forms (h : Physical X) (he : X.e ≠ 0) :
    2 * ((X.e ^ 4 * (ctSplitTotal X X.mγ X.Λ).2.1 : ℝ) : ℂ) =
      (loopUnit X : ℂ) ^ 2 * chargeTwo (plainWeight X) (plainWeight X) := by
  rw [(ctSplitTotal_charge_eq he h.hm h.hγ h.hL h.ht).2]
  simp only [chargeTwo, oneW, twoW, plainWeight, loopUnit, regOne, regTwo, photonParams]
  push_cast
  ring

/-- Twice the known two-loop constant `d_m - d₂` is the form `massTwo` at two plain photons. -/
theorem ctSplitTotal_mass_forms (h : Physical X) (he : X.e ≠ 0) :
    2 * ((X.e ^ 4 * ((ctSplitTotal X X.mγ X.Λ).2.2 - (ctSplitTotal X X.mγ X.Λ).2.1) : ℝ) : ℂ) =
      (loopUnit X : ℂ) ^ 2 * massTwo (plainWeight X) (plainWeight X) := by
  rw [(ctSplitTotal_mass_eq he h.hm h.hγ h.hL h.ht).2, onShellδ₂_eq he h.hm h.hγ h.hL]
  simp only [massTwo, oneW, twoW, plainWeight, loopUnit, regOne, regTwo, photonParams]
  push_cast
  ring

/-- The level-`0` constants in the notation of this file. -/
theorem onShell_forms (h : Physical X) (he : X.e ≠ 0) :
    (onShellδ₂ X : ℂ) = -((loopUnit X : ℂ) * oneW (plainWeight X) (ctF₁ 4)) ∧
      (onShellδm X : ℂ) - onShellδ₂ X = -((loopUnit X : ℂ) * oneW (plainWeight X) (ctS₁ 4)) := by
  have h1 := onShellδ₂_eq he h.hm h.hγ h.hL
  have h2 := onShell_mass_eq he h.hm h.hγ h.hL h.ht
  constructor
  · refine h1.trans ?_
    simp only [oneW, plainWeight, loopUnit, regOne, photonParams]
    push_cast
    ring
  · refine h2.trans ?_
    simp only [oneW, plainWeight, loopUnit, regOne, photonParams]
    push_cast
    ring

end Check

end QED.FourLoop.SetThree

end

/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndGroups.lean,
SetCRegBndLadderFrame.lean,
SetCRegBndSelfRadial.lean,
SetCRegBndCornerRadial.lean,
SetCRegBndLadderCt.lean,
SetCRegXApply.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicPauli
public import QED.ChainProof.SetCRegBndCornerRadial
public import QED.ChainProof.SetCRegBndLadderFrame
public import QED.ChainProof.SetCRegBndSelfRadial
public import QED.ChainProof.SetCRegBndGroups
public import QED.ChainProof.SetCRegXApply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The six radial integrals, placements, mirrors and charge subtraction
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink
open QED.ChainProof.SetCUnitM (ladderDressedRadial)
open QED.TwoLoop.UnitXGraph
open QED.Integration.Feynman (simplexPoint simplexSet)

/-- The crossed trace after fixing the spectator squared mass. -/
def crossAt (R : ℝ → ℝ) (μ : ℝ) (z : Fin 5 → ℝ) : ℝ :=
  let U := gXU (z 0) (z 1) (z 2) (z 3) (z 4)
  let K := gXE (z 0) (z 1) (z 2) (z 3) (z 4) + μ * z 3
  let F := z 1 * gPsi1 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) / (2 * U ^ 6)
  let G := z 1 * gPsi2 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) / (2 * U ^ 5)
  (-(F / z 4 ^ 2)) * deriv R (K / z 4) - (G / z 4) * R (K / z 4)

/-- The two crossed placements are stored as equal halves of the swapped pair. -/
def crossHalf (R : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ y in simplexSet 4, crossAt R (a ^ 2) (simplexPoint y) -
    crossAt R (b ^ 2) (simplexPoint y)

def lad (R : ℝ → ℝ) (a b : ℝ) (outer : Bool) : ℝ :=
  ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
    ladderDressedRadial R outer (a ^ 2) Y x z - ladderDressedRadial R outer (b ^ 2) Y x z

def self (R : ℝ → ℝ) (a b : ℝ) (outer : Bool) : ℝ :=
  ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
    selfDressedRadial R outer (a ^ 2) Y x z - selfDressedRadial R outer (b ^ 2) Y x z

def corner (R : ℝ → ℝ) (a b : ℝ) (outer : Bool) : ℝ :=
  ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, ∫ r in Ioi (cornerLower y.1 y.2 x),
    cornerDressedRadial R outer (a ^ 2) y.1 y.2 x r -
      cornerDressedRadial R outer (b ^ 2) y.1 y.2 x r

/-- Finite radial terms, in the placement order used by Set C. The identification
of this functional with the four-loop Wick integrals is a separate obligation. -/
def placements (R : ℝ → ℝ) (a b : ℝ) : Fin 12 → ℝ :=
  ![lad R a b true, lad R a b false, crossHalf R a b, crossHalf R a b,
    corner R a b true, corner R a b false, self R a b true, self R a b false,
    corner R a b false, corner R a b true, self R a b true, self R a b false]

/-- Keep the same normalization as the lower-order reduction. -/
def pack (P : Params) (x : ℝ) : ℂ :=
  Complex.I * ((P.e ^ 6 / (64 * Real.pi ^ 6) * x : ℝ) : ℂ)

theorem unpack {P : Params} (he : P.e ≠ 0) (x : ℝ) :
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * pack P x).re = x := by
  rw [pack, ← mul_assoc, div_mul_cancel₀ _ Complex.I_ne_zero, one_mul, Complex.ofReal_re]
  field_simp [Real.pi_ne_zero, he]

def main3 (P : Params) (i : Fin 12) (p q T : ℝ) : ℂ :=
  let a := p / P.m
  let b := q / P.m
  pack P (placements (line3 1 a b T) a b i)

def vertex3 (P : Params) (p q T : ℝ) : ℂ :=
  let a := p / P.m
  let b := q / P.m
  pack P (ladderDeltaOne 1 a b * ∫ x in (0 : ℝ)..1, reg3 T (a ^ 2) (b ^ 2) x)

/-- Ladder placements with the charge counterterm. -/
noncomputable def ladder3 (P₀ : Params) (mγ Λ T : ℝ) : ℝ :=
  kerNorm P₀ (main3 P₀ 0 mγ Λ T + main3 P₀ 1 mγ Λ T + vertex3 P₀ mγ Λ T)

/-- Crossed placements. -/
noncomputable def crossed3 (P₀ : Params) (mγ Λ T : ℝ) : ℝ :=
  kerNorm P₀ (main3 P₀ 2 mγ Λ T + main3 P₀ 3 mγ Λ T)

/-- Self-energy and corner placements with a dressed outer photon. -/
noncomputable def outside3 (P₀ : Params) (mγ Λ T : ℝ) : ℝ :=
  kerNorm P₀
    (main3 P₀ 4 mγ Λ T + main3 P₀ 6 mγ Λ T + main3 P₀ 9 mγ Λ T + main3 P₀ 10 mγ Λ T)

/-- Self-energy and corner placements with a dressed inner photon. -/
noncomputable def inside3 (P₀ : Params) (mγ Λ T : ℝ) : ℝ :=
  kerNorm P₀
    (main3 P₀ 5 mγ Λ T + main3 P₀ 7 mγ Λ T + main3 P₀ 8 mγ Λ T + main3 P₀ 11 mγ Λ T)


theorem main3_ladder_eq_integral_ladderDressedRadial (P : Params) (he : P.e ≠ 0)
    (_hm : 0 < P.m) (outer : Bool) {p q T : ℝ} (_hp : 0 < p) (_hpq : p < q) (_hT : 0 < T)
    (_hpT : (p / P.m) ^ 2 ≠ T) (_hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if outer then 0 else 1
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P i p q T).re =
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
        ladderDressedRadial R outer (a ^ 2) Y x z -
          ladderDressedRadial R outer (b ^ 2) Y x z := by
  cases outer <;> exact unpack he _

theorem main3_self_eq_integral_selfDressedRadial (P : Params) (he : P.e ≠ 0) (_hm : 0 < P.m)
    (mirror outer : Bool) {p q T : ℝ} (_hp : 0 < p) (_hpq : p < q) (_hT : 0 < T)
    (_hpT : (p / P.m) ^ 2 ≠ T) (_hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 6 else 7) else (if outer then 10 else 11)
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P i p q T).re =
      ∫ Y in Ioo (0 : ℝ) 1, ∫ x in Ioo (0 : ℝ) 1, ∫ z in Ioi (0 : ℝ),
        selfDressedRadial R outer (a ^ 2) Y x z - selfDressedRadial R outer (b ^ 2) Y x z := by
  cases mirror <;> cases outer <;> exact unpack he _

theorem main3_corner_eq_integral_cornerDressedRadial (P : Params) (he : P.e ≠ 0) (_hm : 0 < P.m)
    (mirror outer : Bool) {p q T : ℝ} (_hp : 0 < p) (_hpq : p < q) (_hT : 0 < T)
    (_hpT : (p / P.m) ^ 2 ≠ T) (_hqT : (q / P.m) ^ 2 ≠ T) :
    let i : Fin 12 := if mirror then (if outer then 4 else 5) else (if outer then 9 else 8)
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * main3 P i p q T).re =
      ∫ y in innerTriangle, ∫ x in Ioo (0 : ℝ) 1, ∫ r in Ioi (cornerLower y.1 y.2 x),
        cornerDressedRadial R outer (a ^ 2) y.1 y.2 x r -
          cornerDressedRadial R outer (b ^ 2) y.1 y.2 x r := by
  cases mirror <;> cases outer <;> exact unpack he _

theorem normalized_vertex3_eq_ladderDeltaOne {P : Params} (he : P.e ≠ 0)
    (_hm : 0 < P.m) {mγ Λ T : ℝ} (_hmγ : 0 < mγ) (_hΛ : mγ < Λ) (_hT : 0 < T)
    (_hγT : (mγ / P.m) ^ 2 ≠ T) (_hΛT : (Λ / P.m) ^ 2 ≠ T) :
    64 * π ^ 6 / P.e ^ 6 * ((1 / Complex.I) * vertex3 P mγ Λ T).re =
      ladderDeltaOne 1 (mγ / P.m) (Λ / P.m) *
        ∫ x in (0 : ℝ)..1, reg3 T ((mγ / P.m) ^ 2) ((Λ / P.m) ^ 2) x := by
  exact unpack he _

end
end QED.ChainPilot.Cubic
end

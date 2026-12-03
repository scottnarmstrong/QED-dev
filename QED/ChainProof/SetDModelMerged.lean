/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopSym
public import QED.ThreeLoopD.SetDLiftNumerator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The merged set (d) Schwinger density

The face density for the domination and final assembly packets uses the
completed numerator of `QED/ThreeLoopD/SetDLiftNumerator.lean`. Its derivatives
act on the nine-parameter kernel before restriction to the eight-parameter
face. The loop Gaussian measure is normalized by one factor of π² per loop
at dimension four.
-/

public section

open Complex
open QED.Algebra.IBPCert
open QED.DimReg.ThreeLoop (symU3 symFE3)
open QED.ThreeLoopD.SetDCert (lbl)
open QED.ThreeLoopD.SetDLift (sdMergedNumerator sdParent)

namespace QED.ChainProof.SetDModel

/-- The Schwinger exponential and determinant for the nine-coordinate family. -/
@[expose] noncomputable def sdModelSchwingerKernel (d : ℂ) (z : Fin 9 → ℝ) : ℂ :=
  let monomial := fun e : List ℤ => ∏ i : Fin 9, (z i : ℂ) ^ (e.getD i.val 0).toNat
  let U := LinComb.eval monomial (0 : ℂ) (symU3 lbl)
  let F := LinComb.eval monomial (0 : ℂ) (symFE3 lbl)
  U ^ (-(d / 2)) * exp (-F / U)

/-- Negative partial differentiation with respect to the real coordinate `i`. -/
@[expose] noncomputable def sdModelNegativePartial {N : ℕ} (i : Fin N)
    (f : (Fin N → ℝ) → ℂ) (z : Fin N → ℝ) : ℂ :=
  -deriv (fun t => f (Function.update z i t)) (z i)

/-- The ordered product of negative partial derivatives of the indicated multiplicities. -/
@[expose] noncomputable def sdModelSchwingerDiff (a : Fin 9 → ℕ)
    (f : (Fin 9 → ℝ) → ℂ) : (Fin 9 → ℝ) → ℂ :=
  (List.finRange 9).foldr (fun i g => (sdModelNegativePartial i)^[a i] g) f

/-- The set (d) density consumed by the domination and final assembly packets.
Here `d₀` is the coefficient dimension, and the Gaussian dimension is `d₀ + 10 * λ`. -/
@[expose] noncomputable def sdMergedIntegrand (d₀ regulator : ℂ) (x : Fin 8 → ℝ) : ℂ :=
  let z : Fin 9 → ℝ := Fin.snoc x 0
  let ν := fun i : Fin 8 => (sdParent i.castSucc : ℂ) + 2 * regulator
  (∏ i : Fin 8, (x i : ℂ) ^ (ν i - 1) / Gamma (ν i)) *
    (sdMergedNumerator.map fun t =>
      Poly.eval d₀ t.2 *
        sdModelSchwingerDiff t.1 (sdModelSchwingerKernel (d₀ + 10 * regulator)) z).sum

/-- The Pauli, Wick, trace and loop-measure factors at dimension four. -/
theorem sdModel_wick_normalization :
    ((64 * Real.pi ^ 6 : ℝ) : ℂ) * I ^ 3 *
      (-I / ((2 * Real.pi : ℝ) : ℂ) ^ 12 / 48) *
      ((Real.pi ^ 6 : ℝ) : ℂ) = -1 / 3072 := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi : I ^ 3 = -I := by rw [pow_succ, I_sq, neg_one_mul]
  rw [hi]
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

end QED.ChainProof.SetDModel

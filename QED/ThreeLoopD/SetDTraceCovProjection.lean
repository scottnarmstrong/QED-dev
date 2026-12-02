/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDTraceCovWeight
public import QED.ChainProof.SetDPauliDerivative
import Mathlib.Tactic.Ring

/-!
# Unit-mass normalization of the transverse trace projector

The directional functional reduces to G2 on its canonical axis. Averaging the
same algebraic weight over the three spatial indices implements the transverse
contraction in the rest frame.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Dirac QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.Bridge QED.TwoLoop.UnitLGraph
open QED.ChainProof.SetDPauli

/-- Unit-mass derivative projection on a single spatial basis axis. -/
@[expose] noncomputable def sdTraceDirectionalPauli (u : Fin 4)
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (-1 / 16 : ℂ) * ∑ ρ : Fin 3, Matrix.trace (W u ρ.succ * sdCovRestWeight u ρ.succ)

/-- Unit-mass derivative projection with the transverse trace weight. -/
@[expose] noncomputable def sdTraceTransversePauli
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (1 / 3 : ℂ) * ∑ u : Fin 3, sdTraceDirectionalPauli u.succ W

private theorem unit_rest_lower_add (ρ : Fin 4) :
    Minkowski.lower (restMomentum 1 + restMomentum 1) ρ = if ρ = 0 then -2 else 0 := by
  fin_cases ρ <;> norm_num [Minkowski.lower_eq, restMomentum, Pi.add_apply]

private theorem unit_axis_lower (ρ : Fin 4) :
    Minkowski.lower (![0, 1, 0, 0] : Fin 4 → ℝ) ρ = if ρ = 1 then 1 else 0 := by
  fin_cases ρ <;> norm_num [Minkowski.lower_eq]

private theorem unit_rest_slash :
    slash (restMomentum 1) = -gamma 0 := by
  simp [slash, Minkowski.lower_eq, restMomentum, Fin.sum_univ_four]

private theorem unit_axis_slash : slash (![0, 1, 0, 0] : Fin 4 → ℝ) = gamma 1 := by
  simp [slash, Minkowski.lower_eq, Fin.sum_univ_four]

/-- G2's derivative projection at unit charge and mass is the first
coordinate direction of the rest-frame weight used for the transverse sum. -/
theorem sdTraceDirectionalPauli_one
    (W : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    sdTraceDirectionalPauli 1 W = derivativePauliValue 1 1 W := by
  unfold sdTraceDirectionalPauli derivativePauliValue
  have hN : electronNumerator 1 (restMomentum 1) = sdRestSpinSum := by
    simp [electronNumerator, unit_rest_slash, sdRestSpinSum]
  have hR (ρ : Fin 4) :
      (Minkowski.lower (restMomentum 1 + restMomentum 1) ρ : ℂ) =
        if ρ = 0 then -2 else 0 := by
    by_cases h : ρ = 0 <;> simp [unit_rest_lower_add, h]
  have hU (ρ : Fin 4) : (Minkowski.lower (![0, 1, 0, 0] : Fin 4 → ℝ) ρ : ℂ) =
      if ρ = 1 then 1 else 0 := by
    by_cases h : ρ = 1 <;> simp [unit_axis_lower, h]
  simp only [hN, unit_axis_slash, hR, hU, Complex.ofReal_one, one_mul, one_pow]
  have hW (ρ : Fin 4) :
      ∑ μ : Fin 4, -(if μ = 1 then (1 : ℂ) else 0) • W μ ρ = -W 1 ρ := by
    simp
  simp only [hW, Matrix.neg_mul, Matrix.trace_neg, Finset.sum_neg_distrib]
  have hw (ρ : Fin 4) :
      -(sdRestSpinSum * ((4 : ℂ) • gammaLower ρ +
        (-2 * (if ρ = 0 then (-2 : ℂ) else 0)) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ)) * gamma 1) +
        (-2 * (if ρ = 1 then (1 : ℂ) else 0)) • (sdRestSpinSum * sdRestSpinSum) =
      sdCovRestWeight 1 ρ := by
    by_cases h₀ : ρ = 0 <;> by_cases h₁ : ρ = 1 <;> norm_num [sdCovRestWeight, h₀, h₁]
  simp only [mul_one, Matrix.mul_smul, Matrix.smul_mul, hw]
  rw [Fin.sum_univ_succ (f := fun ρ : Fin 4 => Matrix.trace (W 1 ρ * sdCovRestWeight 1 ρ))]
  simp only [sdCovRestWeight_temporal 1 (by decide), Matrix.mul_zero,
    Matrix.trace_zero, zero_add]
  ring

end QED.ThreeLoopD.SetDTrace

end

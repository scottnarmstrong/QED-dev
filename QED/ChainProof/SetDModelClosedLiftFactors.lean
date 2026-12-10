/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelLiftedOrder
public import QED.ChainProof.SetDPhotonLimFactorBounds
public import QED.Algebra.DiracTrace

/-!
# The four parts of an inserted closed electron denominator

Square completion separates each extra denominator into the mass, centered
quadratic, shift squared and mixed parts. Their reflection parity and bounds
use the same row data as the lifted sector certificate.
-/

public section

open Complex Matrix
open QED.ChainProof.SetDWard QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Algebra.DiracTrace (dotV)

namespace QED.ChainProof.SetDModel

/-- The factor indexed by the same choice as `sdModelClosedLiftOrder`. -/
@[expose] noncomputable def sdModelClosedLiftFactor (o : Bool) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 8) (s : Fin 4) : ℂ :=
  let v := sdWickLine (sdSoftAlpha o i) ℓ
  let τ : ℂ := sdSoftLineShift o z i
  (![1, dotV v v, -(τ ^ 2), 2 * τ * v 0] : Fin 4 → ℂ) s

/-- The centered affine closed denominator is the sum of the four choices. -/
theorem sdModel_sum_closedLiftFactor (o : Bool) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 8) :
    let v := sdWickLine (sdSoftAlpha o i) ℓ
    let τ : ℂ := sdSoftLineShift o z i
    let w := fun μ => v μ - if μ = 0 then τ else 0
    (∑ s, sdModelClosedLiftFactor o z ℓ i s) = dotV w w + 1 := by
  intro v τ w
  simp only [sdModelClosedLiftFactor, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  change 1 + dotV v v + -(τ ^ 2) + 2 * τ * v 0 = dotV w w + 1
  simp [dotV, w, Fin.sum_univ_four, QED.Minkowski.metric]
  ring

/-- Reflection of the centered momentum negates precisely the mixed term. -/
theorem sdModel_closedLiftFactor_reflect (o : Bool) (z : Fin 8 → ℝ)
    (ℓ : Fin 3 → Fin 4 → ℝ) (i : Fin 8) (s : Fin 4) :
    sdModelClosedLiftFactor o z (-ℓ) i s =
      if s = 3 then -sdModelClosedLiftFactor o z ℓ i s else sdModelClosedLiftFactor o z ℓ i s := by
  fin_cases s <;> simp [sdModelClosedLiftFactor, dotV, sd_wickLine_neg]

/-- Covariance and time-shift bounds with the factor powers used in the ray test. -/
theorem sdModel_norm_closedLiftFactor_le (o : Bool) (z : Fin 8 → ℝ)
    (hA : (symanzikMatrix (sdSoftAlpha o) z).PosDef) (ℓ : Fin 3 → Fin 4 → ℝ)
    (i : Fin 8) (s : Fin 4) :
    let H := sdSoftVarianceRoot o z i * Real.sqrt (euclQuad (symanzikMatrix (sdSoftAlpha o) z) ℓ)
    let S := sdSoftShiftAbs o z i
    ‖sdModelClosedLiftFactor o z ℓ i s‖ ≤ 4 * (![1, H ^ 2, S ^ 2, H * S] : Fin 4 → ℝ) s := by
  intro H S
  let v := sdWickLine (sdSoftAlpha o i) ℓ
  have hH : 0 ≤ H := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hS : ‖(sdSoftLineShift o z i : ℂ)‖ = S := by
    rw [norm_real, Real.norm_eq_abs, show S = sdSoftShiftAbs o z i from rfl,
      sd_softShiftAbs_eq o z hA.det_pos]
  have hv (μ : Fin 4) : ‖v μ‖ ≤ H := by
    change _ ≤ sdSoftVarianceRoot o z i * _
    rw [sd_softVarianceRoot_eq o z hA i]
    exact sd_norm_wickLine_le hA (sdSoftAlpha o i) ℓ μ
  have hquad : ‖dotV v v‖ ≤ 4 * H ^ 2 := by
    have hdiag : dotV v v = ∑ μ, (QED.Minkowski.metric μ μ : ℂ) * v μ * v μ := by
      unfold dotV
      refine Finset.sum_congr rfl fun μ _ => ?_
      refine Finset.sum_eq_single μ (fun ν _ hν => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      simp [QED.Minkowski.metric, hν.symm]
    rw [hdiag]
    refine (norm_sum_le _ _).trans ?_
    have hη (μ : Fin 4) : ‖(QED.Minkowski.metric μ μ : ℂ)‖ = 1 := by
      fin_cases μ <;> norm_num [QED.Minkowski.metric]
    simp only [norm_mul, hη, one_mul, ← pow_two]
    calc
      _ ≤ ∑ _ : Fin 4, H ^ 2 :=
        Finset.sum_le_sum fun μ _ => pow_le_pow_left₀ (norm_nonneg _) (hv μ) _
      _ = _ := by simp
  fin_cases s
  · norm_num [sdModelClosedLiftFactor]
  · exact hquad
  · change ‖-((sdSoftLineShift o z i : ℂ) ^ 2)‖ ≤ 4 * S ^ 2
    rw [norm_neg, norm_pow, hS]
    nlinarith only [sq_nonneg S]
  · change ‖2 * (sdSoftLineShift o z i : ℂ) * v 0‖ ≤ 4 * (H * S)
    rw [norm_mul, norm_mul, norm_ofNat, hS]
    have hS₀ : 0 ≤ S := hS ▸ norm_nonneg _
    calc
      _ ≤ (2 * S) * H := mul_le_mul_of_nonneg_left (hv 0) (by positivity)
      _ = 2 * (H * S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hH hS₀)

end QED.ChainProof.SetDModel

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamRows
public import QED.TwoLoop.PauliZero
import QED.ChainProof.SetDWardParamGap
import QED.Integration.LoopParamEnergy

/-! # The on-shell remainder at zero photon masses -/

public section

open MeasureTheory Matrix
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDWard

/-- A trial loop energy gives the mass residual plus the one-dimensional
square-completion contribution in any fixed loop direction. -/
theorem sd_remainder_ge_direction {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M z : Fin (n + 1) → ℝ) (hz : ∀ i, 0 ≤ z i) (hs : ∑ i, z i = 1)
    (hu : symanzikU a z ≠ 0) (d : Fin L → ℝ)
    (hd : 0 < ∑ i, z i * (∑ k, a i k * d k) ^ 2) :
    (∑ i, z i * (M i ^ 2 - p i 0 ^ 2)) +
      (∑ i, z i * (p i 0 * ∑ k, a i k * d k)) ^ 2 /
        (∑ i, z i * (∑ k, a i k * d k) ^ 2) ≤ symanzikV a p M z := by
  let c i := ∑ k, a i k * d k
  let A := ∑ i, z i * c i ^ 2
  let B := ∑ i, z i * (p i 0 * c i)
  let t := -B / A
  have he (i : Fin (n + 1)) :
      (∑ k, a i k * (t * d k)) = t * c i := by
    simp only [c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hh := sd_symanzikV_ge_trialEnergy a p M z hz hs hu (fun k => t * d k)
  simp_rw [he] at hh
  have hterm (i : Fin (n + 1)) :
      z i * (M i ^ 2 - (t * c i + p i 0) ^ 2) =
        z i * (M i ^ 2 - p i 0 ^ 2) - (2 * t) * (z i * (p i 0 * c i)) -
          t ^ 2 * (z i * c i ^ 2) := by ring
  simp_rw [hterm] at hh
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  change (∑ i, z i * (M i ^ 2 - p i 0 ^ 2)) - (2 * t) * B - t ^ 2 * A ≤ _ at hh
  have hA : 0 < A := hd
  have heq : -(2 * t) * B - t ^ 2 * A = B ^ 2 / A := by
    dsimp only [t]
    field_simp [hA.ne']
    ring
  change (∑ i, z i * (M i ^ 2 - p i 0 ^ 2)) + B ^ 2 / A ≤ _
  linarith only [hh, heq]

private theorem sd_zero_photon_gap {L n : ℕ} (a : Fin (n + 1) → Fin L → ℝ)
    (p : Fin (n + 1) → Fin 4 → ℝ) (M : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (hM : ∀ i, p i 0 ^ 2 ≤ M i ^ 2) (hj : p j 0 ^ 2 < M j ^ 2)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ k, a i k * y k = 0) → y = 0)
    (hn : 0 < n) :
    ∀ᵐ x ∂(volume.restrict (simplexSet n)), 0 < symanzikV a p M (simplexPoint x) := by
  have hne : ∀ᵐ x ∂(volume.restrict (simplexSet n)), ∀ i, simplexPoint x i ≠ 0 :=
    ae_mono Measure.restrict_le_self (QED.Integration.TwoLoop.ae_simplexPoint_ne_zero hn)
  filter_upwards [hne, ae_posDef_loopParam a hspan] with x hx hA
  obtain ⟨hz, hsum⟩ := simplexPoint_mem_stdSimplex hA.1
  have ht := sd_symanzikV_ge_trialEnergy a p M (simplexPoint x) hz hsum hA.2.det_pos.ne'
    (fun _ => 0)
  simp only [mul_zero, Finset.sum_const_zero, zero_add] at ht
  have hpos : 0 < simplexPoint x j := lt_of_le_of_ne (hz j) (hx j).symm
  exact lt_of_lt_of_le (Finset.sum_pos' (fun i _ => mul_nonneg (hz i) (sub_nonneg.mpr (hM i)))
    ⟨j, Finset.mem_univ _, mul_pos hpos (sub_pos.mpr hj)⟩) ht

/-- The soft-vertex remainder is almost everywhere positive at zero photon masses. -/
theorem sd_zero_photon_remainder_ae (o : Bool) (g : Fin 3)
    {m M : ℝ} (hM : 0 < M) :
    ∀ᵐ x ∂(volume.restrict (simplexSet 8)),
      0 < symanzikV (sdParamAlpha o g) (sdParamOffsets g (restMomentum m) 0)
        (sdParamMasses 0 m M) (simplexPoint x) := by
  refine sd_zero_photon_gap _ _ _ (5 : Fin 9) ?_ ?_ (sd_paramAlpha_span o g) (by decide)
  · intro i
    fin_cases i <;>
      simp [sdParamOffsets, sdParamMasses, restMomentum, Fin.addCases, Fin.isValue] <;> positivity
  · simp [sdParamOffsets, sdParamMasses, Fin.addCases, Fin.isValue, pow_pos hM]

/-- Positivity of the soft-vertex remainder also holds for a repeated closed line. -/
theorem sd_zero_photon_repeat_remainder_ae (o : Bool) (g : Fin 3) (j : Fin 4)
    {m M : ℝ} (hM : 0 < M) :
    ∀ᵐ x ∂(volume.restrict (simplexSet 9)),
      0 < symanzikV (sdParamRepeat (sdParamAlpha o g) j)
        (sdParamRepeat (sdParamOffsets g (restMomentum m) 0) j)
        (sdParamRepeat (sdParamMasses 0 m M) j) (simplexPoint x) := by
  have hbase (i : Fin 9) :
      sdParamOffsets g (restMomentum m) 0 i 0 ^ 2 ≤ sdParamMasses 0 m M i ^ 2 := by
    fin_cases i <;>
      simp [sdParamOffsets, sdParamMasses, restMomentum, Fin.addCases, Fin.isValue] <;> positivity
  refine sd_zero_photon_gap _ _ _ ((5 : Fin 9).castSucc) ?_ ?_ ?_ (by decide)
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [sdParamRepeat, Fin.snoc_last] using hbase (j.natAdd 5)
    | cast i => simpa only [sdParamRepeat, Fin.snoc_castSucc] using hbase i
  · rw [sdParamRepeat, sdParamRepeat, Fin.snoc_castSucc, Fin.snoc_castSucc]
    simp [sdParamOffsets, sdParamMasses, Fin.addCases, Fin.isValue, pow_pos hM]
  · intro y hy
    refine sd_paramAlpha_span o g y fun i => ?_
    simpa only [sdParamRepeat, Fin.snoc_castSucc] using hy i.castSucc

end QED.ChainProof.SetDWard

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimSlice
import Mathlib.Order.Filter.AtTopBot.Field

/-! # The joint photon limit for individual mass assignments -/

public section

open MeasureTheory Filter Set
open scoped Topology
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetDWard

/-- Assign the light or heavy regulator to marked lines and leave the other masses fixed. -/
@[expose] def sdPhotonAssignment {n : ℕ} (M₀ : Fin (n + 1) → ℝ)
    (s : Fin (n + 1) → Option Bool) (r : ℝ × ℝ) (i : Fin (n + 1)) : ℝ :=
  match s i with
  | none => M₀ i
  | some false => r.1
  | some true => r.2

private theorem sd_assignment_sq_ge {n : ℕ} (M₀ : Fin (n + 1) → ℝ)
    (s : Fin (n + 1) → Option Bool) (h₀ : ∀ i, s i ≠ none → M₀ i = 0)
    (r : ℝ × ℝ) (i : Fin (n + 1)) : M₀ i ^ 2 ≤ sdPhotonAssignment M₀ s r i ^ 2 := by
  cases hs : s i with
  | none => simp only [sdPhotonAssignment, hs, le_refl]
  | some b =>
    have hi : s i ≠ none := hs ▸ Option.some_ne_none b
    rw [h₀ i hi, zero_pow (by decide)]
    exact sq_nonneg _

private theorem sd_assignment_tendsto_massless {n : ℕ} (M₀ : Fin (n + 1) → ℝ)
    (s : Fin (n + 1) → Option Bool) (h₀ : ∀ i, s i ≠ none → M₀ i = 0)
    (h : ∀ i, s i ≠ some true) (i : Fin (n + 1)) :
    Tendsto (fun r : ℝ × ℝ => sdPhotonAssignment M₀ s r i)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (M₀ i)) := by
  cases hs : s i with
  | none => simpa only [sdPhotonAssignment, hs] using tendsto_const_nhds
  | some b =>
    cases b
    · have hfst : Tendsto (fun r : ℝ × ℝ => r.1) (𝓝[>] 0 ×ˢ atTop) (𝓝[>] 0) :=
        tendsto_fst
      simpa only [sdPhotonAssignment, hs, h₀ i (by simp [hs])] using
        hfst.mono_right nhdsWithin_le_nhds
    · exact (h i hs).elim

private theorem sd_assignment_mass_atTop {L n : ℕ}
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ : Fin (n + 1) → ℝ) (s : Fin (n + 1) → Option Bool)
    (h₀ : ∀ i, s i ≠ none → M₀ i = 0) {j : Fin (n + 1)} (hj : s j = some true)
    (x : Fin n → ℝ) (hx : x ∈ simplexSet n) (hpos : 0 < simplexPoint x j) :
    Tendsto (fun r : ℝ × ℝ => symanzikV a p (sdPhotonAssignment M₀ s r) (simplexPoint x))
      (𝓝[>] 0 ×ˢ atTop) atTop := by
  have hsnd : Tendsto (fun r : ℝ × ℝ => r.2) (𝓝[>] 0 ×ˢ atTop) atTop := tendsto_snd
  have hpow : Tendsto (fun z : ℝ => simplexPoint x j * z ^ 2) atTop atTop :=
    tendsto_const_mul_pow_atTop (by decide) hpos
  refine tendsto_atTop_mono (fun r => ?_)
    (tendsto_atTop_add_const_left _ (symanzikV a p M₀ (simplexPoint x)) (hpow.comp hsnd))
  change symanzikV a p M₀ (simplexPoint x) + simplexPoint x j * r.2 ^ 2 ≤ _
  rw [sd_symanzikV_mass_add a p M₀ (sdPhotonAssignment M₀ s r)]
  apply add_le_add_right
  have he : simplexPoint x j * r.2 ^ 2 = simplexPoint x j *
      (sdPhotonAssignment M₀ s r j ^ 2 - M₀ j ^ 2) := by
    have hz := h₀ j (by simp [hj])
    simp [sdPhotonAssignment, hj, hz]
  rw [he]
  exact Finset.single_le_sum (f := fun i =>
    simplexPoint x i * (sdPhotonAssignment M₀ s r i ^ 2 - M₀ i ^ 2))
    (fun i _ => mul_nonneg ((simplexPoint_mem_stdSimplex hx).1 i)
      (sub_nonneg.mpr (sd_assignment_sq_ge M₀ s h₀ r i))) (Finset.mem_univ j)

/-- An all-light assignment tends to the value with its marked lines massless.
An assignment with any heavy line tends to zero. -/
theorem sd_tendsto_pvL_photonAssignment {L n : ℕ} (hn : 0 < n)
    (a : Fin (n + 1) → Fin L → ℝ) (p : Fin (n + 1) → Fin 4 → ℝ)
    (M₀ : Fin (n + 1) → ℝ) (s : Fin (n + 1) → Option Bool)
    (P : MvPolynomial (Fin L × Fin 4) ℂ)
    (h₀ : ∀ i, s i ≠ none → M₀ i = 0)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ k, a i k * y k = 0) → y = 0)
    (hV : ∀ᵐ x ∂(volume.restrict (simplexSet n)), 0 < symanzikV a p M₀ (simplexPoint x))
    (hdeg : P.totalDegree + 4 * L < 2 * (n + 1))
    (hInt : Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      sdEvenWickKernel a p M₀ P z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume)) :
    Tendsto (fun r : ℝ × ℝ => pvL a p (sdPhotonAssignment M₀ s r) P) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (if ∃ i, s i = some true then 0 else pvL a p M₀ P)) := by
  have hm : ∀ᶠ r in (𝓝[>] (0 : ℝ) ×ˢ atTop), ∀ i,
      M₀ i ^ 2 ≤ sdPhotonAssignment M₀ s r i ^ 2 :=
    Eventually.of_forall (sd_assignment_sq_ge M₀ s h₀)
  by_cases hs : ∃ i, s i = some true
  · rw [ite_eq_left hs]
    obtain ⟨j, hj⟩ := hs
    refine sd_tendsto_pvL_mass_atTop _ a p M₀ _ P hspan hV hdeg hInt hm ?_
    have hne : ∀ᵐ x ∂(volume.restrict (simplexSet n)), ∀ i, simplexPoint x i ≠ 0 :=
      ae_mono Measure.restrict_le_self (QED.Integration.TwoLoop.ae_simplexPoint_ne_zero hn)
    filter_upwards [hne, ae_restrict_mem (QED.Integration.Feynman.measurableSet_simplexSet n)]
      with x hx hS
    exact sd_assignment_mass_atTop a p M₀ s h₀ hj x hS
      (lt_of_le_of_ne ((simplexPoint_mem_stdSimplex hS).1 j) (hx j).symm)
  · rw [ite_eq_right hs]
    exact sd_tendsto_pvL_mass_nhds _ a p M₀ _ P hspan hV hdeg hInt hm
      (sd_assignment_tendsto_massless M₀ s h₀ (fun i hi => hs ⟨i, hi⟩))

end QED.ChainProof.SetDWard

end

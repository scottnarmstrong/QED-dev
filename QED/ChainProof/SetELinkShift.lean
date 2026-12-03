/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import QED.Integration.LoopParamAlgebra
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds on the shifts for the set (e) parametric integrals

The normal equations for real least squares with a fixed set of spanning rows and fixed data
bound the solution uniformly over all positive row weights. This allows Feynman parameters to
approach the boundary while keeping the shifts in the line numerators bounded.
-/

public section

open Filter
open scoped Topology

namespace QED.ChainProof.SetELink

/-- Solutions of the weighted normal equations are bounded uniformly in the positive weights. -/
private theorem exists_norm_le_weightedNormalSolution {ι : Type*} [Fintype ι] {L : ℕ}
    (a : ι → (Fin L → ℝ) →L[ℝ] ℝ) (b : ι → ℝ)
    (hspan : ∀ u, (∀ i, a i u = 0) → u = 0) :
    ∃ B : ℝ, ∀ (z : ι → ℝ) (y : Fin L → ℝ), (∀ i, 0 < z i) →
      (∀ u, ∑ i, z i * (a i y - b i) * a i u = 0) → ‖y‖ ≤ B := by
  classical
  by_contra! h
  choose z y hz heq hy using fun n : ℕ => h ((n : ℝ) + 1)
  have hypos (n : ℕ) : 0 < ‖y n‖ := (by positivity : 0 < (n : ℝ) + 1).trans (hy n)
  let v (n : ℕ) : Fin L → ℝ := ‖y n‖⁻¹ • y n
  have hv (n : ℕ) : ‖v n‖ = 1 := by
    simp [v, norm_smul, (hypos n).ne']
  have hv' (n : ℕ) : v n ∈ Metric.sphere (0 : Fin L → ℝ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hv n
  obtain ⟨u, hu, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin L → ℝ) 1).tendsto_subseq hv'
  have hu' : u ≠ 0 := by
    intro hzero
    simp [hzero] at hu
  have hnorm : Tendsto (fun n => ‖y (φ n)‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_atTop_add_const_right atTop (1 : ℝ)
      tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop)
    exact Eventually.of_forall fun n => (hy (φ n)).le
  have hi (i : ι) : Tendsto (fun n => (a i (v (φ n)) - b i * ‖y (φ n)‖⁻¹) * a i u)
      atTop (𝓝 (a i u * a i u)) := by
    have ha := ((a i).continuous.tendsto u).comp hlim
    have hb := tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnorm) (b := 0) (a := b i)
    simpa [Function.comp_def] using (ha.sub hb).mul_const (a i u)
  have hs (i : ι) (hne : a i u ≠ 0) :
      ∀ᶠ n in atTop, 0 < (a i (y (φ n)) - b i) * a i u := by
    have hlimpos : 0 < a i u * a i u := mul_self_pos.mpr hne
    filter_upwards [(hi i).eventually (eventually_gt_nhds hlimpos)] with n hn
    have ht : (a i (v (φ n)) - b i * ‖y (φ n)‖⁻¹) * a i u =
        ((a i (y (φ n)) - b i) * a i u) * ‖y (φ n)‖⁻¹ := by
      simp only [v, map_smul, smul_eq_mul]
      ring
    rw [ht] at hn
    exact pos_of_mul_pos_left hn (inv_nonneg.mpr (hypos _).le)
  have hnonneg : ∀ᶠ n in atTop, ∀ i, 0 ≤ z (φ n) i * (a i (y (φ n)) - b i) * a i u := by
    refine eventually_all.mpr fun i => ?_
    by_cases hzero : a i u = 0
    · simp [hzero]
    · filter_upwards [hs i hzero] with n hn
      rw [mul_assoc]
      exact mul_nonneg (hz _ _).le hn.le
  obtain ⟨i, hi⟩ : ∃ i, a i u ≠ 0 := by
    by_contra! hall
    exact hu' (hspan u hall)
  have hcontr : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hnonneg, hs i hi] with n hn hip
    have hpos : 0 < z (φ n) i * (a i (y (φ n)) - b i) * a i u := by
      rw [mul_assoc]
      exact mul_pos (hz _ _) hip
    have hle := Finset.single_le_sum (f := fun j => z (φ n) j * (a j (y (φ n)) - b j) * a j u)
      (fun j _ => hn j) (Finset.mem_univ i)
    exact (hpos.trans_le hle).ne' (heq (φ n) u)
  exact (atTop_neBot (α := ℕ)).ne (eventually_false_iff_eq_bot.mp hcontr)

open Matrix QED.Integration.LoopParam

private def setERow {L m : ℕ} (a : Fin (m + 1) → Fin L → ℝ) (i : Fin (m + 1)) :
    (Fin L → ℝ) →L[ℝ] ℝ :=
  ∑ s, a i s • ContinuousLinearMap.proj s

private theorem setERow_apply {L m : ℕ} (a : Fin (m + 1) → Fin L → ℝ)
    (i : Fin (m + 1)) (v : Fin L → ℝ) : setERow a i v = ∑ s, a i s * v s := by
  simp [setERow]

/-- Every square-completion shift stays bounded as the positive simplex weights vary. -/
theorem exists_norm_le_paramShift_setE {L m : ℕ} (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → ℝ) (hspan : ∀ u : Fin L → ℝ, (∀ i, ∑ s, a i s * u s = 0) → u = 0) :
    ∃ B : ℝ, ∀ z : Fin (m + 1) → ℝ, (∀ i, 0 < z i) →
      ‖(symanzikMatrix a z)⁻¹ *ᵥ coefVec a z p‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_norm_le_weightedNormalSolution (setERow a) p
    (by simpa only [setERow_apply] using hspan)
  refine ⟨B, fun z hz => hB z _ hz ?_⟩
  let A := symanzikMatrix a z
  let y := A⁻¹ *ᵥ coefVec a z p
  have hdet : A.det ≠ 0 := (posDef_symanzikMatrix a hz hspan).det_pos.ne'
  have heq : A *ᵥ y = coefVec a z p := by
    rw [show y = A⁻¹ *ᵥ coefVec a z p from rfl, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  intro u
  change ∑ i, z i * (setERow a i y - p i) * setERow a i u = 0
  simp only [setERow_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s _
  have hs : ∑ i, z i * (∑ t, a i t * y t) * a i s = ∑ i, z i * a i s * p i := by
    have hs' := congrFun heq s
    simp only [A, symanzikMatrix, mulVec, dotProduct, of_apply, coefVec,
      Finset.sum_mul] at hs'
    rw [Finset.sum_comm] at hs'
    rw [← hs']
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  calc
    _ = ((∑ i, z i * (∑ t, a i t * y t) * a i s) -
        (∑ i, z i * a i s * p i)) * u s := by
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hs, sub_self, zero_mul]

end QED.ChainProof.SetELink

end

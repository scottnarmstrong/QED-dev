/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted the elementary photon estimate and continuity argument from
QED/Chain/ChainBOuter.lean and QED/ChainProof/HCValueChain.lean.
-/
module

public import QED.FourLoop.SetOne.ChainOuter
public import QED.ChainProof.HCValueEnum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar kernels for every finite bubble-chain word

The letter 0 denotes a bubble and each of 1 and 2 denotes a separate photon
counterterm pairing. Each pairing has weight -δ₃/2, after transverse reduction.
This file concerns the scalar kernels. In particular the raw matrix-integral
reduction to those kernels is not one of the hypotheses of these theorems.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real
open QED.WickModel (Params vacuumPolarizationLoop)
open QED.ChainProof QED.ChainProof.HCValue QED.Chain.ChainB
open QED.TwoLoop.UnitVPLink QED.TwoLoop.VPHalf QED.TwoLoop.VPUnit

namespace QED.ChainPilot.Kernels

variable {n : ℕ} {P : Params}

noncomputable def piece (P : Params) (j : Fin 3) (s : ℝ) :=
  (if j = 0 then piSpec P s else -P.δ₃ / 2) * (s * photonD P.mγ P.Λ s)

noncomputable def kernel (P : Params) (w : Fin n → Fin 3) (s : ℝ) :=
  (∏ i, piece P (w i) s) * photonD P.mγ P.Λ s

noncomputable def combined (P : Params) (n : ℕ) (s : ℝ) :=
  (vacuumPolarizationLoop P s - P.δ₃) ^ n * s ^ n * photonD P.mγ P.Λ s ^ (n+1)

theorem piece_eq (hA : ChainAdmissible P) (j : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    piece P j s = (if j = 0 then vacuumPolarizationLoop P s else -P.δ₃ / 2) *
      (s * photonD P.mγ P.Λ s) := by
  rw [vacuumPolarizationLoop_eq_piSpec (mass_ne_zero_of_admissible hA) hs]
  rfl

/-- The factor 1/2 appears once per D letter. All 3^n words are included. -/
theorem sum_kernel (hA : ChainAdmissible P) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ w : Fin n → Fin 3, kernel P w s = combined P n s := by
  have hsum : ∑ j : Fin 3, piece P j s =
      (vacuumPolarizationLoop P s - P.δ₃) * (s * photonD P.mγ P.Λ s) := by
    rw [Fin.sum_univ_three]
    simp only [fun j => piece_eq hA j hs]
    norm_num
    ring
  unfold kernel combined
  rw [← Finset.sum_mul, ← Fintype.sum_pow (fun j => piece P j s), hsum, mul_pow, mul_pow, pow_succ]
  ring

noncomputable def slope (P : Params) := |P.e ^ 2 / (4 * π ^ 2)| * specConst P

noncomputable def cap (P : Params) :=
  |vacuumPolarizationLoop P 0| + |P.δ₃| / 2 + slope P * P.Λ ^ 2

theorem piece_bound (hA : ChainAdmissible P) (j : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    |piece P j s| ≤ cap P := by
  have hmγ := hA.hmγ
  have hΛ := hA.hΛ
  have hD : s ^ 2 * photonD P.mγ P.Λ s ≤ P.Λ ^ 2 := by
    have e : photonD P.mγ P.Λ s =
        (P.Λ ^ 2 - P.mγ ^ 2) / ((s + P.mγ ^ 2) * (s + P.Λ ^ 2)) := by
      unfold photonD
      field_simp
      ring
    rw [e, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hs (sq_nonneg P.Λ)) (sq_nonneg P.Λ),
      mul_nonneg (mul_nonneg hs (sq_nonneg P.mγ)) (sq_nonneg P.Λ),
      mul_nonneg (sq_nonneg P.mγ) (mul_nonneg (sq_nonneg P.Λ) (sq_nonneg P.Λ)),
      mul_nonneg (sq_nonneg s) (sq_nonneg P.mγ)]
  obtain ⟨d0,d1⟩ := photonD_bounds hmγ hA.hmγΛ.le hs
  have hB : 0 ≤ slope P := mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun f _ => div_nonneg (abs_nonneg _) (by positivity))
  have hu : |if j = 0 then piSpec P s else -P.δ₃ / 2| ≤
      |vacuumPolarizationLoop P 0| + |P.δ₃| / 2 + slope P * s := by
    split
    · have h := abs_piSpec_le (mass_ne_zero_of_admissible hA) hs
      unfold slope
      linarith [abs_nonneg P.δ₃]
    · rw [abs_div, abs_neg, abs_two]
      linarith [abs_nonneg (vacuumPolarizationLoop P 0), mul_nonneg hB hs]
  rw [piece,abs_mul,abs_of_nonneg d0]
  refine (mul_le_mul_of_nonneg_right hu d0).trans ?_
  unfold cap
  linarith [mul_le_mul_of_nonneg_left d1 (show 0 ≤ |vacuumPolarizationLoop P 0| +
      |P.δ₃| / 2 by positivity), mul_le_mul_of_nonneg_left hD hB]

theorem kernel_bound (hA : ChainAdmissible P) (w : Fin n → Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    |kernel P w s| ≤ cap P ^ n * (1 / P.mγ ^ 2) := by
  have hmγ := hA.hmγ
  have hΛ := hA.hΛ
  have hD := photonD_nonneg hmγ hA.hmγΛ.le hs
  have hle : photonD P.mγ P.Λ s ≤ 1 / P.mγ ^ 2 := by
    unfold photonD
    refine (sub_le_self _ (by positivity)).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left hs)
  have hc : 0 ≤ cap P := (abs_nonneg _).trans (piece_bound hA 0 hs)
  rw [kernel, abs_mul, Finset.abs_prod, abs_of_nonneg hD]
  refine mul_le_mul ?_ hle hD (pow_nonneg hc n)
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => abs_nonneg (piece P (w i) s)) (fun i _ => piece_bound hA (w i) hs))

theorem measurable_kernel (P : Params) (w : Fin n → Fin 3) : Measurable (kernel P w) := by
  have hd := measurable_photonD P.mγ P.Λ
  unfold kernel
  refine (Finset.measurable_prod _ fun i _ => ?_).mul hd
  unfold piece
  by_cases hi : w i = 0
  · simp only [ite_eq_left hi]
    exact (measurable_piSpec P).mul (measurable_id.mul hd)
  · simp only [ite_eq_right hi]
    exact measurable_const.mul (measurable_id.mul hd)

theorem continuous_kernel (hA : ChainAdmissible P) (w : Fin n → Fin 3) :
    ContinuousOn (kernel P w) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hmass := mass_ne_zero_of_admissible hA
  have hJ : ∀ f, ContinuousAt (specJ (P.mass f)) t := fun f =>
    (continuousOn_specJ (hmass f)).continuousAt (Ioi_mem_nhds ht')
  have hS : ContinuousAt (fun s => ∑ f, P.loopCoeff f * specJ (P.mass f) s) t := by
    simp only [Fin.sum_univ_three]
    exact ((continuousAt_const.mul (hJ 0)).add (continuousAt_const.mul (hJ 1))).add
      (continuousAt_const.mul (hJ 2))
  have hP : ContinuousAt (piSpec P) t :=
    continuousAt_const.add (continuousAt_const.mul hS)
  have hD : ContinuousAt (photonD P.mγ P.Λ) t := by
    unfold photonD
    have h1 : t + P.mγ ^ 2 ≠ 0 := by positivity
    have h2 : t + P.Λ ^ 2 ≠ 0 := by positivity
    exact (continuousAt_const.div (continuousAt_id.add continuousAt_const) h1).sub
      (continuousAt_const.div (continuousAt_id.add continuousAt_const) h2)
  refine ContinuousAt.continuousWithinAt ?_
  unfold kernel
  have hp (i : Fin n) : ContinuousAt (piece P (w i)) t := by
    unfold piece
    by_cases hi : w i = 0
    · simp only [ite_eq_left hi]
      exact hP.mul (continuousAt_id.mul hD)
    · simp only [ite_eq_right hi]
      exact continuousAt_const.mul (continuousAt_id.mul hD)
  have hh : ContinuousAt (fun x => ∏ i, piece P (w i) x) t :=
    tendsto_finsetProd _ fun i _ => hp i
  exact hh.mul hD

theorem kernel_integrable (hA : ChainAdmissible P) (w : Fin n → Fin 3)
    {Q : ℝ} (hQ : 0 ≤ Q) : IntegrableAt P.m Q (kernel P w) := by
  have hK : Measurable (fun z : ℝ × ℝ => vpK P.m Q z) := by
    unfold vpK QED.TwoLoop.VPUnitNested.kC
    fun_prop
  exact integrableAt_of_bound hQ ((measurable_kernel P w).comp hK).aestronglyMeasurable
    fun _ ht => kernel_bound hA w ht

theorem kernel_tendsto (hA : ChainAdmissible P) (w : Fin n → Fin 3) :
    Tendsto (fun Q => outerAt P.m Q (kernel P w)) (𝓝[>] 0)
      (𝓝 (outerAt P.m 0 (kernel P w))) :=
  tendsto_outerAt hA.hm (measurable_kernel P w) (continuous_kernel hA w)
    fun _ ht => kernel_bound hA w ht

theorem sum_outer (hA : ChainAdmissible P) (n : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    ∑ w : Fin n → Fin 3, outerAt P.m Q (kernel P w) = outerAt P.m Q (combined P n) := by
  rw [← outerAt_sum Finset.univ (R := kernel P) (fun w _ => kernel_integrable hA w hQ)]
  exact outerAt_congr hQ (fun _ ht => sum_kernel hA n ht)

end QED.ChainPilot.Kernels

end

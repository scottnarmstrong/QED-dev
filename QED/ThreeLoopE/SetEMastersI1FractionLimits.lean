/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionPaths
import Mathlib.Topology.Algebra.Order.Field

/-!
# Endpoint parameters of the adjacent-fraction interval

The small second pair size and the reciprocals of the large pair sizes
approach zero from above. Their quotients are regular at the respective
ends of the physical interval.
-/

public section

open Set Filter Topology

namespace QED.ThreeLoopE

private theorem i1FractionNumerator_threshold {p q z : ℝ} (h : p+z*q ≠ 0) (A : ℝ) :
    A*p-z*(1-A)*q = (p+z*q)*(A-i1AdjacentRatioThreshold p q z) := by
  unfold i1AdjacentRatioThreshold
  field_simp [h]
  ring

/-- The scale obtained from an interior fraction of a physical ratio is positive. -/
theorem i1FractionScale_positive {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z A : ℝ} (hz : 0 < z) (hA : A ∈ i1AdjacentFractionInterval (v 0) (v 1) z) :
    0 < i1FractionScale v z A := by
  obtain ⟨hw,hi⟩ := i1AdjacentFractionInterval_mem hv hz hA
  have ha : A ∈ Ioo (0 : ℝ) 1 := hw 0
  let p := v 0
  let q := v 1
  have hp := hv 0
  have hq := hv 1
  have hP : 0 < p+z*q := add_pos hp.1 (mul_pos hz hq.1)
  have hW : 0 < A*(1-A) := mul_pos ha.1 (sub_pos.mpr ha.2)
  change 0 < (A*p-z*(1-A)*q)/(A*(1-A)*i1RatioDenominator p q z)
  rw [i1FractionNumerator_threshold hP.ne']
  rcases (i1AdjacentRatioInterval_iff hw hz).mp hi with h | h
  · have hQ : 0 < i1RatioDenominator p q z :=
      sub_pos.mpr ((div_lt_iff₀ (sub_pos.mpr hp.2)).mp h.1)
    exact div_pos (mul_pos hP (sub_pos.mpr h.2)) (mul_pos hW hQ)
  · have hQ : i1RatioDenominator p q z < 0 :=
      sub_neg.mpr ((lt_div_iff₀ (sub_pos.mpr hp.2)).mp h.1)
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hP (sub_neg.mpr h.2))
      (mul_neg_of_pos_of_neg hW hQ)

/-- The smaller second-pair size tends to zero at zero radial scale. -/
theorem tendsto_i1FractionSecondSmall {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0) :
    let a := i1AdjacentRatioThreshold (v 0) (v 1) z
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    Tendsto (fun A => i1FractionScale v z A*(1-A)) (𝓝[I] a) (𝓝[>] 0) := by
  let p := v 0
  let q := v 1
  let Q := i1RatioDenominator p q z
  let a := i1AdjacentRatioThreshold p q z
  let I := i1AdjacentFractionInterval p q z
  let N (A : ℝ) := A*p-z*(1-A)*q
  have hP : 0 < p+z*q := add_pos (hv 0).1 (mul_pos hz (hv 1).1)
  have ha : 0 < a := div_pos (mul_pos hz (hv 1).1) hP
  have hNa : N a = 0 := by
    unfold N
    rw [i1FractionNumerator_threshold hP.ne']
    change (p+z*q)*(a-a) = 0
    simp
  have hd : a*Q ≠ 0 := mul_ne_zero ha.ne' hQ
  have hc : ContinuousAt (fun A => N A/(A*Q)) a := by
    unfold N
    fun_prop (disch := assumption)
  have hT := hc.continuousWithinAt (s := I) |>.tendsto
  change Tendsto (fun A => N A/(A*Q)) (𝓝[I] a) (𝓝 (N a/(a*Q))) at hT
  rw [hNa,zero_div] at hT
  refine tendsto_nhdsWithin_iff.mpr ⟨hT.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin (s := I) (a := a)] with A hA
    have H : A ∈ Ioo (0 : ℝ) 1 := (i1AdjacentFractionInterval_mem hv hz hA).1 0
    change N A/(A*Q) = (N A/(A*(1-A)*Q))*(1-A)
    field_simp [H.1.ne', (sub_pos.mpr H.2).ne', show Q ≠ 0 from hQ]
  · filter_upwards [self_mem_nhdsWithin (s := I) (a := a)] with A hA
    have H : A ∈ Ioo (0 : ℝ) 1 := (i1AdjacentFractionInterval_mem hv hz hA).1 0
    exact mul_pos (i1FractionScale_positive hv hz hA) (sub_pos.mpr H.2)

private theorem tendsto_i1FractionReciprocal {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z a : ℝ} (hz : 0 < z) (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0)
    (w w' : ℝ → ℝ) (hw₀ : w a = 0) (hw : ContinuousAt w a)
    (hw' : ∀ A ∈ Ioo (0 : ℝ) 1, 0 < w' A)
    (he : ∀ A, w A * w' A = A*(1-A))
    (hN : a*v 0-z*(1-a)*v 1 ≠ 0) :
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    Tendsto (fun A => 1/(i1FractionScale v z A*w' A)) (𝓝[I] a) (𝓝[>] 0) := by
  let p := v 0
  let q := v 1
  let Q := i1RatioDenominator p q z
  let I := i1AdjacentFractionInterval p q z
  let N (A : ℝ) := A*p-z*(1-A)*q
  have hc : ContinuousAt (fun A => w A*Q/N A) a := by
    unfold N
    fun_prop (disch := assumption)
  have hT := hc.continuousWithinAt (s := I) |>.tendsto
  change Tendsto (fun A => w A*Q/N A) (𝓝[I] a) (𝓝 (w a*Q/N a)) at hT
  rw [hw₀,zero_mul,zero_div] at hT
  refine tendsto_nhdsWithin_iff.mpr ⟨hT.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin (s := I) (a := a)] with A hA
    have H : A ∈ Ioo (0 : ℝ) 1 := (i1AdjacentFractionInterval_mem hv hz hA).1 0
    have hS := i1FractionScale_positive hv hz hA
    have hD : N A ≠ 0 := by
      intro h
      change 0 < N A/(A*(1-A)*Q) at hS
      rw [h,zero_div] at hS
      exact (lt_irrefl _ hS)
    change w A*Q/N A = 1/((N A/(A*(1-A)*Q))*w' A)
    rw [← he A]
    have hwa : w A ≠ 0 := by
      intro h
      have E := he A
      rw [h,zero_mul] at E
      exact (mul_pos H.1 (sub_pos.mpr H.2)).ne' E.symm
    field_simp [hw' A H |>.ne',hwa,hD,show Q ≠ 0 from hQ]
  · filter_upwards [self_mem_nhdsWithin (s := I) (a := a)] with A hA
    have H : A ∈ Ioo (0 : ℝ) 1 := (i1AdjacentFractionInterval_mem hv hz hA).1 0
    exact one_div_pos.mpr (mul_pos (i1FractionScale_positive hv hz hA) (hw' A H))

/-- The reciprocal of the second pair size tends to zero at the fraction zero endpoint. -/
theorem tendsto_i1FractionSecondReciprocal {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0) :
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    Tendsto (fun A => 1/(i1FractionScale v z A*(1-A))) (𝓝[I] 0) (𝓝[>] 0) := by
  apply tendsto_i1FractionReciprocal hv hz hQ (fun A => A) (fun A => 1-A) rfl
    continuousAt_id (fun _ A => sub_pos.mpr A.2) (fun _ => rfl)
  simpa using (mul_pos hz (hv 1).1).ne'

/-- The reciprocal of the first pair size tends to zero at the fraction one endpoint. -/
theorem tendsto_i1FractionFirstReciprocal {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0) :
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    Tendsto (fun A => 1/(i1FractionScale v z A*A)) (𝓝[I] 1) (𝓝[>] 0) := by
  apply tendsto_i1FractionReciprocal hv hz hQ (fun A => 1-A) (fun A => A) (by simp)
    (by fun_prop) (fun _ A => A.1) (fun _ => mul_comm _ _)
  simpa using (hv 0).1.ne'

end QED.ThreeLoopE

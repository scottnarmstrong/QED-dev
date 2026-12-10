/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperSecondAlgebra
import Mathlib.Topology.Algebra.Monoid

/-!
# Cancellation at the second-large-pair endpoint

The two simple groups reduce to sums of vanishing errors after
the logarithmic squares and constant terms cancel.
-/

public section

open Set Filter Topology

namespace QED.ThreeLoopE

private theorem i1SecondOutsideIndices_root (k : Fin 5) :
    (i1SecondOutsideIndices k).1 ≠ 5 ∧ (i1SecondOutsideIndices k).1 ≠ 8 := by
  fin_cases k <;> decide

private theorem i1SecondOutsideIndices_order (k : Fin 5) (i : Fin 4) :
    let r := (i1SecondOutsideIndices k).1
    let j := (i1SecondOutsideIndices k).2 i
    j ≠ 8 ∧ i1SecondInterceptOrder j ≤
      i1SecondSlopeOrder j+(i1SecondInterceptOrder r-i1SecondSlopeOrder r) := by
  fin_cases k <;> fin_cases i <;> decide

private theorem i1SecondCenteredIndex (i : Fin 4) :
    let j := i1FourPhotonLogIndex 0 i
    j = 0 ∨ j = 6 ∨ j = 2 ∨ j = 4 := by
  fin_cases i <;> decide

/-- Both simple groups vanish when the second adjacent pair diverges along this path. -/
theorem tendsto_i1SecondLargePhotonG {p q : ℝ} {u : ℝ → ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hu : DifferentiableAt ℝ u 0)
    (hu₀ : 0 < u 0) (j : Fin 2) :
    Tendsto (fun t => i1FourPhotonG (i1FractionPairs p q (u t) (1/t)) j)
      (𝓝[>] 0) (𝓝 0) := by
  let Y (t : ℝ) := i1FractionPairs p q (u t) (1/t)
  let C (t : ℝ) := i1FourPhotonRowMoment (Y t) 8 0 1 0 -
    (i1SecondThreeSquares q t-i1SecondSquare (u 0) t)
  let M (k : Fin 5) (t : ℝ) := ∑ i, i1FourPhotonLogSign i *
    i1FourPhotonAtPole (Y t) (i1SecondOutsideIndices k).1 ((i1SecondOutsideIndices k).2 i) 1 0
  let E (k : Fin 5) (t : ℝ) := M k t-i1SecondOutsideSum p q (u 0) t k
  have hC : Tendsto C (𝓝[>] 0) (𝓝 0) := by
    have H := tendsto_finsetSum (s := Finset.univ) fun i _ =>
      (tendsto_i1SecondLargeCenteredError hp hq hu hu₀ (i1SecondCenteredIndex i)).const_mul
        (i1FourPhotonLogSign i)
    simp only [mul_zero,Finset.sum_const_zero] at H
    refine H.congr ?_
    intro t
    unfold C i1FourPhotonRowMoment
    rw [← i1SecondCenteredSum_eq (p := p) hq hu₀, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
  have hE (k : Fin 5) : Tendsto (E k) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨hr₅,hr₈⟩ := i1SecondOutsideIndices_root k
    have H := tendsto_finsetSum (s := Finset.univ) fun i _ =>
      (tendsto_i1SecondLargeOutsideError hp hq hu hu₀ hr₅ hr₈
        (i1SecondOutsideIndices_order k i).1 (i1SecondOutsideIndices_order k i).2).const_mul
          (i1FourPhotonLogSign i)
    simp only [mul_zero,Finset.sum_const_zero] at H
    refine H.congr ?_
    intro t
    unfold E M i1SecondOutsideSum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
  have hG₀ := ((hC.sub (hE 0)).sub (hE 1)).add (hE 2)
  have hG₁ := ((hC.sub (hE 0)).sub (hE 3)).add (hE 4)
  simp only [sub_zero,add_zero] at hG₀ hG₁
  fin_cases j
  · refine hG₀.congr ?_
    intro t
    change C t-E 0 t-E 1 t+E 2 t = i1FourPhotonG (Y t) 0
    simp only [E,C,i1SecondOutsideSum_zero_eq hq,i1SecondOutsideSum_one_eq hu₀,
      i1SecondOutsideSum_two_eq hq hu₀]
    norm_num [M,Fin.sum_univ_four,i1FourPhotonG,i1FourPhotonG0,i1SecondOutsideIndices,
      i1FourPhotonRowMoment,i1FourPhotonLogIndex,i1FourPhotonLogSign]
    ring
  · refine hG₁.congr ?_
    intro t
    change C t-E 0 t-E 3 t+E 4 t = i1FourPhotonG (Y t) 1
    simp only [E,C,i1SecondOutsideSum_zero_eq hq,i1SecondOutsideSum_three_eq hq hu₀,
      i1SecondOutsideSum_four_eq hq hu₀]
    norm_num [M,Fin.sum_univ_four,i1FourPhotonG,i1FourPhotonG0,i1SecondOutsideIndices,
      i1FourPhotonRowMoment,i1FourPhotonLogIndex,i1FourPhotonLogSign]
    ring

end QED.ThreeLoopE

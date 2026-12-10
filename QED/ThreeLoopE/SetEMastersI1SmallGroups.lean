/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SmallCentered
import Mathlib.Topology.Algebra.Monoid

/-!
# Suppression of the simple groups at radial scale zero

The signed sums use only the six physical poles. One factor of the scale
suppresses their logarithmic terms individually at the lower endpoint.
-/

public section

open Set Filter Topology

namespace QED.ThreeLoopE

private theorem i1SmallCentered_index (i : Fin 4) :
    let j := i1FourPhotonLogIndex 0 i
    j = 0 ∨ j = 6 ∨ j = 2 ∨ j = 4 := by
  fin_cases i <;> decide

private theorem i1SmallOutside_index (k i : Fin 4) :
    (i1FourPhotonLogIndex k i).val < 8 := by
  fin_cases k <;> fin_cases i <;> decide

/-- At small scale both simple groups vanish after multiplication by the scale. -/
theorem tendsto_i1SmallChartPhotonG {a b c d : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hc : DifferentiableAt ℝ c 0) (hd : DifferentiableAt ℝ d 0)
    (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) (hc₀ : 0 < c 0) (hd₀ : 0 < d 0) (j : Fin 2) :
    Tendsto (fun t => t*i1FourPhotonG (i1ScaleAmplitudePoint t (a t) (b t) (c t) (d t)) j)
      (𝓝[>] 0) (𝓝 0) := by
  let Y (t : ℝ) := i1ScaleAmplitudePoint t (a t) (b t) (c t) (d t)
  let M (r : Fin 14) (k : Fin 4) (t : ℝ) := t*i1FourPhotonRowMoment (Y t) r k 1 0
  have H (r : Fin 14) (k : Fin 4)
      (h : ∀ i : Fin 4, Tendsto (fun t => t*i1FourPhotonAtPole (Y t) r
        (i1FourPhotonLogIndex k i) 1 0) (𝓝[>] 0) (𝓝 0)) :
      Tendsto (M r k) (𝓝[>] 0) (𝓝 0) := by
    have H' := tendsto_finsetSum (s := Finset.univ) fun i _ =>
      (h i).const_mul (i1FourPhotonLogSign i)
    simp only [mul_zero,Finset.sum_const_zero] at H'
    refine H'.congr ?_
    intro t
    unfold M i1FourPhotonRowMoment
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hC : Tendsto (M 8 0) (𝓝[>] 0) (𝓝 0) := H 8 0 fun i =>
    tendsto_i1SmallChartCentered ha hb hc hd ha₀ hb₀ hc₀ hd₀ (i1SmallCentered_index i)
  have hO (r : Fin 14) (k : Fin 4) (hr : 8 < r.val) :
      Tendsto (M r k) (𝓝[>] 0) (𝓝 0) := H r k fun i =>
    tendsto_i1SmallChartOutside ha hb hc hd ha₀ hb₀ hc₀ hd₀ hr (i1SmallOutside_index k i)
  have h (r k : Fin 14) (l : Fin 4) (hr : 8 < r.val) (hk : 8 < k.val) :
      Tendsto (fun t => M 8 0 t-M 9 1 t+(M r l t+M k 1 t-M k 0 t-M k l t))
        (𝓝[>] 0) (𝓝 0) := by
    have H' := (hC.sub (hO 9 1 (by decide))).add
      ((((hO r l hr).add (hO k 1 hk)).sub (hO k 0 hk)).sub (hO k l hk))
    simpa only [add_zero,sub_zero] using H'
  fin_cases j
  · refine (h 12 11 2 (by decide) (by decide)).congr ?_
    intro t
    change _ = t*i1FourPhotonG (Y t) 0
    simp only [M,i1FourPhotonG,i1FourPhotonG0,Matrix.cons_val_zero]
    ring
  · refine (h 13 10 3 (by decide) (by decide)).congr ?_
    intro t
    change _ = t*i1FourPhotonG (Y t) 1
    simp only [M,i1FourPhotonG,i1FourPhotonG0,Matrix.cons_val_one,Matrix.cons_val_zero]
    ring

end QED.ThreeLoopE

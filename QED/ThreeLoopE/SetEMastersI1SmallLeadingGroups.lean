/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SmallLeadingOutside
public import QED.ThreeLoopE.SetEMastersI1SmallLeadingCentered

/-!
# Unscaled vanishing of the two small-scale groups

The centered model cancels within row zero. In the outside models,
the common constant in row one cancels across poles. The paired
poles used in row three have the same normalized zero-scale root.
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

private noncomputable def i1SmallOutsideRow (a b c d : ℝ) (r : Fin 14) (k : Fin 4)
    (t : ℝ) : ℝ :=
  ∑ i, i1FourPhotonLogSign i * i1SmallOutsideModel a b c d r (i1FourPhotonLogIndex k i) t

private theorem i1SmallOutsideRow_zero (a b c d t : ℝ) (r : Fin 14) :
    i1SmallOutsideRow a b c d r 0 t = 0 := by
  simp [i1SmallOutsideRow,Fin.sum_univ_four,i1FourPhotonLogSign,i1FourPhotonLogIndex,
    i1SmallOutsideModel,i1SmallAffineOrder,i1SmallAffineUnit]
  ring

private theorem i1SmallOutsideRow_one (a b c d t : ℝ) (r : Fin 14) :
    i1SmallOutsideRow a b c d r 1 t = π^2/6 := by
  simp [i1SmallOutsideRow,Fin.sum_univ_four,i1FourPhotonLogSign,i1FourPhotonLogIndex,
    i1SmallOutsideModel,i1SmallAffineOrder,i1SmallAffineUnit]
  ring

private theorem i1SmallOutsideRow_two (a b c d t : ℝ) (r : Fin 14) :
    i1SmallOutsideRow a b c d r 2 t = 0 := by
  simp [i1SmallOutsideRow,Fin.sum_univ_four,i1FourPhotonLogSign,i1FourPhotonLogIndex,
    i1SmallOutsideModel,i1SmallAffineOrder,i1SmallAffineUnit]
  ring

private theorem i1SmallOutsideRow_three (a b c d t : ℝ) :
    i1SmallOutsideRow a b c d 13 3 t = i1SmallOutsideRow a b c d 10 3 t := by
  norm_num [i1SmallOutsideRow,Fin.sum_univ_four,i1FourPhotonLogSign,i1FourPhotonLogIndex,
    i1SmallOutsideModel,i1SmallAffineOrder,i1SmallAffineUnit]

private theorem i1SmallCenteredRow_zero (a b c d t : ℝ) :
    ∑ i, i1FourPhotonLogSign i * i1SmallCenteredModel a b c d (i1FourPhotonLogIndex 0 i) t = 0 := by
  simp [Fin.sum_univ_four,i1FourPhotonLogSign,i1FourPhotonLogIndex,
    i1SmallCenteredModel,i1SmallAffineUnit]
  ring

private theorem i1SmallLeadingCentered_index (i : Fin 4) :
    let j := i1FourPhotonLogIndex 0 i
    j = 0 ∨ j = 6 ∨ j = 2 ∨ j = 4 := by
  fin_cases i <;> decide

private theorem i1SmallLeadingOutside_index (k i : Fin 4) :
    (i1FourPhotonLogIndex k i).val < 8 := by
  fin_cases k <;> fin_cases i <;> decide

/-- At small scale both full simple groups tend to zero. -/
theorem tendsto_i1SmallChartPhotonG_unscaled {a b c d : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0)
    (hc : DifferentiableAt ℝ c 0) (hd : DifferentiableAt ℝ d 0)
    (ha₀ : 0 < a 0) (hb₀ : 0 < b 0) (hc₀ : 0 < c 0) (hd₀ : 0 < d 0) (j : Fin 2) :
    Tendsto (fun t => i1FourPhotonG (i1ScaleAmplitudePoint t (a t) (b t) (c t) (d t)) j)
      (𝓝[>] 0) (𝓝 0) := by
  let Y (t : ℝ) := i1ScaleAmplitudePoint t (a t) (b t) (c t) (d t)
  let M (r : Fin 14) (k : Fin 4) (t : ℝ) := i1FourPhotonRowMoment (Y t) r k 1 0
  let N := i1SmallOutsideRow (a 0) (b 0) (c 0) (d 0)
  have hC : Tendsto (M 8 0) (𝓝[>] 0) (𝓝 0) := by
    have H (i : Fin 4) := tendsto_i1SmallCenteredError ha hb hc hd ha₀ hb₀ hc₀ hd₀
      (i1SmallLeadingCentered_index i)
    have E := tendsto_finsetSum (s := Finset.univ) fun i _ =>
      (H i).const_mul (i1FourPhotonLogSign i)
    simp only [mul_zero,Finset.sum_const_zero] at E
    apply E.congr
    intro t
    unfold M i1FourPhotonRowMoment
    simp only [Y,mul_sub,Finset.sum_sub_distrib,i1SmallCenteredRow_zero,sub_zero]
  have hO (r : Fin 14) (k : Fin 4) (hr : 8 < r.val) :
      Tendsto (fun t => M r k t - N r k t) (𝓝[>] 0) (𝓝 0) := by
    have H (i : Fin 4) := tendsto_i1SmallOutsideError ha hb hc hd ha₀ hb₀ hc₀ hd₀ hr
      (i1SmallLeadingOutside_index k i)
    have E := tendsto_finsetSum (s := Finset.univ) fun i _ =>
      (H i).const_mul (i1FourPhotonLogSign i)
    simp only [mul_zero,Finset.sum_const_zero] at E
    apply E.congr
    intro t
    simp only [M,N,i1FourPhotonRowMoment,i1SmallOutsideRow,Y,mul_sub,Finset.sum_sub_distrib]
  have h (r k : Fin 14) (l : Fin 4) (hr : 8 < r.val) (hk : 8 < k.val) :
      Tendsto (fun t => M 8 0 t-(M 9 1 t-N 9 1 t) +
        ((M r l t-N r l t)+(M k 1 t-N k 1 t)-(M k 0 t-N k 0 t)-(M k l t-N k l t)))
        (𝓝[>] 0) (𝓝 0) := by
    have E := (hC.sub (hO 9 1 (by decide))).add
      ((((hO r l hr).add (hO k 1 hk)).sub (hO k 0 hk)).sub (hO k l hk))
    simpa only [add_zero,sub_zero] using E
  fin_cases j
  · apply (h 12 11 2 (by decide) (by decide)).congr
    intro t
    change _ = i1FourPhotonG (Y t) 0
    simp only [N,i1SmallOutsideRow_one,i1SmallOutsideRow_zero,i1SmallOutsideRow_two,
      M,i1FourPhotonG,i1FourPhotonG0,Matrix.cons_val_zero,Y]
    ring
  · apply (h 13 10 3 (by decide) (by decide)).congr
    intro t
    change _ = i1FourPhotonG (Y t) 1
    simp only [N,i1SmallOutsideRow_one,i1SmallOutsideRow_zero,i1SmallOutsideRow_three,
      M,i1FourPhotonG,i1FourPhotonG0,Matrix.cons_val_one,Matrix.cons_val_zero,Y]
    ring

end QED.ThreeLoopE

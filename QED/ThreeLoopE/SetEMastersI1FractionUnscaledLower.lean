/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SmallLeadingGroups
public import QED.ThreeLoopE.SetEMastersI1FractionLimits

/-!
# Unscaled vanishing at the zero-scale fraction endpoint
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

/-- The simple group itself tends to zero at the physical zero-scale threshold. -/
theorem tendsto_i1FourFractionSimple_threshold {v : Fin 2 → ℝ}
    (hv : v ∈ i1AdjacentPQBox) {z : ℝ} (hz : 0 < z)
    (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0) :
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    let a := i1AdjacentRatioThreshold (v 0) (v 1) z
    Tendsto (i1FourFractionSimple v z) (𝓝[I] a) (𝓝 0) := by
  let p := v 0
  let q := v 1
  let Q := i1RatioDenominator p q z
  let I := i1AdjacentFractionInterval p q z
  let a := i1AdjacentRatioThreshold p q z
  let s := i1FractionScale v z
  let t (A : ℝ) := s A*(1-A)
  let u (t : ℝ) := z*q/(p-Q*t)
  have hp := (hv 0).1
  have hq := (hv 1).1
  have huv : DifferentiableAt ℝ u 0 := by
    have H : p-Q*0 ≠ 0 := by simpa using hp.ne'
    unfold u
    fun_prop (disch := assumption)
  have hu₀ : 0 < u 0 := by simpa [u] using div_pos (mul_pos hz hq) hp
  have hpa : 0 < p*u 0 := mul_pos hp hu₀
  have hpb : 0 < (1-p)*u 0 := mul_pos (sub_pos.mpr (hv 0).2) hu₀
  have hLA : Tendsto t (𝓝[I] a) (𝓝[>] 0) := tendsto_i1FractionSecondSmall hv hz hQ
  have hG (j : Fin 2) := (tendsto_i1SmallChartPhotonG_unscaled
    (huv.const_mul p) (huv.const_mul (1-p)) (differentiableAt_const (1-q))
    (differentiableAt_const q) hpa hpb (sub_pos.mpr (hv 1).2) hq j).comp hLA
  have hvv : (![p,q] : Fin 2 → ℝ) = v := by
    funext j
    fin_cases j <;> rfl
  have hE : ∀ᶠ A in 𝓝[I] a, i1FourRatioElectron (Fin.cons A v) z =
      i1ScaleAmplitudePoint (t A) (p*u (t A)) ((1-p)*u (t A)) (1-q) q := by
    filter_upwards [self_mem_nhdsWithin (s := I) (a := a)] with A hA
    have ha : A ∈ Ioo (0 : ℝ) 1 := (i1AdjacentFractionInterval_mem hv hz hA).1 0
    have hpos : 0 < t A := mul_pos (i1FractionScale_positive hv hz hA) (sub_pos.mpr ha.2)
    have hr := i1FractionPairs_relation (p := p) (q := q) (z := z) ha hQ
    dsimp only at hr
    rw [hvv] at hr
    have hU : s A*A = u (t A)*t A := by
      have hh := i1FractionPairs_lower hq hz hpos hr
      change s A*A = z*q*t A/(p-Q*t A) at hh
      rw [hh]
      unfold u
      rw [mul_div_right_comm]
    rw [i1FourRatioElectron_pairs]
    change i1FractionPairs p q (s A*A) (t A) = _
    rw [hU]
    funext j
    fin_cases j <;> norm_num [i1FractionPairs,i1ScaleAmplitudePoint] <;> ring
  have H := ((hG 0).div_const (z^2)).sub (hG 1)
  simp only [zero_div,sub_self] at H
  exact H.congr' (hE.mono fun A he => by
    unfold i1FourFractionSimple
    rw [he]
    rfl)

end QED.ThreeLoopE

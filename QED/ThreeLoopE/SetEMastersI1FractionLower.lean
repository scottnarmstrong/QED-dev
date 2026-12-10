/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SmallGroups
public import QED.ThreeLoopE.SetEMastersI1FractionLimits

/-!
# The boundary term at zero radial scale

The anchored primitive has a simple zero at the threshold.
In the parameter given by the second pair size, its product with the
simple group is a bounded rational factor times the scaled group.
-/

public section

open Set Filter Topology

namespace QED.ThreeLoopE

/-- At the threshold the anchored primitive times the simple group tends to zero. -/
theorem tendsto_i1FourFractionAnchoredProduct_threshold {v : Fin 2 → ℝ}
    (hv : v ∈ i1AdjacentPQBox) {z : ℝ} (hz : 0 < z)
    (hz₁ : z ≠ 1) (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0) :
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    let a := i1AdjacentRatioThreshold (v 0) (v 1) z
    Tendsto (fun A => i1FourFractionSimple v z A *
      (i1FourFractionWeightPrim v z A-i1FourFractionWeightPrim v z a))
      (𝓝[I] a) (𝓝 0) := by
  let p := v 0
  let q := v 1
  let Q := i1RatioDenominator p q z
  let I := i1AdjacentFractionInterval p q z
  let a := i1AdjacentRatioThreshold p q z
  let s := i1FractionScale v z
  let t (A : ℝ) := s A*(1-A)
  let u (t : ℝ) := z*q/(p-Q*t)
  let H (A : ℝ) := A*p*(1-p)-(1-A)*q*(1-q)
  let W (A : ℝ) := |Q| * A/(2*(z-1)*p*q*H A)
  have hp := (hv 0).1
  have hq := (hv 1).1
  have hP : 0 < p+z*q := add_pos hp (mul_pos hz hq)
  have hT : 0 < p*(1-p)+q*(1-q) := add_pos (mul_pos hp (sub_pos.mpr (hv 0).2))
    (mul_pos hq (sub_pos.mpr (hv 1).2))
  have huv : DifferentiableAt ℝ u 0 := by
    have H : p-Q*0 ≠ 0 := by simpa using hp.ne'
    unfold u
    fun_prop (disch := assumption)
  have hu₀ : 0 < u 0 := by simpa [u] using div_pos (mul_pos hz hq) hp
  have hpa : 0 < p*u 0 := mul_pos hp hu₀
  have hpb : 0 < (1-p)*u 0 := mul_pos (sub_pos.mpr (hv 0).2) hu₀
  have hLA : Tendsto t (𝓝[I] a) (𝓝[>] 0) := tendsto_i1FractionSecondSmall hv hz hQ
  have hG (j : Fin 2) := (tendsto_i1SmallChartPhotonG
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
  have hScaled : Tendsto (fun A => t A*i1FourFractionSimple v z A) (𝓝[I] a) (𝓝 0) := by
    have L := ((hG 0).div_const (z^2)).sub (hG 1)
    simp only [zero_div,sub_self] at L
    refine L.congr' ?_
    filter_upwards [hE] with A he
    unfold i1FourFractionSimple
    rw [he]
    change (t A * _)/z^2 - t A * _ = t A * (_/z^2 - _)
    ring
  have hHa : H a = p*q*Q/(p+z*q) := by
    unfold H a Q i1RatioDenominator i1AdjacentRatioThreshold
    field_simp [hP.ne']
    ring
  have hHp : H a ≠ 0 := by
    rw [hHa]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hp.ne' hq.ne') hQ) hP.ne'
  have hW : ContinuousAt W a := by
    have H' : 2*(z-1)*p*q*H a ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (sub_ne_zero.mpr hz₁)) hp.ne') hq.ne') hHp
    unfold W H
    fun_prop (disch := assumption)
  have htend := hScaled.mul (hW.tendsto.mono_left (nhdsWithin_le_nhds (s := I)))
  simp only [zero_mul] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := I) (a := a)] with A hA
  obtain ⟨hw,hi⟩ := i1AdjacentFractionInterval_mem hv hz hA
  have ha : A ∈ Ioo (0 : ℝ) 1 := hw 0
  have hHA : H A ≠ 0 := by
    rcases i1AdjacentGap_sign hw hz hi with H' | H'
    · exact H'.2.ne'
    · exact H'.2.ne
  have he := i1FourFractionWeightPrim_sub_threshold
    (A := A) (z := z) (mul_ne_zero hp.ne' hq.ne') hP.ne' hQ hHA hT.ne'
  dsimp only at he
  rw [hvv] at he
  have hnum : A*p-z*(1-A)*q = t A*A*Q := by
    change A*p-z*(1-A)*q = ((A*p-z*(1-A)*q)/(A*(1-A)*Q)*(1-A))*A*Q
    field_simp [ha.1.ne',(sub_pos.mpr ha.2).ne',show Q ≠ 0 from hQ]
  rw [he,hnum]
  change t A*i1FourFractionSimple v z A * W A =
    i1FourFractionSimple v z A * (|Q| * (t A*A*Q)/(2*(z-1)*p*q*Q*H A))
  unfold W
  field_simp [show Q ≠ 0 from hQ,hp.ne',hq.ne',hHA,sub_ne_zero.mpr hz₁]

end QED.ThreeLoopE

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperSecondGroups
public import QED.ThreeLoopE.SetEMastersI1FractionLimits

/-!
# The boundary term at adjacent fraction zero

The reciprocal second-pair size gives the local parameter for the
physical endpoint. The first pair follows a regular rational path.
-/

public section

open Set Filter Topology

namespace QED.ThreeLoopE

/-- The simple group vanishes at the endpoint with a diverging second pair. -/
theorem tendsto_i1FourFractionSimple_zeroEnd {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hQ : i1RatioDenominator (v 0) (v 1) z < 0) :
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    Tendsto (i1FourFractionSimple v z) (𝓝[I] 0) (𝓝 0) := by
  let p := v 0
  let q := v 1
  let Q := i1RatioDenominator p q z
  let I := i1AdjacentFractionInterval p q z
  let s := i1FractionScale v z
  let t (A : ℝ) := 1/(s A*(1-A))
  let V (t : ℝ) := z*q/(p*t-Q)
  have hV : DifferentiableAt ℝ V 0 := by
    have H : p*0-Q ≠ 0 := by simpa using hQ.ne
    unfold V
    fun_prop (disch := assumption)
  have hV₀ : 0 < V 0 := by
    simpa [V] using div_pos (mul_pos hz (hv 1).1) (neg_pos.mpr hQ)
  have ht : Tendsto t (𝓝[I] 0) (𝓝[>] 0) :=
    tendsto_i1FractionSecondReciprocal hv hz hQ.ne
  have hG (j : Fin 2) := (tendsto_i1SecondLargePhotonG (hv 0) (hv 1) hV hV₀ j).comp ht
  have E : ∀ᶠ A in 𝓝[I] 0,
      i1FourRatioElectron (Fin.cons A v) z = i1FractionPairs p q (V (t A)) (1/(t A)) := by
    filter_upwards [self_mem_nhdsWithin (s := I) (a := 0)] with A hA
    have ha : A ∈ Ioo (0 : ℝ) 1 := (i1AdjacentFractionInterval_mem hv hz hA).1 0
    have hVpos := mul_pos (i1FractionScale_positive hv hz hA) (sub_pos.mpr ha.2)
    have hvv : (![p,q] : Fin 2 → ℝ) = v := by
      funext i
      fin_cases i <;> rfl
    have hr := i1FractionPairs_relation (p := p) (q := q) (z := z) ha hQ.ne
    dsimp only at hr
    rw [hvv] at hr
    have he : s A*A = V (t A) :=
      i1FractionPairs_secondLarge (hv 1).1 hz hVpos hr
    rw [i1FourRatioElectron_pairs]
    change i1FractionPairs p q (s A*A) (s A*(1-A)) = _
    rw [he]
    simp [t]
  have H := ((hG 0).div_const (z^2)).sub (hG 1)
  simp only [zero_div,sub_self] at H
  exact H.congr' (E.mono fun A hA => by
    change i1FourPhotonG (i1FractionPairs p q (V (t A)) (1/(t A))) 0/z^2 -
      i1FourPhotonG (i1FractionPairs p q (V (t A)) (1/(t A))) 1 =
        i1FourFractionSimple v z A
    unfold i1FourFractionSimple
    rw [hA])

/-- The product with the anchored primitive vanishes at adjacent fraction zero. -/
theorem tendsto_i1FourFractionAnchoredProduct_zeroEnd {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hQ : i1RatioDenominator (v 0) (v 1) z < 0) :
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    let a := i1AdjacentRatioThreshold (v 0) (v 1) z
    Tendsto (fun A => i1FourFractionSimple v z A *
      (i1FourFractionWeightPrim v z A-i1FourFractionWeightPrim v z a))
      (𝓝[I] 0) (𝓝 0) := by
  let I := i1AdjacentFractionInterval (v 0) (v 1) z
  let a := i1AdjacentRatioThreshold (v 0) (v 1) z
  let T := v 0*(1-v 0)+v 1*(1-v 1)
  have h₀ : 0 < v 0*(1-v 0) := mul_pos (hv 0).1 (sub_pos.mpr (hv 0).2)
  have h₁ : 0 < v 1*(1-v 1) := mul_pos (hv 1).1 (sub_pos.mpr (hv 1).2)
  have hd : T*(0*v 0*(1-v 0)-(1-0)*v 1*(1-v 1)) ≠ 0 := by
    have H : T*(-(v 1*(1-v 1))) ≠ 0 :=
      mul_ne_zero (add_pos h₀ h₁).ne' (neg_ne_zero.mpr h₁.ne')
    simpa [neg_mul] using H
  have hP : ContinuousAt (i1FourFractionWeightPrim v z) 0 := by
    change ContinuousAt (fun A => (- (|i1RatioDenominator (v 0) (v 1) z|/(2*(z-1)))) /
      (T*(A*v 0*(1-v 0)-(1-A)*v 1*(1-v 1)))) 0
    fun_prop (disch := assumption)
  have ht := (hP.tendsto.sub_const (i1FourFractionWeightPrim v z a)).mono_left
    (nhdsWithin_le_nhds (s := I))
  simpa only [zero_mul] using (tendsto_i1FourFractionSimple_zeroEnd hv hz hQ).mul ht

end QED.ThreeLoopE

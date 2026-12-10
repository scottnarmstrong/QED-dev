/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1UpperFirstGroups
public import QED.ThreeLoopE.SetEMastersI1FractionLimits

/-!
# The boundary term at adjacent fraction one

The reciprocal first-pair size gives the local parameter for the
physical endpoint. The second pair follows a regular rational path.
-/

public section

open Set Filter Topology

namespace QED.ThreeLoopE

/-- The simple group vanishes at the endpoint with a diverging first pair. -/
theorem tendsto_i1FourFractionSimple_one {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hQ : 0 < i1RatioDenominator (v 0) (v 1) z) :
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    Tendsto (i1FourFractionSimple v z) (𝓝[I] 1) (𝓝 0) := by
  let p := v 0
  let q := v 1
  let Q := i1RatioDenominator p q z
  let I := i1AdjacentFractionInterval p q z
  let s := i1FractionScale v z
  let t (A : ℝ) := 1/(s A*A)
  let V (t : ℝ) := p/(Q+z*q*t)
  have hV : DifferentiableAt ℝ V 0 := by
    have H : Q+z*q*0 ≠ 0 := by simpa using hQ.ne'
    unfold V
    fun_prop (disch := assumption)
  have hV₀ : 0 < V 0 := by
    simpa [V] using div_pos (hv 0).1 hQ
  have ht : Tendsto t (𝓝[I] 1) (𝓝[>] 0) :=
    tendsto_i1FractionFirstReciprocal hv hz hQ.ne'
  have hG (j : Fin 2) := (tendsto_i1FirstLargePhotonG (hv 0) (hv 1) hV hV₀ j).comp ht
  have E : ∀ᶠ A in 𝓝[I] 1,
      i1FourRatioElectron (Fin.cons A v) z = i1FractionPairs p q (1/(t A)) (V (t A)) := by
    filter_upwards [self_mem_nhdsWithin (s := I) (a := 1)] with A hA
    have ha : A ∈ Ioo (0 : ℝ) 1 := (i1AdjacentFractionInterval_mem hv hz hA).1 0
    have hu := mul_pos (i1FractionScale_positive hv hz hA) ha.1
    have hvv : (![p,q] : Fin 2 → ℝ) = v := by
      funext i
      fin_cases i <;> rfl
    have hr := i1FractionPairs_relation (p := p) (q := q) (z := z) ha hQ.ne'
    dsimp only at hr
    rw [hvv] at hr
    have he : s A*(1-A) = V (t A) :=
      i1FractionPairs_firstLarge (hv 0).1 hu hr
    rw [i1FourRatioElectron_pairs]
    change i1FractionPairs p q (s A*A) (s A*(1-A)) = _
    rw [he]
    simp [t]
  have H := ((hG 0).div_const (z^2)).sub (hG 1)
  simp only [zero_div,sub_self] at H
  exact H.congr' (E.mono fun A hA => by
    change i1FourPhotonG (i1FractionPairs p q (1/(t A)) (V (t A))) 0/z^2 -
      i1FourPhotonG (i1FractionPairs p q (1/(t A)) (V (t A))) 1 =
        i1FourFractionSimple v z A
    unfold i1FourFractionSimple
    rw [hA])

/-- The product with the anchored primitive vanishes at adjacent fraction one. -/
theorem tendsto_i1FourFractionAnchoredProduct_one {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hQ : 0 < i1RatioDenominator (v 0) (v 1) z) :
    let I := i1AdjacentFractionInterval (v 0) (v 1) z
    let a := i1AdjacentRatioThreshold (v 0) (v 1) z
    Tendsto (fun A => i1FourFractionSimple v z A *
      (i1FourFractionWeightPrim v z A-i1FourFractionWeightPrim v z a))
      (𝓝[I] 1) (𝓝 0) := by
  let I := i1AdjacentFractionInterval (v 0) (v 1) z
  let a := i1AdjacentRatioThreshold (v 0) (v 1) z
  let T := v 0*(1-v 0)+v 1*(1-v 1)
  have h₀ : 0 < v 0*(1-v 0) := mul_pos (hv 0).1 (sub_pos.mpr (hv 0).2)
  have h₁ : 0 < v 1*(1-v 1) := mul_pos (hv 1).1 (sub_pos.mpr (hv 1).2)
  have hd : T*(1*v 0*(1-v 0)-(1-1)*v 1*(1-v 1)) ≠ 0 := by
    simpa using (mul_pos (add_pos h₀ h₁) h₀).ne'
  have hP : ContinuousAt (i1FourFractionWeightPrim v z) 1 := by
    change ContinuousAt (fun A => (- (|i1RatioDenominator (v 0) (v 1) z|/(2*(z-1)))) /
      (T*(A*v 0*(1-v 0)-(1-A)*v 1*(1-v 1)))) 1
    fun_prop (disch := assumption)
  have ht := (hP.tendsto.sub_const (i1FourFractionWeightPrim v z a)).mono_left
    (nhdsWithin_le_nhds (s := I))
  simpa only [zero_mul] using (tendsto_i1FourFractionSimple_one hv hz hQ).mul ht

end QED.ThreeLoopE

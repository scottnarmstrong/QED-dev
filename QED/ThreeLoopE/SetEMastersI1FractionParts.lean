/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RatioGroups
public import QED.ThreeLoopE.SetEMastersI1ShapeDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Integration by parts in the adjacent-pair fraction

On every compact subinterval of the physical chart, the dilogarithms
differentiate to logarithms. The only pair-fraction weight on them is
the reciprocal square of an affine gap. Its rational primitive allows
integration by parts with explicit boundary terms.
-/

public section

open MeasureTheory Set Real
open scoped ContDiff

namespace QED.ThreeLoopE

/-- Positive radial scale expressed through the ratio and the three fractions. -/
@[expose] noncomputable def i1FractionScale (v : Fin 2 → ℝ) (z A : ℝ) : ℝ :=
  (A*v 0-z*(1-A)*v 1)/(A*(1-A)*i1RatioDenominator (v 0) (v 1) z)

private theorem i1AdjacentRatioPoint_fractionScale (v : Fin 2 → ℝ) (z A : ℝ) :
    (i1AdjacentRatioPoint (Fin.cons A v,z)) 0 = i1FractionScale v z A := by
  let p := v 0
  let q := v 1
  let a := A*p
  let b := A*(1-p)
  let c := (1-A)*(1-q)
  let d := (1-A)*q
  change i1ScaleMobiusInv a d (c*(a+b)) (b*(c+d)) z = _
  unfold i1ScaleMobiusInv i1FractionScale
  have E : z*(b*(c+d))-c*(a+b) = A*(1-A)*i1RatioDenominator p q z := by
    unfold a b c d i1RatioDenominator
    ring
  rw [E]
  congr 1
  unfold a d
  ring

/-- Electron parameters along an adjacent-fraction fiber. -/
theorem i1FourRatioElectron_fraction (v : Fin 2 → ℝ) (z A : ℝ) :
    i1FourRatioElectron (Fin.cons A v) z =
      i1ScaleAmplitudePoint (i1FractionScale v z A) (A*v 0) (A*(1-v 0))
        ((1-A)*(1-v 1)) ((1-A)*v 1) := by
  let w : Fin 3 → ℝ := Fin.cons A v
  let s := (i1AdjacentRatioPoint (w,z)) 0
  change i1UnitElectronSection (i1AdjacentPairMap (Fin.cons s w)) = _
  rw [← i1AdjacentRatioPoint_fractionScale v z A]
  have h₀ : @Fin.cons 3 (fun _ => ℝ) s w 0 = s := rfl
  have h₁ : @Fin.cons 3 (fun _ => ℝ) s w 1 = A := rfl
  have h₂ : @Fin.cons 3 (fun _ => ℝ) s w 2 = v 0 := rfl
  have h₃ : @Fin.cons 3 (fun _ => ℝ) s w 3 = v 1 := rfl
  funext i
  fin_cases i <;>
    simp [i1AdjacentPairMap, i1UnitElectronSection, i1ScaleAmplitudePoint, h₀, h₁, h₂, h₃]
  all_goals simp only [s, w, mul_assoc]

/-- The simple photon contribution before multiplication by the affine-gap weight. -/
@[expose] noncomputable def i1FourFractionSimple (v : Fin 2 → ℝ) (z A : ℝ) : ℝ :=
  let y := i1FourRatioElectron (Fin.cons A v) z
  i1FourPhotonG y 0/z^2-i1FourPhotonG y 1

/-- The simple rational coefficient in adjacent-fraction coordinates. -/
@[expose] noncomputable def i1FourFractionWeight (v : Fin 2 → ℝ) (z A : ℝ) : ℝ :=
  |i1RatioDenominator (v 0) (v 1) z|/(2*i1AdjacentGap (Fin.cons A v)^2*(z-1))

/-- The rational primitive of the simple ratio coefficient. -/
@[expose] noncomputable def i1FourFractionWeightPrim (v : Fin 2 → ℝ) (z A : ℝ) : ℝ :=
  let h := v 0*(1-v 0)+v 1*(1-v 1)
  (-(|i1RatioDenominator (v 0) (v 1) z|/(2*(z-1)))/(h*i1AdjacentGap (Fin.cons A v)))

private theorem i1FourFraction_gap_ne {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z A : ℝ} (hz : 0 < z) (hA : A ∈ i1AdjacentFractionInterval (v 0) (v 1) z) :
    i1AdjacentGap (Fin.cons A v) ≠ 0 := by
  obtain ⟨hw,hi⟩ := i1AdjacentFractionInterval_mem hv hz hA
  rcases i1AdjacentGap_sign hw hz hi with H | H
  · exact H.2.ne'
  · exact H.2.ne

/-- The simple rational coefficient is the derivative of its stated primitive. -/
theorem hasDerivAt_i1FourFractionWeightPrim {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z A : ℝ} (hz : 0 < z) (hA : A ∈ i1AdjacentFractionInterval (v 0) (v 1) z) :
    HasDerivAt (i1FourFractionWeightPrim v z) (i1FourFractionWeight v z A) A := by
  have hgap := i1FourFraction_gap_ne hv hz hA
  have HD := hasDerivAt_i1AdjacentGapPrimitive (A := A)
    (|i1RatioDenominator (v 0) (v 1) z|/(2*(z-1))) (hv 0) (hv 1) hgap
  apply HD.congr_deriv
  change _ = |i1RatioDenominator (v 0) (v 1) z| /
    (2*(A*v 0*(1-v 0)-(1-A)*v 1*(1-v 1))^2*(z-1))
  rw [div_div]
  congr 1
  ring

/-- The simple group is continuously differentiable in the physical fraction. -/
theorem contDiffAt_i1FourFractionSimple {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z A : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1)
    (hA : A ∈ i1AdjacentFractionInterval (v 0) (v 1) z) :
    ContDiffAt ℝ 1 (i1FourFractionSimple v z) A := by
  obtain ⟨hw,hi⟩ := i1AdjacentFractionInterval_mem hv hz hA
  have H := (i1AdjacentRatioWeightedResidues hw hz hz₁ hi).1
  let p := v 0
  let q := v 1
  let Y (x : ℝ) := i1FourRatioElectron (Fin.cons x v) z
  have hpos : 0 < i1FractionScale v z A := by
    rw [← i1AdjacentRatioPoint_fractionScale]
    exact H
  have hden : A*(1-A)*i1RatioDenominator p q z ≠ 0 := by
    intro h
    change 0 < (A*p-z*(1-A)*q)/(A*(1-A)*i1RatioDenominator p q z) at hpos
    rw [h, div_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hc : ContDiffAt ℝ 1 (i1FractionScale v z) A := by
    unfold i1FractionScale
    fun_prop (disch := assumption)
  have hY (i : Fin 8) : ContDiffAt ℝ 1 (fun t => Y t i) A := by
    simp only [Y,i1FourRatioElectron_fraction]
    fin_cases i <;> norm_num [i1ScaleAmplitudePoint] <;> fun_prop
  have hp := hv 0
  have hq := hv 1
  have hA' : A ∈ Ioo (0 : ℝ) 1 := hw 0
  have H₀ : 0 < Y A 0 := by
    rw [show Y A = _ from i1FourRatioElectron_fraction v z A]
    exact mul_pos hpos (mul_pos hA'.1 hp.1)
  have H₁ : 0 < Y A 1 := by
    rw [show Y A = _ from i1FourRatioElectron_fraction v z A]
    exact mul_pos hpos (mul_pos hA'.1 (sub_pos.mpr hp.2))
  have H₂ : 0 < Y A 2 := zero_lt_one
  have H₃ : 0 < Y A 3 := by
    rw [show Y A = _ from i1FourRatioElectron_fraction v z A]
    exact mul_pos hpos (mul_pos (sub_pos.mpr hA'.2) (sub_pos.mpr hq.2))
  have H₄ : 0 < Y A 4 := by
    rw [show Y A = _ from i1FourRatioElectron_fraction v z A]
    exact mul_pos hpos (mul_pos (sub_pos.mpr hA'.2) hq.1)
  exact ((contDiffAt_i1FourPhotonG hY H₀ H₁ H₂ H₃ H₄ 0).div_const _).sub
    (contDiffAt_i1FourPhotonG hY H₀ H₁ H₂ H₃ H₄ 1)

/-- The compact-interval identity for the simple photon contribution. -/
theorem i1FourFractionSimple_integral_parts {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z l u : ℝ} (anchor : ℝ) (hz : 0 < z) (hz₁ : z ≠ 1)
    (hI : uIcc l u ⊆ i1AdjacentFractionInterval (v 0) (v 1) z) :
    (∫ A in l..u, i1FourFractionSimple v z A*i1FourFractionWeight v z A) =
      i1FourFractionSimple v z u*(i1FourFractionWeightPrim v z u-anchor) -
        i1FourFractionSimple v z l*(i1FourFractionWeightPrim v z l-anchor) -
        ∫ A in l..u, deriv (i1FourFractionSimple v z) A *
          (i1FourFractionWeightPrim v z A-anchor) := by
  have hG {A : ℝ} (hA : A ∈ uIcc l u) :=
    contDiffAt_i1FourFractionSimple hv hz hz₁ (hI hA)
  have hW : ContinuousOn (i1FourFractionWeight v z) (uIcc l u) := by
    intro A hA
    have hgap := i1FourFraction_gap_ne hv hz (hI hA)
    have hden : 2*i1AdjacentGap (Fin.cons A v)^2*(z-1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hgap)) (sub_ne_zero.mpr hz₁)
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun x => |i1RatioDenominator (v 0) (v 1) z| /
      (2*(x*v 0*(1-v 0)-(1-x)*v 1*(1-v 1))^2*(z-1))) A
    fun_prop (disch := assumption)
  have hD : ContinuousOn (deriv (i1FourFractionSimple v z)) (uIcc l u) := by
    intro A hA
    exact (((hG hA).derivWithin (m := 0) (by simp)).continuousAt).continuousWithinAt
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun A hA => ((hG hA).differentiableAt (by simp)).hasDerivAt)
    (fun A hA => (hasDerivAt_i1FourFractionWeightPrim hv hz (hI hA)).sub_const anchor)
    hD.intervalIntegrable hW.intervalIntegrable

end QED.ThreeLoopE

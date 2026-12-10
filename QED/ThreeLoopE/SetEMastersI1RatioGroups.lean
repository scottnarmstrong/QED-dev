/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FourPhysical
public import QED.ThreeLoopE.SetEMastersI1RatioResidues
public import QED.ThreeLoopE.SetEMastersI1AdjacentSlices

/-!
# The four-term regrouping in the physical ratio integral

The two simple photon moments have a shared inverse square in the
innermost shape fraction. The remaining contribution is the sum
of the doubled-pole endpoints with the full Jacobian.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE

/-- Electron parameters at the point represented by the ratio and shape fractions. -/
@[expose] noncomputable def i1FourRatioElectron (w : Fin 3 → ℝ) (z : ℝ) : Fin 8 → ℝ :=
  i1UnitElectronSection (i1AdjacentPairMap (i1AdjacentRatioPoint (w,z)))

/-- The factor left outside the scale cube by the product of the two Jacobians. -/
@[expose] noncomputable def i1FourRatioJacob (w : Fin 3 → ℝ) (z : ℝ) : ℝ :=
  let v := i1AdjacentAmplitudes w
  let α := v 2*(v 0+v 1)
  let β := v 1*(v 2+v 3)
  w 0*(1-w 0)*(|v 0*β-v 3*α|/(z*β-α)^2)

/-- The four-term physical density, with its simple and double parts kept together. -/
@[expose] noncomputable def i1FourRatioDensity (w : Fin 3 → ℝ) (z : ℝ) : ℝ :=
  let y := i1FourRatioElectron w z
  let s := i1AdjacentRatioPoint (w,z) 0
  |i1RatioDenominator (w 1) (w 2) z|/(2*(i1AdjacentGap w)^2*(z-1)) *
    (i1FourPhotonG y 0/z^2-i1FourPhotonG y 1) +
    i1FourRatioJacob w z*s^3*i1FourPhotonDoubleSum y

/-- The grouped ratio density agrees with the physical density at valid coordinates. -/
theorem i1FourRatioDensity_eq {w : Fin 3 → ℝ} (hw : w ∈ i1AdjacentShapeBox)
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1) (hi : z ∈ i1AdjacentRatioInterval w)
    (he : i1FourPhotonClosed (i1FourRatioElectron w z) =
      i1LastPhotonGrouped (i1FourRatioElectron w z)) :
    i1AdjacentRatioDensity w z = i1FourRatioDensity w z := by
  let v := i1AdjacentAmplitudes w
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let α := c*(a+b)
  let β := b*(c+d)
  let s := i1ScaleMobiusInv a d α β z
  let L := a+α*s
  let M := d+β*s
  let y := i1FourRatioElectron w z
  let J := i1FourRatioJacob w z
  let B := |i1RatioDenominator (w 1) (w 2) z|/(2*(i1AdjacentGap w)^2*(z-1))
  have hA := hw 0
  have hp := hw 1
  have hq := hw 2
  have hA' := sub_pos.mpr hA.2
  have hp' := sub_pos.mpr hp.2
  have hq' := sub_pos.mpr hq.2
  have ha : 0 < a := mul_pos hA.1 hp.1
  have hb : 0 < b := mul_pos hA.1 hp'
  have hc : 0 < c := mul_pos hA' hq'
  have hd : 0 < d := mul_pos hA' hq.1
  obtain ⟨hs,hLM,hB,hC⟩ := i1AdjacentRatioWeightedResidues hw hz hz₁ hi
  change 0 < s at hs
  change L ≠ M at hLM
  change J/(2*L^2*(L-M)) = B/z^2 at hB
  change J/(2*M^2*(L-M)) = B at hC
  have hy : y = i1ScaleAmplitudePoint s a b c d := by
    change i1UnitElectronSection (i1AdjacentPairMap (Fin.cons s w)) = _
    have h₀ : @Fin.cons 3 (fun _ => ℝ) s w 0 = s := rfl
    have h₁ : @Fin.cons 3 (fun _ => ℝ) s w 1 = w 0 := rfl
    have h₂ : @Fin.cons 3 (fun _ => ℝ) s w 2 = w 1 := rfl
    have h₃ : @Fin.cons 3 (fun _ => ℝ) s w 3 = w 2 := rfl
    funext i
    fin_cases i <;> simp [i1AdjacentPairMap, i1UnitElectronSection, i1ScaleAmplitudePoint,
      a,b,c,d,v,i1AdjacentAmplitudes,h₀,h₁,h₂,h₃]
    all_goals ring
  have hscale := i1FourPhotonClosed_scaleGroups hs ha hb hc hd hLM
  change s^3*i1FourPhotonClosed (i1ScaleAmplitudePoint s a b c d) = _ at hscale
  rw [← hy] at hscale
  change s^3*i1FourPhotonClosed y = i1FourPhotonG y 0/(2*L^2*(L-M)) -
    i1FourPhotonG y 1/(2*M^2*(L-M))+s^3*i1FourPhotonDoubleSum y at hscale
  let R := |a*β-d*α|/(z*β-α)^2
  change R*(s^3*w 0*(1-w 0)*i1LastPhotonGrouped y) =
    B*(i1FourPhotonG y 0/z^2-i1FourPhotonG y 1)+J*s^3*i1FourPhotonDoubleSum y
  rw [← he, show R*(s^3*w 0*(1-w 0)*i1FourPhotonClosed y) =
    J*(s^3*i1FourPhotonClosed y) by
      change R*(s^3*w 0*(1-w 0)*i1FourPhotonClosed y) =
        (w 0*(1-w 0)*R)*(s^3*i1FourPhotonClosed y)
      ring, hscale]
  rw [mul_add J, mul_sub J]
  have E (x D : ℝ) : J*(x/D) = (J/D)*x := by ring
  have E₀ : J*(i1FourPhotonG y 0/(2*L^2*(L-M))) =
      (B/z^2)*i1FourPhotonG y 0 := (E _ _).trans (congrArg (· * i1FourPhotonG y 0) hB)
  have E₁ : J*(i1FourPhotonG y 1/(2*M^2*(L-M))) = B*i1FourPhotonG y 1 :=
    (E _ _).trans (congrArg (· * i1FourPhotonG y 1) hC)
  rw [E₀,E₁]
  ring

/-- The physical period has the regrouped density in the innermost adjacent fraction. -/
theorem i1PInt_zero_eq_fourRatioPeriod :
    i1PInt 0 = -((∫ z in Ioi (0 : ℝ), ∫ v in i1AdjacentPQBox,
      ∫ A in i1AdjacentFractionInterval (v 0) (v 1) z,
        i1FourRatioDensity (Fin.cons A v) z : ℝ) : ℂ) := by
  have h := ae_i1AdjacentFractionPeriod
    (ae_i1AdjacentRatioPullback ae_i1AdjacentFourPhoton_eq_grouped)
  rw [i1PInt_zero_eq_adjacentFractionPeriod]
  congr 2
  apply integral_congr_ae
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 1)] with z hz hz₀ hz₁
  apply integral_congr_ae
  have hPQ : MeasurableSet i1AdjacentPQBox := by
    rw [show i1AdjacentPQBox = Set.pi univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) by
      ext w
      simp [i1AdjacentPQBox, Set.mem_pi]]
    exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)
  filter_upwards [hz, ae_restrict_mem hPQ] with v hv hvPQ
  apply integral_congr_ae
  have hA : MeasurableSet (i1AdjacentFractionInterval (v 0) (v 1) z) := by
    unfold i1AdjacentFractionInterval
    split_ifs
    all_goals first | exact measurableSet_Ioo | exact MeasurableSet.empty
  filter_upwards [hv, ae_restrict_mem hA] with A he hmem
  obtain ⟨hshape,hi⟩ := i1AdjacentFractionInterval_mem hvPQ hz₀ hmem
  exact i1FourRatioDensity_eq hshape hz₀ hz₁ hi (he hi)

end QED.ThreeLoopE

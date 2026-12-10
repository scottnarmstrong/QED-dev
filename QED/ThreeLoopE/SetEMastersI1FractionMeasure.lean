/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1RatioGroups
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute integrability on the physical adjacent-fraction fibers

Fubini in ratio and shape coordinates gives integrable shape slices.
Splitting off the first shape coordinate then yields the required
fiber integrability in the fraction variables.
-/

public section

open Set Filter MeasureTheory

namespace QED.ThreeLoopE

private def i1FractionMeasureSplit : ((Fin 2 → ℝ) × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

private theorem i1FractionMeasureSplit_apply (z : (Fin 2 → ℝ) × ℝ) :
    i1FractionMeasureSplit z = Fin.cons z.2 z.1 := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem i1FractionMeasureSplit_preserving : MeasurePreserving i1FractionMeasureSplit :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _).comp
    Measure.measurePreserving_swap

private theorem i1FractionMeasureSplit_preimage :
    i1FractionMeasureSplit ⁻¹' i1AdjacentShapeBox = i1AdjacentPQBox ×ˢ Ioo (0 : ℝ) 1 := by
  ext z
  rw [mem_preimage, i1FractionMeasureSplit_apply]
  constructor
  · intro h
    exact ⟨fun i => h i.succ,h 0⟩
  · rintro ⟨hp,hA⟩ i
    cases i using Fin.cases with
    | zero => exact hA
    | succ i => exact hp i

private theorem i1FractionSlice_measurable (p q z : ℝ) :
    MeasurableSet (i1AdjacentFractionInterval p q z) := by
  unfold i1AdjacentFractionInterval
  split_ifs
  all_goals first | exact measurableSet_Ioo | exact MeasurableSet.empty

/-- Almost every physical fraction fiber is absolutely integrable. -/
theorem ae_integrableOn_i1FourRatioFraction :
    ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ v ∂volume.restrict i1AdjacentPQBox,
      IntegrableOn (fun A => i1FourRatioDensity (Fin.cons A v) z)
        (i1AdjacentFractionInterval (v 0) (v 1) z) := by
  let P (wz : (Fin 3 → ℝ) × ℝ) : Prop :=
    wz ∈ i1AdjacentRatioDomain → i1FourPhotonClosed (i1FourRatioElectron wz.1 wz.2) =
      i1LastPhotonGrouped (i1FourRatioElectron wz.1 wz.2)
  have he := ae_i1AdjacentFractionPeriod (P := P)
    (ae_i1AdjacentRatioPullback ae_i1AdjacentFourPhoton_eq_grouped)
  have hPQ : MeasurableSet i1AdjacentPQBox := by
    rw [show i1AdjacentPQBox = Set.pi univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) by
      ext w
      simp [i1AdjacentPQBox, Set.mem_pi]]
    exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)
  filter_upwards [ae_restrict_of_ae integrable_i1AdjacentRatioExtended.prod_left_ae,he,
    ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 1)] with z hz hV hz₀ hz₁
  let f (w : Fin 3 → ℝ) := i1AdjacentRatioExtended (w,z)
  have hf : IntegrableOn f i1AdjacentShapeBox := hz
  have hp := i1FractionMeasureSplit_preserving
  have hi := (hp.integrableOn_comp_preimage i1FractionMeasureSplit.measurableEmbedding).mpr hf
  rw [i1FractionMeasureSplit_preimage, Measure.volume_eq_prod, IntegrableOn,
    ← Measure.prod_restrict] at hi
  filter_upwards [hi.prod_right_ae,hV,ae_restrict_mem hPQ] with v hv hE hv'
  let I := i1AdjacentFractionInterval (v 0) (v 1) z
  have hins : I ⊆ Ioo (0 : ℝ) 1 := fun _ h =>
    (i1AdjacentFractionInterval_mem hv' hz₀ h).1 0
  have hj : IntegrableOn (fun A => i1AdjacentRatioExtended (Fin.cons A v,z)) I := by
    have H : IntegrableOn (fun A => i1AdjacentRatioExtended (Fin.cons A v,z)) (Ioo 0 1) := by
      simpa only [Function.comp_apply,i1FractionMeasureSplit_apply,f,IntegrableOn] using hv
    exact H.mono_set hins
  apply hj.congr
  filter_upwards [hE,ae_restrict_mem (i1FractionSlice_measurable (v 0) (v 1) z)] with A hE hA
  obtain ⟨hw,hzA⟩ := i1AdjacentFractionInterval_mem hv' hz₀ hA
  have hzA' : ((Fin.cons A v),z) ∈ i1AdjacentRatioDomain := hzA
  change i1AdjacentRatioDomain.indicator (fun x => i1AdjacentRatioDensity x.1 x.2)
    (Fin.cons A v,z) = _
  rw [Set.indicator_of_mem hzA']
  exact i1FourRatioDensity_eq hw hz₀ hz₁ hzA (hE hzA')

end QED.ThreeLoopE

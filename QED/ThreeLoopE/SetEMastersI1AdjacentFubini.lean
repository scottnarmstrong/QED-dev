/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AdjacentMeasurable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Changing the order of scale ratio and shape integration

Absolute integrability in the ratio chart follows from the radial change
of variables applied to the absolute value of each radial slice.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE

private def i1RatioSplit : ((Fin 3 → ℝ) × ℝ) ≃ᵐ (Fin 4 → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

private theorem i1RatioSplit_apply (z : (Fin 3 → ℝ) × ℝ) :
    i1RatioSplit z = Fin.cons z.2 z.1 := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem i1RatioSplit_measurePreserving : MeasurePreserving i1RatioSplit :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm _).comp
    Measure.measurePreserving_swap

private theorem preimage_i1RatioSplit :
    i1RatioSplit ⁻¹' i1AdjacentPairBox = i1AdjacentShapeBox ×ˢ Ioi (0 : ℝ) := by
  ext z
  rw [mem_preimage, i1RatioSplit_apply]
  change (0 < z.2 ∧ z.1 0 ∈ Ioo (0:ℝ) 1 ∧ z.1 1 ∈ Ioo (0:ℝ) 1 ∧
    z.1 2 ∈ Ioo (0:ℝ) 1) ↔ (∀ i, z.1 i ∈ Ioo (0:ℝ) 1) ∧ 0 < z.2
  constructor
  · intro h
    refine ⟨fun i => ?_,h.1⟩
    fin_cases i
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · intro h
    exact ⟨h.2,h.1 0,h.1 1,h.1 2⟩

private theorem integrable_i1AdjacentPairProduct :
    Integrable (fun z : (Fin 3 → ℝ) × ℝ => i1AdjacentPairDensity (Fin.cons z.2 z.1))
      ((volume.restrict i1AdjacentShapeBox).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hI : IntegrableOn i1AdjacentPairDensity i1AdjacentPairBox :=
    (i1AdjacentPair_change _ integrableOn_i1UnitElectronPeriod).1
  have hp := (i1RatioSplit_measurePreserving.integrableOn_comp_preimage
    i1RatioSplit.measurableEmbedding).mpr hI
  rw [preimage_i1RatioSplit, Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hp
  have E : i1AdjacentPairDensity ∘ i1RatioSplit =
      (fun z : (Fin 3 → ℝ) × ℝ => i1AdjacentPairDensity (Fin.cons z.2 z.1)) := by
    funext z
    exact congrArg i1AdjacentPairDensity (i1RatioSplit_apply z)
  rwa [E] at hp

/-- The domain of the Möbius chart inside the product of shapes and ratios. -/
@[expose] def i1AdjacentRatioDomain : Set ((Fin 3 → ℝ) × ℝ) :=
  {z | z.2 ∈ i1AdjacentRatioInterval z.1}

/-- The ratio domain is measurable in the product. -/
theorem measurableSet_i1AdjacentRatioDomain : MeasurableSet i1AdjacentRatioDomain := by
  have ha (i : Fin 4) : Measurable (fun z : (Fin 3 → ℝ) × ℝ => i1AdjacentAmplitudes z.1 i) := by
    fin_cases i <;> simp [i1AdjacentAmplitudes] <;> fun_prop
  let l (z : (Fin 3 → ℝ) × ℝ) := i1AdjacentAmplitudes z.1 0 / i1AdjacentAmplitudes z.1 3
  let r (z : (Fin 3 → ℝ) × ℝ) := i1AdjacentAmplitudes z.1 2 *
    (i1AdjacentAmplitudes z.1 0+i1AdjacentAmplitudes z.1 1) /
    (i1AdjacentAmplitudes z.1 1*(i1AdjacentAmplitudes z.1 2+i1AdjacentAmplitudes z.1 3))
  have hl : Measurable l := (ha 0).div (ha 3)
  have hr : Measurable r := ((ha 2).mul ((ha 0).add (ha 1))).div
    ((ha 1).mul ((ha 2).add (ha 3)))
  exact (measurableSet_lt (hl.min hr) measurable_snd).inter
    (measurableSet_lt measurable_snd (hl.max hr))

/-- The Möbius density extended by zero to the entire ratio axis. -/
@[expose] noncomputable def i1AdjacentRatioExtended (z : (Fin 3 → ℝ) × ℝ) : ℝ :=
  i1AdjacentRatioDomain.indicator (fun z => i1AdjacentRatioDensity z.1 z.2) z

private theorem measurableSet_i1AdjacentRatioInterval (w : Fin 3 → ℝ) :
    MeasurableSet (i1AdjacentRatioInterval w) :=
  measurableSet_Ioo

private theorem i1AdjacentRatioExtended_apply (w : Fin 3 → ℝ) (z : ℝ) :
    i1AdjacentRatioExtended (w,z) = (i1AdjacentRatioInterval w).indicator
      (i1AdjacentRatioDensity w) z := by
  rfl

private theorem i1AdjacentMobius_data {w : Fin 3 → ℝ} (hw : w ∈ i1AdjacentShapeBox)
    (hg : i1AdjacentGap w ≠ 0) :
    let v := i1AdjacentAmplitudes w
    0 < v 3 ∧ 0 < v 1*(v 2+v 3) ∧
      v 0*(v 1*(v 2+v 3))-v 3*(v 2*(v 0+v 1)) ≠ 0 := by
  let v := i1AdjacentAmplitudes w
  have wA := hw 0
  have wp := hw 1
  have wq := hw 2
  have hA₀ : 0 < w 0 := wA.1
  have hp₀ : 0 < w 1 := wp.1
  have hq₀ : 0 < w 2 := wq.1
  have hA := sub_pos.mpr wA.2
  have hp := sub_pos.mpr wp.2
  have hq := sub_pos.mpr wq.2
  refine ⟨by simp [i1AdjacentAmplitudes]; positivity,
    by simp [i1AdjacentAmplitudes]; positivity,?_⟩
  have h : v 0*(v 1*(v 2+v 3))-v 3*(v 2*(v 0+v 1)) =
      w 0*(1-w 0)*i1AdjacentGap w := by
    simp [v,i1AdjacentAmplitudes,i1AdjacentGap]
    ring
  change v 0*(v 1*(v 2+v 3))-v 3*(v 2*(v 0+v 1)) ≠ 0
  rw [h]
  exact mul_ne_zero (mul_pos hA₀ hA).ne' hg

/-- The extended physical ratio density is absolutely integrable in the product chart. -/
theorem integrable_i1AdjacentRatioExtended :
    Integrable i1AdjacentRatioExtended ((volume.restrict i1AdjacentShapeBox).prod volume) := by
  have hm : AEStronglyMeasurable i1AdjacentRatioExtended
      ((volume.restrict i1AdjacentShapeBox).prod volume) :=
    (measurable_i1AdjacentRatioDensity.indicator
      measurableSet_i1AdjacentRatioDomain).aestronglyMeasurable
  apply (integrable_prod_iff hm).2
  let f (z : (Fin 3 → ℝ) × ℝ) := i1AdjacentPairDensity (Fin.cons z.2 z.1)
  have hf : Integrable f ((volume.restrict i1AdjacentShapeBox).prod
      (volume.restrict (Ioi (0 : ℝ)))) := integrable_i1AdjacentPairProduct
  constructor
  · filter_upwards [hf.prod_right_ae, ae_i1AdjacentGap_ne,
      ae_restrict_mem measurableSet_i1AdjacentShapeBox] with w hI hg hw
    obtain ⟨hd,hβ,hΔ⟩ := i1AdjacentMobius_data hw hg
    have E : (fun z => i1AdjacentRatioExtended (w,z)) =
        (i1AdjacentRatioInterval w).indicator (i1AdjacentRatioDensity w) :=
      funext (i1AdjacentRatioExtended_apply w)
    rw [E, integrable_indicator_iff (measurableSet_i1AdjacentRatioInterval w)]
    exact (i1ScaleMobius_integral hd hβ hΔ
      (fun s => i1AdjacentPairDensity (Fin.cons s w))).1.mp hI
  · refine hf.integral_norm_prod_left.congr ?_
    filter_upwards [ae_i1AdjacentGap_ne,
      ae_restrict_mem measurableSet_i1AdjacentShapeBox] with w hg hw
    obtain ⟨hd,hβ,hΔ⟩ := i1AdjacentMobius_data hw hg
    have E : (fun z => ‖i1AdjacentRatioExtended (w,z)‖) =
        (i1AdjacentRatioInterval w).indicator (fun z => ‖i1AdjacentRatioDensity w z‖) := by
      funext z
      rw [i1AdjacentRatioExtended_apply, norm_indicator_eq_indicator_norm]
    rw [E, integral_indicator (measurableSet_i1AdjacentRatioInterval w)]
    have H := (i1ScaleMobius_integral hd hβ hΔ
      (fun s => ‖i1AdjacentPairDensity (Fin.cons s w)‖)).2
    rw [H]
    apply integral_congr_ae
    filter_upwards with z
    let v := i1AdjacentAmplitudes w
    let a := v 0
    let d := v 3
    let α := v 2*(v 0+v 1)
    let β := v 1*(v 2+v 3)
    let K := |a*β-d*α|/(z*β-α)^2
    let g := i1AdjacentPairDensity (Fin.cons (i1ScaleMobiusInv a d α β z) w)
    change K*‖g‖ = ‖K*g‖
    have hK : 0 ≤ K := div_nonneg (abs_nonneg _) (sq_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg hK]

/-- Reorder the physical period with the scale ratio the outer variable. -/
theorem i1PInt_zero_eq_reorderedRatioPeriod :
    i1PInt 0 = -((∫ z, ∫ w in i1AdjacentShapeBox, i1AdjacentRatioExtended (w,z) : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_adjacentRatioPeriod]
  congr 2
  have H := integral_integral_swap (f := fun w z => i1AdjacentRatioExtended (w,z))
    integrable_i1AdjacentRatioExtended
  rw [← H]
  apply integral_congr_ae
  filter_upwards with w
  have E : (fun z => i1AdjacentRatioExtended (w,z)) =
      (i1AdjacentRatioInterval w).indicator (i1AdjacentRatioDensity w) :=
    funext (i1AdjacentRatioExtended_apply w)
  rw [E, integral_indicator (measurableSet_i1AdjacentRatioInterval w)]

/-- The inverse ratio chart returns scale followed by the three shape fractions. -/
@[expose] noncomputable def i1AdjacentRatioPoint (v : (Fin 3 → ℝ) × ℝ) : Fin 4 → ℝ :=
  let w := i1AdjacentAmplitudes v.1
  let α := w 2*(w 0+w 1)
  let β := w 1*(w 2+w 3)
  Fin.cons (i1ScaleMobiusInv (w 0) (w 3) α β v.2) v.1

private theorem measurable_i1AdjacentRatioPoint : Measurable i1AdjacentRatioPoint := by
  have ha (i : Fin 4) : Measurable (fun z : (Fin 3 → ℝ) × ℝ => i1AdjacentAmplitudes z.1 i) := by
    fin_cases i <;> simp [i1AdjacentAmplitudes] <;> fun_prop
  have hα := (ha 2).mul ((ha 0).add (ha 1))
  have hβ := (ha 1).mul ((ha 2).add (ha 3))
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero =>
    exact ((ha 0).sub (measurable_snd.mul (ha 3))).div ((measurable_snd.mul hβ).sub hα)
  | succ i => exact (measurable_pi_apply i).comp measurable_fst

private theorem ae_i1AdjacentPairProduct {P : (Fin 4 → ℝ) → Prop}
    (h : ∀ᵐ w ∂volume.restrict i1AdjacentPairBox, P w) :
    ∀ᵐ w ∂volume.restrict i1AdjacentShapeBox, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      P (Fin.cons s w) := by
  rw [← i1RatioSplit_measurePreserving.map_eq, i1RatioSplit.restrict_map,
    preimage_i1RatioSplit, Measure.volume_eq_prod, ← Measure.prod_restrict,
    i1RatioSplit.measurableEmbedding.ae_map_iff] at h
  have H := Measure.ae_ae_of_ae_prod h
  simpa only [i1RatioSplit_apply] using H

private theorem ae_i1ScaleMobius_preimage {a d α β : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hΔ : a*β-d*α ≠ 0) {u : Set ℝ}
    (hu : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∉ u) :
    let I := Ioo (min (a/d) (α/β)) (max (a/d) (α/β))
    ∀ᵐ z ∂volume.restrict I, i1ScaleMobiusInv a d α β z ∉ u := by
  let I := Ioo (min (a/d) (α/β)) (max (a/d) (α/β))
  let f : ℝ → ℝ := u.indicator (fun _ => 1)
  have he : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] (0 : ℝ → ℝ) := by
    filter_upwards [hu] with s h
    exact indicator_of_notMem h _
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := (integrable_zero _ _ _).congr he.symm
  let D (z : ℝ) := |a*β-d*α|/(z*β-α)^2
  let g (z : ℝ) := D z*f (i1ScaleMobiusInv a d α β z)
  have H := i1ScaleMobius_integral hd hβ hΔ f
  have hg : IntegrableOn g I := H.1.mp hf
  have hz : (∫ z in I, g z) = 0 := by
    rw [← H.2, integral_congr_ae he]
    simp
  have hn : 0 ≤ g := by
    intro z
    exact mul_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  have h := (integral_eq_zero_iff_of_nonneg hn hg).mp hz
  change ∀ᵐ z ∂volume.restrict I, i1ScaleMobiusInv a d α β z ∉ u
  filter_upwards [h, ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with z hz hzI
  have hD : 0 < D z := by
    apply div_pos (abs_pos.mpr hΔ)
    apply sq_pos_of_ne_zero
    intro h
    have hz' : z = α/β := (eq_div_iff hβ.ne').mpr (sub_eq_zero.mp h)
    subst z
    rcases le_total (a/d) (α/β) with h | h
    · exact lt_irrefl _ (by simpa only [max_eq_right h] using hzI.2)
    · exact lt_irrefl _ (by simpa only [min_eq_right h] using hzI.1)
  have Hf : f (i1ScaleMobiusInv a d α β z) = 0 := (mul_eq_zero.mp hz).resolve_left hD.ne'
  intro hmem
  rw [show f (i1ScaleMobiusInv a d α β z) = 1 from indicator_of_mem hmem _] at Hf
  exact one_ne_zero Hf

/-- Almost-everywhere properties on the adjacent-pair measure pull back to the ratio domain. -/
theorem ae_i1AdjacentRatioPullback {P : (Fin 4 → ℝ) → Prop}
    (hP : ∀ᵐ w ∂volume.restrict i1AdjacentPairBox, P w) :
    ∀ᵐ z ∂(volume.restrict i1AdjacentShapeBox).prod volume,
      z ∈ i1AdjacentRatioDomain → P (i1AdjacentRatioPoint z) := by
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have H : ∀ᵐ w ∂volume.restrict i1AdjacentPairBox, w ∉ N := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hn
  have hmeas : MeasurableSet {z | z ∈ i1AdjacentRatioDomain → i1AdjacentRatioPoint z ∉ N} := by
    simp only [imp_iff_not_or]
    exact measurableSet_i1AdjacentRatioDomain.compl.union
      (measurable_i1AdjacentRatioPoint hm.compl)
  refine ((Measure.ae_prod_iff_ae_ae hmeas).2 ?_).mono ?_
  · filter_upwards [ae_i1AdjacentPairProduct H, ae_i1AdjacentGap_ne,
      ae_restrict_mem measurableSet_i1AdjacentShapeBox] with w hw hg hw'
    obtain ⟨hd,hβ,hΔ⟩ := i1AdjacentMobius_data hw' hg
    let u : Set ℝ := {s | Fin.cons s w ∈ N}
    have hu : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), s ∉ u := hw
    have E := ae_i1ScaleMobius_preimage hd hβ hΔ hu
    have K : ∀ᵐ z ∂volume.restrict (i1AdjacentRatioInterval w),
        i1AdjacentRatioPoint (w,z) ∉ N := E
    exact (ae_restrict_iff' (measurableSet_i1AdjacentRatioInterval w)).mp K
  · intro z hz hmem
    by_contra hf
    exact hz hmem (hN hf)

end QED.ThreeLoopE

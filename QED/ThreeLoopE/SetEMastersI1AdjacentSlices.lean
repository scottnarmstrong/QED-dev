/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AdjacentRegion
public import QED.ThreeLoopE.SetEMastersI1AdjacentFubini
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Innermost pair-fraction integration at fixed ratio

Fubini places the remaining fraction in one of two intervals. This
avoids crossing the zero of the gap when integrating by parts.
-/

public section

open MeasureTheory Set

namespace QED.ThreeLoopE

/-- Domain of the two fractions p and q. -/
@[expose] def i1AdjacentPQBox : Set (Fin 2 → ℝ) :=
  {v | ∀ i, v i ∈ Ioo (0 : ℝ) 1}

private theorem measurableSet_i1AdjacentPQBox : MeasurableSet i1AdjacentPQBox := by
  rw [show i1AdjacentPQBox = Set.pi univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) by
    ext w
    simp [i1AdjacentPQBox, Set.mem_pi]]
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)

/-- Interval of the first fraction at fixed ratio and the other fractions. -/
@[expose] noncomputable def i1AdjacentFractionInterval (p q z : ℝ) : Set ℝ :=
  if i1AdjacentRatioInfinity p q < z then Ioo (i1AdjacentRatioThreshold p q z) 1
  else if z < i1AdjacentRatioInfinity p q then Ioo 0 (i1AdjacentRatioThreshold p q z)
  else ∅

private theorem i1AdjacentRatioThreshold_mem {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) : i1AdjacentRatioThreshold (v 0) (v 1) z ∈ Ioo 0 1 := by
  have hp : 0 < v 0 := (hv 0).1
  have hq : 0 < v 1 := (hv 1).1
  have hd : 0 < v 0+z*v 1 := add_pos hp (mul_pos hz hq)
  exact ⟨div_pos (mul_pos hz hq) hd, (div_lt_one hd).2 (by linarith)⟩

private theorem i1AdjacentFractionInterval_inter {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) :
    Ioo (0 : ℝ) 1 ∩ {A | z ∈ i1AdjacentRatioInterval (Fin.cons A v)} =
      i1AdjacentFractionInterval (v 0) (v 1) z := by
  let R := i1AdjacentRatioInfinity (v 0) (v 1)
  let T := i1AdjacentRatioThreshold (v 0) (v 1) z
  have hT : T ∈ Ioo 0 1 := i1AdjacentRatioThreshold_mem hv hz
  have hshape {A : ℝ} (hA : A ∈ Ioo 0 1) : Fin.cons A v ∈ i1AdjacentShapeBox := by
    intro i
    cases i using Fin.cases with
    | zero => exact hA
    | succ i => exact hv i
  have H (A : ℝ) (hA : A ∈ Ioo 0 1) :
      z ∈ i1AdjacentRatioInterval (Fin.cons A v) ↔ (R < z ∧ T < A) ∨ (z < R ∧ A < T) :=
    i1AdjacentRatioInterval_iff (hshape hA) hz
  unfold i1AdjacentFractionInterval
  rcases lt_trichotomy R z with h | h | h
  · rw [ite_eq_left h]
    ext A
    constructor
    · rintro ⟨hA,hzA⟩
      rcases (H A hA).1 hzA with hh | hh
      · exact ⟨hh.2,hA.2⟩
      · exact (not_lt_of_ge h.le hh.1).elim
    · intro hA
      have hh : A ∈ Ioo (0 : ℝ) 1 := ⟨hT.1.trans hA.1,hA.2⟩
      exact ⟨hh,(H A hh).2 (Or.inl ⟨h,hA.1⟩)⟩
  · have hn : ¬R < z := by rw [h]; exact lt_irrefl z
    have hm : ¬z < R := by rw [h]; exact lt_irrefl z
    rw [ite_eq_right hn,ite_eq_right hm]
    ext A
    constructor
    · rintro ⟨hA,hzA⟩
      exact ((H A hA).1 hzA).elim (fun k => (hn k.1).elim) (fun k => (hm k.1).elim)
    · exact False.elim
  · rw [ite_eq_right (not_lt_of_ge h.le),ite_eq_left h]
    ext A
    constructor
    · rintro ⟨hA,hzA⟩
      rcases (H A hA).1 hzA with hh | hh
      · exact (not_lt_of_ge h.le hh.1).elim
      · exact ⟨hA.1,hh.2⟩
    · intro hA
      have hh : A ∈ Ioo (0 : ℝ) 1 := ⟨hA.1,hA.2.trans hT.2⟩
      exact ⟨hh,(H A hh).2 (Or.inr ⟨h,hA.2⟩)⟩

private def i1RatioPQSplit : ((Fin 2 → ℝ) × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm

private theorem i1RatioPQSplit_apply (z : (Fin 2 → ℝ) × ℝ) :
    i1RatioPQSplit z = Fin.cons z.2 z.1 := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem i1RatioPQSplit_measurePreserving : MeasurePreserving i1RatioPQSplit :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _).comp
    Measure.measurePreserving_swap

private theorem i1RatioPQSplit_preimage :
    i1RatioPQSplit ⁻¹' i1AdjacentShapeBox = i1AdjacentPQBox ×ˢ Ioo (0 : ℝ) 1 := by
  ext z
  rw [mem_preimage, i1RatioPQSplit_apply]
  constructor
  · intro h
    exact ⟨fun i => h i.succ,h 0⟩
  · rintro ⟨hp,hA⟩ i
    cases i using Fin.cases with
    | zero => exact hA
    | succ i => exact hp i

private theorem i1RatioPositive {w : Fin 3 → ℝ} (hw : w ∈ i1AdjacentShapeBox)
    {z : ℝ} (hz : z ∈ i1AdjacentRatioInterval w) : 0 < z := by
  have hA := hw 0
  have hp := hw 1
  have hq := hw 2
  have h0 : 0 < w 0 := hA.1
  have h1 : 0 < w 1 := hp.1
  have h2 : 0 < w 2 := hq.1
  have h3 := sub_pos.mpr hA.2
  have h4 := sub_pos.mpr hp.2
  have h5 := sub_pos.mpr hq.2
  let v := i1AdjacentAmplitudes w
  have E : 0 < v 0/v 3 := by simp [v,i1AdjacentAmplitudes]; positivity
  have H : 0 < v 2*(v 0+v 1)/(v 1*(v 2+v 3)) := by
    simp [v,i1AdjacentAmplitudes]
    positivity
  exact (lt_min E H).trans hz.1

/-- Scale ratio and the two fractions may be fixed while integrating the first fraction. -/
theorem i1PInt_zero_eq_adjacentFractionPeriod :
    i1PInt 0 = -((∫ z in Ioi (0 : ℝ), ∫ v in i1AdjacentPQBox,
      ∫ A in i1AdjacentFractionInterval (v 0) (v 1) z,
        i1AdjacentRatioDensity (Fin.cons A v) z : ℝ) : ℂ) := by
  rw [i1PInt_zero_eq_reorderedRatioPeriod]
  congr 2
  let F (z : ℝ) := ∫ w in i1AdjacentShapeBox, i1AdjacentRatioExtended (w,z)
  have he : (Ioi (0 : ℝ)).indicator F = F := by
    funext z
    by_cases hz : 0 < z
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz)]
      symm
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro w hw
      apply Set.indicator_of_notMem
      intro h
      exact hz (i1RatioPositive hw h)
  change (∫ z, F z) = _
  rw [← he, integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae integrable_i1AdjacentRatioExtended.prod_left_ae,
    ae_restrict_mem measurableSet_Ioi] with z hF hz
  let f (w : Fin 3 → ℝ) := i1AdjacentRatioExtended (w,z)
  have hp := i1RatioPQSplit_measurePreserving
  have hi := (hp.integrableOn_comp_preimage i1RatioPQSplit.measurableEmbedding).mpr hF
  have ht := hp.setIntegral_preimage_emb i1RatioPQSplit.measurableEmbedding f i1AdjacentShapeBox
  rw [i1RatioPQSplit_preimage, Measure.volume_eq_prod] at hi ht
  change (∫ w in i1AdjacentShapeBox, f w) = _
  rw [← ht]
  change (∫ x in i1AdjacentPQBox ×ˢ Ioo 0 1, (f ∘ i1RatioPQSplit) x
    ∂(volume.prod volume)) = _
  change IntegrableOn (f ∘ i1RatioPQSplit) _ _ at hi
  rw [setIntegral_prod _ hi]
  apply setIntegral_congr_fun measurableSet_i1AdjacentPQBox
  intro v hv
  have H : (fun A => (f ∘ i1RatioPQSplit) (v,A)) =
      {A | z ∈ i1AdjacentRatioInterval (Fin.cons A v)}.indicator
        (fun A => i1AdjacentRatioDensity (Fin.cons A v) z) := by
    funext A
    rw [Function.comp_apply, i1RatioPQSplit_apply]
    rfl
  have hs : MeasurableSet {A | z ∈ i1AdjacentRatioInterval (Fin.cons A v)} := by
    change MeasurableSet ((fun A => (@Fin.cons 2 (fun _ => ℝ) A v,z)) ⁻¹' i1AdjacentRatioDomain)
    have h : Measurable (fun A : ℝ => (@Fin.cons 2 (fun _ => ℝ) A v,z)) := by
      refine Measurable.prodMk ?_ measurable_const
      apply Measurable.of_eval
      intro i
      cases i using Fin.cases with
      | zero => exact measurable_id
      | succ i => exact measurable_const
    exact h measurableSet_i1AdjacentRatioDomain
  change (∫ A in Ioo (0 : ℝ) 1, (f ∘ i1RatioPQSplit) (v,A)) = _
  rw [H, setIntegral_indicator hs, i1AdjacentFractionInterval_inter hv hz]

/-- Membership in a fraction interval supplies both physical shape and ratio conditions. -/
theorem i1AdjacentFractionInterval_mem {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {A z : ℝ} (hz : 0 < z) (hA : A ∈ i1AdjacentFractionInterval (v 0) (v 1) z) :
    Fin.cons A v ∈ i1AdjacentShapeBox ∧ z ∈ i1AdjacentRatioInterval (Fin.cons A v) := by
  rw [← i1AdjacentFractionInterval_inter hv hz] at hA
  refine ⟨?_,hA.2⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hA.1
  | succ i => exact hv i

/-- Almost-everywhere properties in the product ratio chart persist in fraction order. -/
theorem ae_i1AdjacentFractionPeriod
    {P : ((Fin 3 → ℝ) × ℝ) → Prop}
    (hP : ∀ᵐ w ∂(volume.restrict i1AdjacentShapeBox).prod volume, P w) :
    ∀ᵐ z ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ v ∂volume.restrict i1AdjacentPQBox,
      ∀ᵐ A ∂volume.restrict (i1AdjacentFractionInterval (v 0) (v 1) z), P (Fin.cons A v,z) := by
  have H := hP
  let E : (ℝ × (Fin 3 → ℝ)) ≃ᵐ ((Fin 3 → ℝ) × ℝ) := MeasurableEquiv.prodComm
  have hE : MeasurePreserving E ((volume : Measure ℝ).prod
      (volume.restrict i1AdjacentShapeBox)) ((volume.restrict i1AdjacentShapeBox).prod volume) :=
    Measure.measurePreserving_swap
  rw [← hE.map_eq, E.measurableEmbedding.ae_map_iff] at H
  change ∀ᵐ w ∂(volume : Measure ℝ).prod (volume.restrict i1AdjacentShapeBox),
    P (w.2,w.1) at H
  have HE := Measure.ae_ae_of_ae_prod H
  filter_upwards [ae_restrict_of_ae HE, ae_restrict_mem measurableSet_Ioi] with z hZ hz
  change ∀ᵐ w ∂volume.restrict i1AdjacentShapeBox, P (w,z) at hZ
  rw [← i1RatioPQSplit_measurePreserving.map_eq, i1RatioPQSplit.restrict_map,
    i1RatioPQSplit_preimage, Measure.volume_eq_prod, ← Measure.prod_restrict,
    i1RatioPQSplit.measurableEmbedding.ae_map_iff] at hZ
  filter_upwards [Measure.ae_ae_of_ae_prod hZ,
    ae_restrict_mem measurableSet_i1AdjacentPQBox] with v hV hv
  have hsub : i1AdjacentFractionInterval (v 0) (v 1) z ⊆ Ioo (0 : ℝ) 1 := by
    rw [← i1AdjacentFractionInterval_inter hv hz]
    exact inter_subset_left
  have hh : ∀ᵐ A ∂volume.restrict (Ioo (0 : ℝ) 1), P (Fin.cons A v,z) := by
    simpa only [i1RatioPQSplit_apply] using hV
  exact ae_mono (Measure.restrict_mono hsub le_rfl) hh

end QED.ThreeLoopE

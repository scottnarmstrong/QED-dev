/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6DerivativeCoV

/-!
# Iterated integrals in the affine chart

Absolute integrability justifies putting the two fiber integrations
inside. The restrictions on the fibers depend on the outer two coordinates.
-/

public section

open MeasureTheory Set Real Filter

namespace QED.ThreeLoopE

private theorem i6_integral_pi_split {k : ℕ} (j : Fin (k + 1)) (f : (Fin (k + 1) → ℝ) → ℝ)
    (hf : Integrable f) :
    (∀ᵐ x : ℝ, Integrable (fun p : Fin k → ℝ => f (@Fin.insertNth k (fun _ => ℝ) j x p))) ∧
      (∫ p, f p) = ∫ x : ℝ, ∫ p : Fin k → ℝ, f (@Fin.insertNth k (fun _ => ℝ) j x p) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j).symm e
  have hi := (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  let G (q : ℝ × (Fin k → ℝ)) := f (e.symm q)
  change Integrable G (volume.prod volume) at hi
  refine ⟨hi.prod_right_ae, ?_⟩
  rw [← he.integral_comp' f]
  change (∫ q, G q ∂(volume.prod volume)) = _
  rw [integral_prod G hi]
  rfl

private theorem i6_integral_fin_one (f : (Fin 1 → ℝ) → ℝ) :
    (∫ p, f p) = ∫ x : ℝ, f ![x] := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he := (volume_preserving_funUnique (Fin 1) ℝ).symm e
  calc
    _ = ∫ x : ℝ, f (e.symm x) := (he.integral_comp' f).symm
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ ?_)
      intro x
      apply congrArg f
      funext i
      fin_cases i
      rfl

private theorem i6_integral_chart_nested_aux (f : (Fin 4 → ℝ) → ℝ)
    (hf : Integrable f) :
    (∫ p, f p) = ∫ w : ℝ, ∫ h : ℝ, ∫ z : ℝ, ∫ q : ℝ, f ![q, h, w, z] := by
  let a (w : ℝ) (p : Fin 3 → ℝ) := f (@Fin.insertNth 3 (fun _ => ℝ) 2 w p)
  obtain ⟨hi, hv⟩ := i6_integral_pi_split (2 : Fin 4) f hf
  rw [hv]
  apply integral_congr_ae
  filter_upwards [hi] with w hw
  change Integrable (a w) at hw
  change (∫ p, a w p) = _
  let b (h : ℝ) (p : Fin 2 → ℝ) := a w (@Fin.insertNth 2 (fun _ => ℝ) 1 h p)
  obtain ⟨hi', hv'⟩ := i6_integral_pi_split (1 : Fin 3) (a w) hw
  rw [hv']
  apply integral_congr_ae
  filter_upwards [hi'] with h hh
  change Integrable (b h) at hh
  change (∫ p, b h p) = _
  rw [(i6_integral_pi_split (1 : Fin 2) (b h) hh).2]
  congr with z
  rw [i6_integral_fin_one]
  congr with q
  unfold b a
  apply congrArg f
  funext i
  fin_cases i <;> rfl

private theorem i6_nested_remove_indicator (f : (Fin 4 → ℝ) → ℝ) :
    (∫ w : ℝ, ∫ h : ℝ, ∫ z : ℝ, ∫ q : ℝ, i6DerivDomain.indicator f ![q,h,w,z]) =
      ∫ w in Ioo (0 : ℝ) (1 / 2), ∫ h in Ioi (0 : ℝ), ∫ z in Ioo (0 : ℝ) h,
        ∫ q in Ioo w (1 - w), f ![q,h,w,z] := by
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro w
  by_cases hw : w ∈ Ioo (0 : ℝ) (1 / 2)
  · rw [indicator_of_mem hw, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae (ae_of_all _ ?_)
    intro h
    by_cases hh : h ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hh, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae (ae_of_all _ ?_)
      intro z
      by_cases hz : z ∈ Ioo (0 : ℝ) h
      · rw [indicator_of_mem hz, ← integral_indicator measurableSet_Ioo]
        apply integral_congr_ae (ae_of_all _ ?_)
        intro q
        have hmem : ![q,h,w,z] ∈ i6DerivDomain ↔ q ∈ Ioo w (1 - w) := by
          change (w ∈ Ioo (0 : ℝ) (1 / 2) ∧ q ∈ Ioo w (1 - w) ∧ z ∈ Ioo (0 : ℝ) h) ↔ _
          simp only [hw, hz, and_true, true_and]
        by_cases hq : q ∈ Ioo w (1 - w)
        · rw [indicator_of_mem (hmem.mpr hq), indicator_of_mem hq]
        · rw [indicator_of_notMem (fun hp => hq (hmem.mp hp)), indicator_of_notMem hq]
      · rw [indicator_of_notMem hz]
        have e (q : ℝ) : i6DerivDomain.indicator f ![q,h,w,z] = 0 :=
          indicator_of_notMem (fun hp => hz hp.2.2) _
        simp_rw [e, integral_zero]
    · rw [indicator_of_notMem hh]
      have e (q z : ℝ) : i6DerivDomain.indicator f ![q,h,w,z] = 0 :=
        indicator_of_notMem (fun hp => hh (hp.2.2.1.trans hp.2.2.2)) _
      simp_rw [e, integral_zero]
  · rw [indicator_of_notMem hw]
    have e (q h z : ℝ) : i6DerivDomain.indicator f ![q,h,w,z] = 0 :=
      indicator_of_notMem (fun hp => hw hp.1) _
    simp_rw [e, integral_zero]

/-- Joint absolute integrability on the chart gives the four-fold iterated integral. -/
theorem i6_integral_chart_nested (f : (Fin 4 → ℝ) → ℝ) (hf : IntegrableOn f i6DerivDomain) :
    (∫ p in i6DerivDomain, f p) =
      ∫ w in Ioo (0 : ℝ) (1 / 2), ∫ h in Ioi (0 : ℝ), ∫ z in Ioo (0 : ℝ) h,
        ∫ q in Ioo w (1 - w), f ![q,h,w,z] := by
  rw [← integral_indicator i6_derivDomain_measurable,
    i6_integral_chart_nested_aux _ (hf.integrable_indicator i6_derivDomain_measurable)]
  exact i6_nested_remove_indicator f

/-- The regulator derivative as an iterated integral over the affine chart. -/
theorem deriv_setEI6F_zero_eq_chart_nested :
    deriv setEI6F 0 =
      ((∫ w in Ioo (0 : ℝ) (1 / 2), ∫ h in Ioi (0 : ℝ), ∫ z in Ioo (0 : ℝ) h,
        ∫ q in Ioo w (1 - w), i6DerivChartKernel w q h z : ℝ) : ℂ) := by
  rw [deriv_setEI6F_zero_eq_chart, i6_integral_chart_nested _ integrableOn_i6DerivativeChart]
  rfl


private theorem i6_integrable_pi_split {k : ℕ} (j : Fin (k + 1))
    (f : (Fin (k + 1) → ℝ) → ℝ) (hf : Integrable f) :
    Integrable (fun x : ℝ => ∫ p : Fin k → ℝ, f (@Fin.insertNth k (fun _ => ℝ) j x p)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j).symm e
  have hi := (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  let G (q : ℝ × (Fin k → ℝ)) := f (e.symm q)
  change Integrable G (volume.prod volume) at hi
  exact hi.integral_prod_left

/-- The two inner integrals, contracted as a function of the outer two coordinates. -/
@[expose] noncomputable def i6ChartContract (f : (Fin 4 → ℝ) → ℝ) (w h : ℝ) : ℝ :=
  ∫ z in Ioo (0 : ℝ) h, ∫ q in Ioo w (1 - w), f ![q,h,w,z]

private theorem i6_chart_inner_remove_indicator (f : (Fin 4 → ℝ) → ℝ) {w h : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) :
    (∫ z : ℝ, ∫ q : ℝ, i6DerivDomain.indicator f ![q,h,w,z]) =
      (Ioi (0 : ℝ)).indicator (i6ChartContract f w) h := by
  by_cases hh : h ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hh, i6ChartContract, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae (ae_of_all _ ?_)
    intro z
    by_cases hz : z ∈ Ioo (0 : ℝ) h
    · rw [indicator_of_mem hz, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae (ae_of_all _ ?_)
      intro q
      have hmem : ![q,h,w,z] ∈ i6DerivDomain ↔ q ∈ Ioo w (1 - w) := by
        change (w ∈ Ioo (0 : ℝ) (1 / 2) ∧ q ∈ Ioo w (1 - w) ∧ z ∈ Ioo (0 : ℝ) h) ↔ _
        simp only [hw, hz, and_true, true_and]
      by_cases hq : q ∈ Ioo w (1 - w)
      · rw [indicator_of_mem (hmem.mpr hq), indicator_of_mem hq]
      · rw [indicator_of_notMem (fun hp => hq (hmem.mp hp)), indicator_of_notMem hq]
    · rw [indicator_of_notMem hz]
      have e (q : ℝ) : i6DerivDomain.indicator f ![q,h,w,z] = 0 :=
        indicator_of_notMem (fun hp => hz hp.2.2) _
      simp_rw [e, integral_zero]
  · rw [indicator_of_notMem hh]
    have e (q z : ℝ) : i6DerivDomain.indicator f ![q,h,w,z] = 0 :=
      indicator_of_notMem (fun hp => hh (hp.2.2.1.trans hp.2.2.2)) _
    simp_rw [e, integral_zero]

/-- Joint integrability on the chart controls both remaining integrals and almost all fibers. -/
theorem i6_integrable_chart_contract (f : (Fin 4 → ℝ) → ℝ) (hf : IntegrableOn f i6DerivDomain) :
    IntegrableOn (fun w => ∫ h in Ioi (0 : ℝ), i6ChartContract f w h) (Ioo 0 (1 / 2)) ∧
      ∀ᵐ w ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
        IntegrableOn (i6ChartContract f w) (Ioi 0) := by
  let g := i6DerivDomain.indicator f
  have hg : Integrable g := hf.integrable_indicator i6_derivDomain_measurable
  let a (w : ℝ) (p : Fin 3 → ℝ) := g (@Fin.insertNth 3 (fun _ => ℝ) 2 w p)
  let b (w h : ℝ) (p : Fin 2 → ℝ) := a w (@Fin.insertNth 2 (fun _ => ℝ) 1 h p)
  let C (w h : ℝ) := ∫ p, b w h p
  have hia : ∀ᵐ w : ℝ, Integrable (a w) := (i6_integral_pi_split (2 : Fin 4) g hg).1
  have ho : Integrable (fun w => ∫ p, a w p) := i6_integrable_pi_split (2 : Fin 4) g hg
  have he (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) (1 / 2)) (ha : Integrable (a w)) :
      C w =ᵐ[volume] (Ioi (0 : ℝ)).indicator (i6ChartContract f w) := by
    have hi := (i6_integral_pi_split (1 : Fin 3) (a w) ha).1
    filter_upwards [hi] with h hh
    change Integrable (b w h) at hh
    unfold C
    rw [(i6_integral_pi_split (1 : Fin 2) (b w h) hh).2]
    calc
      _ = ∫ z : ℝ, ∫ q : ℝ, g ![q,h,w,z] := by
        congr with z
        rw [i6_integral_fin_one]
        congr with q
        unfold b a
        apply congrArg g
        funext i
        fin_cases i <;> rfl
      _ = _ := i6_chart_inner_remove_indicator f hw
  have hia' := ae_restrict_of_ae hia (s := Ioo (0 : ℝ) (1 / 2))
  have hm := ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) (1 / 2)) measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · apply (ho.integrableOn (s := Ioo (0 : ℝ) (1 / 2))).congr
    filter_upwards [hia', hm] with w hwa hw
    rw [(i6_integral_pi_split (1 : Fin 3) (a w) hwa).2]
    change (∫ h, C w h) = _
    rw [integral_congr_ae (he w hw hwa), integral_indicator measurableSet_Ioi]
  · filter_upwards [hia', hm] with w hwa hw
    have hC : Integrable (C w) := i6_integrable_pi_split (1 : Fin 3) (a w) hwa
    exact (integrable_indicator_iff measurableSet_Ioi).mp (hC.congr (he w hw hwa))

end QED.ThreeLoopE

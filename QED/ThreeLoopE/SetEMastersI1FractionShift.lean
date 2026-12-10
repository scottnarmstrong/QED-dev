/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1AdjustedPeriod
public import QED.ThreeLoopE.SetEMastersI1FractionUnscaledLower
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Independence from the constant of the fraction primitive

The simple group itself vanishes at both ends of a physical fiber.
A change in the additive constant gives an integral of its derivative,
which contributes zero after compact exhaustion.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace QED.ThreeLoopE

/-- Add a fiberwise constant to the anchored primitive. -/
@[expose] noncomputable def i1ShiftedFractionDensity
    (v : Fin 2 → ℝ) (z h A : ℝ) : ℝ :=
  i1AdjustedFractionDensity v z A - h*deriv (i1FourFractionSimple v z) A

/-- Both values of the undifferentiated simple group vanish. -/
theorem tendsto_i1FourFractionSimple_endpoints {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0) :
    let a := i1FractionLowerEndpoint (v 0) (v 1) z
    let b := i1FractionUpperEndpoint (v 0) (v 1) z
    let I := Ioo a b
    Tendsto (i1FourFractionSimple v z) (𝓝[I] a) (𝓝 0) ∧
      Tendsto (i1FourFractionSimple v z) (𝓝[I] b) (𝓝 0) := by
  let a := i1FractionLowerEndpoint (v 0) (v 1) z
  let b := i1FractionUpperEndpoint (v 0) (v 1) z
  have E := i1FractionInterval_eq_Ioo (z := z) (q := v 1) (hv 0).2 hQ
  change Tendsto _ (𝓝[Ioo a b] a) (𝓝 0) ∧ Tendsto _ (𝓝[Ioo a b] b) (𝓝 0)
  rw [← E]
  have h := tendsto_i1FourFractionSimple_threshold hv hz hQ
  rcases lt_or_gt_of_ne hQ with hq | hq
  · have ha : a = 0 := by simp [a,i1FractionLowerEndpoint,not_lt_of_ge hq.le]
    have hb : b = i1AdjacentRatioThreshold (v 0) (v 1) z := by
      simp [b,i1FractionUpperEndpoint,not_lt_of_ge hq.le]
    rw [ha,hb]
    exact ⟨tendsto_i1FourFractionSimple_zeroEnd hv hz hq,h⟩
  · have ha : a = i1AdjacentRatioThreshold (v 0) (v 1) z := by
      simp [a,i1FractionLowerEndpoint,hq]
    have hb : b = 1 := by simp [b,i1FractionUpperEndpoint,hq]
    rw [ha,hb]
    exact ⟨h,tendsto_i1FourFractionSimple_one hv hz hq⟩

private theorem i1ShiftedFraction_compact {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z a b l u h : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1)
    (hI : i1AdjacentFractionInterval (v 0) (v 1) z = Ioo a b)
    (hlu : l ≤ u) (hl : a < l) (hu : u < b)
    (hf : IntegrableOn (fun A => i1FourRatioDensity (Fin.cons A v) z) (Ioo a b)) :
    (∫ A in l..u, i1ShiftedFractionDensity v z h A) =
      (∫ A in l..u, i1AdjustedFractionDensity v z A) -
        h*(i1FourFractionSimple v z u-i1FourFractionSimple v z l) := by
  have hi {A : ℝ} (hA : A ∈ uIcc l u) : A ∈ i1AdjacentFractionInterval (v 0) (v 1) z := by
    rw [uIcc_of_le hlu] at hA
    rw [hI]
    exact ⟨hl.trans_le hA.1,hA.2.trans_lt hu⟩
  have hc (A : ℝ) (hA : A ∈ uIcc l u) := contDiffAt_i1FourFractionSimple hv hz hz₁ (hi hA)
  have hd : ContinuousOn (deriv (i1FourFractionSimple v z)) (uIcc l u) :=
    fun A hA => ((hc A hA).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hD : ContinuousOn (i1FractionBoundaryDerivative v z) (uIcc l u) := by
    intro A hA
    have hP := (hasDerivAt_i1FourFractionWeightPrim hv hz (hi hA)).continuousAt
    have hw : ContinuousAt (i1FourFractionWeight v z) A := by
      obtain ⟨hw,hi'⟩ := i1AdjacentFractionInterval_mem hv hz (hi hA)
      have hh := i1AdjacentGap_sign hw hz hi'
      have hgap : i1AdjacentGap (Fin.cons A v) ≠ 0 :=
        hh.elim (fun h => h.2.ne') (fun h => h.2.ne)
      have hn : 2*i1AdjacentGap (Fin.cons A v)^2*(z-1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hgap)) (sub_ne_zero.mpr hz₁)
      change ContinuousAt (fun x => |i1RatioDenominator (v 0) (v 1) z| /
        (2*(x*v 0*(1-v 0)-(1-x)*v 1*(1-v 1))^2*(z-1))) A
      fun_prop (disch := assumption)
    exact (((hc A hA).derivWithin (m := 0) (by simp)).continuousAt.mul
      (hP.sub continuousAt_const) |>.add ((hc A hA).continuousAt.mul hw)).continuousWithinAt
  have hf' : IntervalIntegrable (fun A => i1FourRatioDensity (Fin.cons A v) z) volume l u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlu).2
      (hf.mono_set fun A hA => ⟨hl.trans_le hA.1,hA.2.trans_lt hu⟩)
  have hfa : IntervalIntegrable (i1AdjustedFractionDensity v z) volume l u :=
    hf'.sub hD.intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun A hA => ((hc A hA).differentiableAt (by simp)).hasDerivAt) hd.intervalIntegrable
  unfold i1ShiftedFractionDensity
  rw [intervalIntegral.integral_sub hfa (hd.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const_mul, he]

/-- The compact-cutoff limit is independent of the fiberwise constant. -/
theorem tendsto_i1ShiftedFraction_physical {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1) (hQ : i1RatioDenominator (v 0) (v 1) z ≠ 0)
    (hf : IntegrableOn (fun A => i1FourRatioDensity (Fin.cons A v) z)
      (i1AdjacentFractionInterval (v 0) (v 1) z)) (h : ℝ) :
    let a := i1FractionLowerEndpoint (v 0) (v 1) z
    let b := i1FractionUpperEndpoint (v 0) (v 1) z
    Tendsto (fun t => ∫ A in (a+t)..(b-t), i1ShiftedFractionDensity v z h A) (𝓝[>] 0)
      (𝓝 (∫ A in i1AdjacentFractionInterval (v 0) (v 1) z,
        i1FourRatioDensity (Fin.cons A v) z)) := by
  let a := i1FractionLowerEndpoint (v 0) (v 1) z
  let b := i1FractionUpperEndpoint (v 0) (v 1) z
  have E : i1AdjacentFractionInterval (v 0) (v 1) z = Ioo a b :=
    i1FractionInterval_eq_Ioo (hv 0).2 hQ
  have hp := (hv 0).1
  have hq := (hv 1).1
  have hden := add_pos hp (mul_pos hz hq)
  have hT : i1AdjacentRatioThreshold (v 0) (v 1) z ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (mul_pos hz hq) hden, (div_lt_one hden).2 (by linarith)⟩
  have hab : a < b := by
    rcases lt_or_gt_of_ne hQ with h | h
    · simpa [a,b,i1FractionLowerEndpoint,i1FractionUpperEndpoint,not_lt_of_ge h.le] using hT.1
    · simpa [a,b,i1FractionLowerEndpoint,i1FractionUpperEndpoint,h] using hT.2
  have hδ : ∀ᶠ t : ℝ in 𝓝[>] 0, t < (b-a)/2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (half_pos (sub_pos.mpr hab)))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t => a+t) (𝓝[>] 0) (𝓝[Ioo a b] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [add_zero] using ht.const_add a,?_⟩
    filter_upwards [hδ,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t h't ht
    have H : 0 < t := ht
    exact ⟨by linarith,by linarith⟩
  have hr : Tendsto (fun t => b-t) (𝓝[>] 0) (𝓝[Ioo a b] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sub_zero] using ht.const_sub b,?_⟩
    filter_upwards [hδ,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t h't ht
    have H : 0 < t := ht
    exact ⟨by linarith,by linarith⟩
  obtain ⟨h₁,h₂⟩ := tendsto_i1FourFractionSimple_endpoints hv hz hQ
  have H := (tendsto_i1AdjustedFraction_physical hv hz hz₁ hQ hf).sub
    (((h₂.comp hr).sub (h₁.comp hl)).const_mul h)
  simp only [sub_self,mul_zero,sub_zero] at H
  refine H.congr' ?_
  have el := (tendsto_nhdsWithin_iff.mp hl).2
  have er := (tendsto_nhdsWithin_iff.mp hr).2
  filter_upwards [hδ,el,er] with t ht ht₁ ht₂
  exact (i1ShiftedFraction_compact hv hz hz₁ E (by linarith) ht₁.1 ht₂.2 (E ▸ hf)).symm

end QED.ThreeLoopE

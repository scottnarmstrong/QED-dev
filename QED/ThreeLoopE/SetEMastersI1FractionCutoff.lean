/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1FractionParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compact exhaustion in adjacent-fraction integration by parts

Subtract the derivative of the anchored product on compact subintervals.
If its two boundary values vanish, the adjusted integrals converge to
the original fiber integral.
-/

public section

open Set Filter Topology MeasureTheory

namespace QED.ThreeLoopE

/-- Product differentiated in the adjacent-fraction integration by parts. -/
@[expose] noncomputable def i1FractionBoundaryProduct (v : Fin 2 → ℝ) (z A : ℝ) : ℝ :=
  i1FourFractionSimple v z A*(i1FourFractionWeightPrim v z A -
    i1FourFractionWeightPrim v z (i1AdjacentRatioThreshold (v 0) (v 1) z))

/-- The derivative of the anchored product on the physical interval. -/
@[expose] noncomputable def i1FractionBoundaryDerivative (v : Fin 2 → ℝ) (z A : ℝ) : ℝ :=
  deriv (i1FourFractionSimple v z) A*(i1FourFractionWeightPrim v z A -
    i1FourFractionWeightPrim v z (i1AdjacentRatioThreshold (v 0) (v 1) z)) +
    i1FourFractionSimple v z A*i1FourFractionWeight v z A

/-- Differentiate the anchored boundary product at interior points. -/
theorem hasDerivAt_i1FractionBoundaryProduct {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z A : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1)
    (hA : A ∈ i1AdjacentFractionInterval (v 0) (v 1) z) :
    HasDerivAt (i1FractionBoundaryProduct v z) (i1FractionBoundaryDerivative v z A) A := by
  have H := ((contDiffAt_i1FourFractionSimple hv hz hz₁ hA).differentiableAt
    (by simp)).hasDerivAt
  have K := (hasDerivAt_i1FourFractionWeightPrim hv hz hA).sub_const
    (i1FourFractionWeightPrim v z (i1AdjacentRatioThreshold (v 0) (v 1) z))
  exact H.mul K

/-- The actual adjusted fraction density is the original density less this derivative. -/
@[expose] noncomputable def i1AdjustedFractionDensity (v : Fin 2 → ℝ) (z A : ℝ) : ℝ :=
  i1FourRatioDensity (Fin.cons A v) z-i1FractionBoundaryDerivative v z A

private theorem i1AdjustedFraction_cutoff {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z a b l u : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1) (hlu : l ≤ u)
    (hI : i1AdjacentFractionInterval (v 0) (v 1) z = Ioo a b)
    (hl : a < l) (hu : u < b)
    (hf : IntegrableOn (fun A => i1FourRatioDensity (Fin.cons A v) z) (Ioo a b)) :
    (∫ A in l..u, i1AdjustedFractionDensity v z A) =
      (∫ A in l..u, i1FourRatioDensity (Fin.cons A v) z) -
        (i1FractionBoundaryProduct v z u-i1FractionBoundaryProduct v z l) := by
  have hi {A : ℝ} (hA : A ∈ uIcc l u) : A ∈ i1AdjacentFractionInterval (v 0) (v 1) z := by
    rw [uIcc_of_le hlu] at hA
    rw [hI]
    exact ⟨hl.trans_le hA.1,hA.2.trans_lt hu⟩
  have hd : ContinuousOn (i1FractionBoundaryDerivative v z) (uIcc l u) := by
    intro A hA
    have hg := contDiffAt_i1FourFractionSimple hv hz hz₁ (hi hA)
    have hP := (hasDerivAt_i1FourFractionWeightPrim hv hz (hi hA)).continuousAt
    have hA' : ContinuousAt (i1FourFractionWeight v z) A := by
      have hh := i1AdjacentGap_sign (i1AdjacentFractionInterval_mem hv hz (hi hA)).1 hz
        (i1AdjacentFractionInterval_mem hv hz (hi hA)).2
      have hgap : i1AdjacentGap (Fin.cons A v) ≠ 0 :=
        hh.elim (fun h => h.2.ne') (fun h => h.2.ne)
      have hn : 2*i1AdjacentGap (Fin.cons A v)^2*(z-1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hgap)) (sub_ne_zero.mpr hz₁)
      change ContinuousAt (fun x => |i1RatioDenominator (v 0) (v 1) z| /
        (2*(x*v 0*(1-v 0)-(1-x)*v 1*(1-v 1))^2*(z-1))) A
      fun_prop (disch := assumption)
    exact ((((hg.derivWithin (m := 0) (by simp)).continuousAt.mul (hP.sub continuousAt_const)).add
      (hg.continuousAt.mul hA')) : ContinuousAt (i1FractionBoundaryDerivative v z) A)
      |>.continuousWithinAt
  have hi' : IntervalIntegrable (fun A => i1FourRatioDensity (Fin.cons A v) z) volume l u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlu).2
      (hf.mono_set fun A hA => ⟨hl.trans_le hA.1,hA.2.trans_lt hu⟩)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun A hA => hasDerivAt_i1FractionBoundaryProduct hv hz hz₁ (hi hA)) hd.intervalIntegrable
  unfold i1AdjustedFractionDensity
  rw [intervalIntegral.integral_sub hi' hd.intervalIntegrable, he]

/-- Compact integrals of the adjusted density converge to the original fiber integral. -/
theorem tendsto_i1AdjustedFraction_cutoff {v : Fin 2 → ℝ} (hv : v ∈ i1AdjacentPQBox)
    {z a b : ℝ} (hz : 0 < z) (hz₁ : z ≠ 1)
    (hI : i1AdjacentFractionInterval (v 0) (v 1) z = Ioo a b)
    (hf : IntegrableOn (fun A => i1FourRatioDensity (Fin.cons A v) z) (Ioo a b))
    (h₁ : Tendsto (i1FractionBoundaryProduct v z) (𝓝[Ioo a b] a) (𝓝 0))
    (h₂ : Tendsto (i1FractionBoundaryProduct v z) (𝓝[Ioo a b] b) (𝓝 0))
    {l u : ℝ → ℝ} (hl : Tendsto l (𝓝[>] 0) (𝓝[Ioo a b] a))
    (hu : Tendsto u (𝓝[>] 0) (𝓝[Ioo a b] b))
    (hle : ∀ᶠ t in 𝓝[>] 0, l t ≤ u t) :
    Tendsto (fun t => ∫ A in l t..u t, i1AdjustedFractionDensity v z A) (𝓝[>] 0)
      (𝓝 (∫ A in Ioo a b, i1FourRatioDensity (Fin.cons A v) z)) := by
  have hleft := tendsto_nhdsWithin_iff.mp hl
  have hright := tendsto_nhdsWithin_iff.mp hu
  have hcov := aecover_Ioo_of_Ioc (μ := (volume : Measure ℝ)) hleft.1 hright.1
  have F := hcov.integral_tendsto_of_countably_generated hf
  have F' : Tendsto (fun t => ∫ A in l t..u t, i1FourRatioDensity (Fin.cons A v) z)
      (𝓝[>] 0) (𝓝 (∫ A in Ioo a b, i1FourRatioDensity (Fin.cons A v) z)) := by
    refine F.congr' ?_
    filter_upwards [hleft.2,hright.2,hle] with t ht₁ ht₂ ht
    have hsub : Ioc (l t) (u t) ⊆ Ioo a b := fun _ h => ⟨ht₁.1.trans h.1,h.2.trans_lt ht₂.2⟩
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
      intervalIntegral.integral_of_le ht]
  have H := F'.sub ((h₂.comp hu).sub (h₁.comp hl))
  simp only [sub_zero] at H
  refine H.congr' ?_
  filter_upwards [hleft.2,hright.2,hle] with t ht₁ ht₂ ht
  exact (i1AdjustedFraction_cutoff hv hz hz₁ ht hI ht₁.1 ht₂.2 hf).symm

end QED.ThreeLoopE

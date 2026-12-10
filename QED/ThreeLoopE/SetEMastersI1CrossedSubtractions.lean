/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact estimates after subtracting crossed endpoint models

After removing the two fraction residues and the leading term at
infinite scale, the numerator is a mixed difference. The mixed
Lipschitz bound controls the apparent three endpoint poles.
-/

public section

open Real Set MeasureTheory Filter

namespace QED.ThreeLoopE

/-- Subtract the endpoint interpolation from the change in the function at scale zero. -/
@[expose] def i1CrossedMixedDifference (F : ℝ × ℝ → ℝ) (r u : ℝ) : ℝ :=
  (F (r,u)-F (0,u)) - ((1-u)*(F (r,0)-F (0,0))+u*(F (r,1)-F (0,1)))

/-- The subtracted block after writing the scale as its compact reciprocal. -/
@[expose] noncomputable def i1CrossedSubtractedBlock (F G : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ) : ℝ :=
  (-log x.1*i1CrossedMixedDifference F x.1 x.2 +
    i1CrossedMixedDifference G x.1 x.2)/(x.1*x.2*(1-x.2))

private theorem abs_i1CrossedMixedDifference_le {F : ℝ × ℝ → ℝ} {M r u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hF : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |F (r,a)-F (0,a)-(F (r,b)-F (0,b))| ≤ M*r*|a-b|) :
    |i1CrossedMixedDifference F r u| ≤ 2*M*r*u*(1-u) := by
  let f (x : ℝ) := F (r,x)-F (0,x)
  have h₀ : |f u-f 0| ≤ M*r*u := by
    simpa only [f,sub_zero,abs_of_nonneg hu.1] using hF u hu 0 ⟨le_rfl,zero_le_one⟩
  have h₁ : |f u-f 1| ≤ M*r*(1-u) := by
    simpa only [f,abs_of_nonpos (sub_nonpos.mpr hu.2),neg_sub] using
      hF u hu 1 ⟨zero_le_one,le_rfl⟩
  have E : i1CrossedMixedDifference F r u = (1-u)*(f u-f 0)+u*(f u-f 1) := by
    unfold i1CrossedMixedDifference f
    ring
  rw [E]
  calc
    _ ≤ |(1-u)*(f u-f 0)|+|u*(f u-f 1)| := abs_add_le _ _
    _ ≤ (1-u)*(M*r*u)+u*(M*r*(1-u)) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_nonneg (sub_nonneg.mpr hu.2)]
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu.2))
        (mul_le_mul_of_nonneg_left h₁ hu.1)
    _ = _ := by ring

/-- The reciprocal-scale density is bounded by an integrable logarithmic majorant. -/
theorem abs_i1CrossedSubtractedBlock_le {F G : ℝ × ℝ → ℝ} {M N r u : ℝ}
    (hr : 0 < r) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |F (r,a)-F (0,a)-(F (r,b)-F (0,b))| ≤ M*r*|a-b|)
    (hG : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |G (r,a)-G (0,a)-(G (r,b)-G (0,b))| ≤ N*r*|a-b|) :
    |i1CrossedSubtractedBlock F G (r,u)| ≤ 2*M*|log r|+2*N := by
  have hd : 0 < r*u*(1-u) := mul_pos (mul_pos hr hu.1) (sub_pos.mpr hu.2)
  have ef := abs_i1CrossedMixedDifference_le (Ioo_subset_Icc_self hu) hF
  have eg := abs_i1CrossedMixedDifference_le (Ioo_subset_Icc_self hu) hG
  unfold i1CrossedSubtractedBlock
  simp only [abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ |-log r*i1CrossedMixedDifference F r u|+|i1CrossedMixedDifference G r u| :=
      abs_add_le _ _
    _ ≤ |log r| *(2*M*r*u*(1-u))+2*N*r*u*(1-u) := by
      rw [abs_mul,abs_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left ef (abs_nonneg _)) eg
    _ = _ := by ring

/-- The block is integrable on the compact open square under the mixed bounds. -/
theorem integrableOn_i1CrossedSubtractedBlock {F G : ℝ × ℝ → ℝ} {M N : ℝ}
    (hC : ContinuousOn (i1CrossedSubtractedBlock F G) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1))
    (hF : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |F (r,a)-F (0,a)-(F (r,b)-F (0,b))| ≤ M*r*|a-b|)
    (hG : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |G (r,a)-G (0,a)-(G (r,b)-G (0,b))| ≤ N*r*|a-b|) :
    IntegrableOn (i1CrossedSubtractedBlock F G) (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1)
      ((volume : Measure ℝ).prod volume) := by
  let I := Ioo (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict I
  let g (r : ℝ) := 2*M*|log r| + 2*N
  have hg : Integrable g μ := by
    have hl := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1
    have he : IntegrableOn log I := hl.mono_set Ioo_subset_Ioc_self
    exact (he.abs.const_mul _).add (integrable_const _)
  have hm : Integrable (fun x : ℝ × ℝ => g x.1) (μ.prod μ) := by
    have hme : Measurable (fun x : ℝ × ℝ => g x.1) := by unfold g; fun_prop
    apply (integrable_prod_iff hme.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall fun x => integrable_const (g x),?_⟩
    simp only [integral_const]
    exact hg.norm.const_mul _
  have hs : MeasurableSet (I ×ˢ I) := measurableSet_Ioo.prod measurableSet_Ioo
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  change Integrable (i1CrossedSubtractedBlock F G) (ν.restrict (I ×ˢ I))
  have he : ν.restrict (I ×ˢ I) = μ.prod μ := (Measure.prod_restrict I I).symm
  refine (he.symm ▸ hm).mono' (hC.aestronglyMeasurable hs) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Real.norm_eq_abs]
  exact abs_i1CrossedSubtractedBlock_le hx.1.1 hx.2 (hF _ hx.1) (hG _ hx.1)

end QED.ThreeLoopE

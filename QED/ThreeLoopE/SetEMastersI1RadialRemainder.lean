/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Monotone

/-!
# An integrated remainder at a radial endpoint

A derivative bounded by a power with exponent greater than minus one
admits a finite endpoint value. The primitive remainder gains one power.
-/

public section

open Set Real Filter Topology

namespace QED.ThreeLoopE

private theorem i1RadialRemainder_monotone {f f' : ℝ → ℝ} {a : ℝ}
    (h : ∀ x ∈ Ioo (0 : ℝ) a, HasDerivAt f (f' x) x)
    (h' : ∀ x ∈ Ioo (0 : ℝ) a, 0 ≤ f' x) : MonotoneOn f (Ioo (0 : ℝ) a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (continuousOn_of_forall_continuousAt fun t ht => (h t ht).continuousAt) ?_ ?_
  · rw [isOpen_Ioo.interior_eq]
    exact fun t ht => (h t ht).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    exact fun t ht => (h t ht).deriv.symm ▸ h' t ht

/-- Integrating an integrable power bound gives the corresponding endpoint remainder. -/
theorem exists_i1RadialRemainder_limit {f f' : ℝ → ℝ} {a p K : ℝ} (ha : 0 < a)
    (hp : 0 < p) (hK : 0 ≤ K) (h : ∀ x ∈ Ioo (0 : ℝ) a, HasDerivAt f (f' x) x)
    (h' : ∀ x ∈ Ioo (0 : ℝ) a, |f' x| ≤ K*x^(p-1)) :
    ∃ C : ℝ, Tendsto f (𝓝[>] 0) (𝓝 C) ∧
      ∀ x ∈ Ioo (0 : ℝ) a, |f x-C| ≤ K/p*x^p := by
  let v (x : ℝ) := K/p*x^p
  have hv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) a) :
      HasDerivAt v (K*x^(p-1)) x := by
    refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.1.ne')).const_mul (K/p)).congr_deriv ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
  have hplus : MonotoneOn (fun x => v x+f x) (Ioo (0 : ℝ) a) :=
    i1RadialRemainder_monotone (fun x hx => (hv x hx).add (h x hx))
      (fun x hx => by linarith [(abs_le.mp (h' x hx)).1])
  have hminus : MonotoneOn (fun x => v x-f x) (Ioo (0 : ℝ) a) :=
    i1RadialRemainder_monotone (fun x hx => (hv x hx).sub (h x hx))
      (fun x hx => by linarith [(abs_le.mp (h' x hx)).2])
  have hvn (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) a) : 0 ≤ v x :=
    mul_nonneg (div_nonneg hK hp.le) (Real.rpow_nonneg hx.1.le _)
  have he : (Ioo (0 : ℝ) a).Nonempty := nonempty_Ioo.mpr ha
  have hlower : BddBelow ((fun x => v x+f x) '' Ioo (0 : ℝ) a) := by
    obtain ⟨b,hb⟩ := he
    refine ⟨f b-v b, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    rcases le_total b t with H | H
    · have hp' := hplus hb ht H
      linarith [hvn b hb]
    · have hm' := hminus ht hb H
      linarith [hvn t ht]
  let C := sInf ((fun x => v x+f x) '' Ioo (0 : ℝ) a)
  have hvl : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have H := (continuousAt_id.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).rpow_const_nhds_zero hp
    simpa only [v, mul_zero, id_eq] using H.const_mul (K/p)
  have hpl := hplus.tendsto_nhdsWithin_Ioo_right he hlower
  have hfl : Tendsto f (𝓝[>] 0) (𝓝 C) := by
    have H := hpl.sub hvl
    simpa only [C, sub_zero, add_sub_cancel_left] using H
  refine ⟨C,hfl,fun x hx => ?_⟩
  have hml : Tendsto (fun t => v t-f t) (𝓝[>] 0) (𝓝 (-C)) := by
    simpa only [zero_sub] using hvl.sub hfl
  have hp' : C ≤ v x+f x := by
    apply le_of_tendsto hpl
    filter_upwards [Ioo_mem_nhdsGT hx.1] with t ht
    exact hplus ⟨ht.1,ht.2.trans hx.2⟩ hx ht.2.le
  have hm' : -C ≤ v x-f x := by
    apply le_of_tendsto hml
    filter_upwards [Ioo_mem_nhdsGT hx.1] with t ht
    exact hminus ⟨ht.1,ht.2.trans hx.2⟩ hx ht.2.le
  change |f x-C| ≤ v x
  apply abs_le.mpr
  constructor <;> linarith

end QED.ThreeLoopE

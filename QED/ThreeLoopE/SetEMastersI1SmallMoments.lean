/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1SmallLog
public import QED.ThreeLoopE.SetEMastersI1BoundaryMoments
import QED.ThreeLoopE.SetEMastersI1BoundaryFactor

/-!
# Small-scale bounds for the simple photon moments

A power of the scale kills the logarithmic terms. A finite limit of
the original or reciprocal dilogarithm argument handles the remaining
term, according to the position of the photon pole.
-/

public section

open Set Filter Topology Real
open QED.TwoLoop.UnitXClose (dilogI hasDerivAt_dilogI)

namespace QED.ThreeLoopE

private theorem i1SmallScaleTendsto_id : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- The constant photon moment is suppressed by one factor of the scale. -/
theorem tendsto_i1SmallScale_constant {S R s r : ℝ → ℝ} (m n : ℤ)
    (hs : DifferentiableAt ℝ s 0) (hr : DifferentiableAt ℝ r 0)
    (hs₀ : 0 < s 0) (hr₀ : 0 < r 0)
    (hS : ∀ᶠ t in 𝓝[>] 0, S t = t^m*s t) (hR : ∀ᶠ t in 𝓝[>] 0, R t = t^n*r t) :
    Tendsto (fun t => t*i1LastPoleMoment 0 (S t) (-R t) 1 0) (𝓝[>] 0) (𝓝 0) := by
  have H := (tendsto_i1SmallScale_logProduct m n hs hr hs₀ hr₀ hS hR).neg
  simp only [neg_zero] at H
  refine H.congr ?_
  intro t
  rw [i1LastPoleMoment_constant_simple]
  ring

/-- The outside simple moment is suppressed when the reciprocal ratio has a finite limit. -/
theorem tendsto_i1SmallScale_outside {B S R b s r : ℝ → ℝ} (m n k : ℤ)
    (hb : DifferentiableAt ℝ b 0) (hs : DifferentiableAt ℝ s 0)
    (hr : DifferentiableAt ℝ r 0) (hb₀ : 0 < b 0) (hs₀ : 0 < s 0) (hr₀ : 0 < r 0)
    (hB : ∀ᶠ t in 𝓝[>] 0, B t = t^m*b t) (hS : ∀ᶠ t in 𝓝[>] 0, S t = t^n*s t)
    (hR : ∀ᶠ t in 𝓝[>] 0, R t = t^k*r t) {a : ℝ} (ha : 0 ≤ a)
    (harg : Tendsto (fun t => B t*R t/S t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => t*i1LastPoleMoment (B t) (S t) (-R t) 1 0) (𝓝[>] 0) (𝓝 0) := by
  have hep := tendsto_i1SmallScale_logProduct n k hs hr hs₀ hr₀ hS hR
  have heDiv : ∀ᶠ t in 𝓝[>] 0, S t/B t = t^(n-m)*(s t/b t) := by
    filter_upwards [hS,hB,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t h₁ h₂ ht
    rw [h₁,h₂,i1BoundaryMonomial_div (show 0 < t from ht)]
  have hsdiv := hs.div hb hb₀.ne'
  have hsq := tendsto_i1SmallScale_logProduct (n-m) (n-m) hsdiv hsdiv
    (div_pos hs₀ hb₀) (div_pos hs₀ hb₀) heDiv heDiv
  have hp : ∀ᶠ t in 𝓝[>] 0, 0 < B t ∧ 0 < S t ∧ 0 < R t := by
    have H₁ := (hb.continuousAt.eventually (lt_mem_nhds hb₀)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have H₂ := (hs.continuousAt.eventually (lt_mem_nhds hs₀)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have H₃ := (hr.continuousAt.eventually (lt_mem_nhds hr₀)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    filter_upwards [hB,hS,hR,H₁,H₂,H₃,self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)]
      with t eqB eqS eqR bpos spos rpos ht
    have ht' : 0 < t := ht
    rw [eqB,eqS,eqR]
    exact ⟨mul_pos (zpow_pos ht' _) bpos,mul_pos (zpow_pos ht' _) spos,
      mul_pos (zpow_pos ht' _) rpos⟩
  have hD := tendsto_i1DilogRatioValue harg ha (hp.mono fun _ h => div_pos
    (mul_pos h.1 h.2.2) h.2.1)
  have H := (hep.neg.add (hsq.div_const 2)).add (i1SmallScaleTendsto_id.mul hD)
  simp only [neg_zero,zero_mul,zero_div,add_zero] at H
  refine H.congr' ?_
  filter_upwards [hp] with t ht
  rw [i1LastPoleMoment_simple_reciprocal ht.1 ht.2.1 ht.2.2]
  ring

/-- The centered simple moment is suppressed when its normalized argument stays below one. -/
theorem tendsto_i1SmallScale_centered {B S R k : ℝ → ℝ} (n : ℤ)
    (hk : DifferentiableAt ℝ k 0) (hk₀ : 0 < k 0)
    (hK : ∀ᶠ t in 𝓝[>] 0, B t/(S t+B t*R t) = t^n*k t) {a : ℝ} (ha : a < 1)
    (harg : Tendsto (fun t => R t*(B t/(S t+B t*R t))) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => t*i1LastCenteredMoment (B t) (S t) (R t) 1 0) (𝓝[>] 0) (𝓝 0) := by
  have hsq := tendsto_i1SmallScale_logProduct n n hk hk hk₀ hk₀ hK hK
  have hD : Tendsto (fun t => dilogI (R t*(B t/(S t+B t*R t)))) (𝓝[>] 0) (𝓝 (dilogI a)) :=
    (hasDerivAt_dilogI ha).continuousAt.tendsto.comp harg
  have H := ((i1SmallScaleTendsto_id.const_mul (π^2/6)).add (hsq.div_const 2)).add
    (i1SmallScaleTendsto_id.mul hD)
  simp only [mul_zero,zero_mul,zero_div,add_zero] at H
  refine H.congr ?_
  intro t
  simp only [i1LastCenteredMoment,i1ThirdCenteredOne,one_mul,zero_mul,add_zero,sub_neg_eq_add]
  have E : R t*(B t/(S t+B t*R t)) = B t/(S t+B t*R t)*R t := mul_comm _ _
  rw [E]
  ring

end QED.ThreeLoopE

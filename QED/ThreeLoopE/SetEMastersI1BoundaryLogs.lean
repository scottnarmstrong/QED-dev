/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic leading terms at a pair-fraction endpoint

Extract a monomial from each rational argument before taking a limit.
Differentiability of the remaining positive factor makes its logarithmic
error negligible even after multiplication by the divergent logarithm.
-/

public section

open Real Filter Set Topology

namespace QED.ThreeLoopE

/-- The leading logarithm of a monomial times a positive smooth factor. -/
@[expose] noncomputable def i1BoundaryLogModel (n : ℤ) (c t : ℝ) : ℝ :=
  (n : ℝ)*log t+log c

private theorem tendsto_i1BoundaryLogError_mul_log {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f 0) (h0 : 0 < f 0) :
    Tendsto (fun t => (log (f t)-log (f 0))*log t) (𝓝[>] 0) (𝓝 0) := by
  have H : Tendsto (fun t => (log (f t)-log (f 0))/t) (𝓝[>] 0)
      (𝓝 (deriv f 0/f 0)) := by
    simpa only [zero_add, smul_eq_mul, ← div_eq_inv_mul]
      using (hf.hasDerivAt.log h0.ne').tendsto_slope_zero_right
  have hL : Tendsto (fun t : ℝ => t*log t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have E := H.mul hL
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, (log (f t)-log (f 0))/t*(t*log t) =
      (log (f t)-log (f 0))*log t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    field_simp [ht'.ne']
  simpa only [mul_zero] using E.congr' he

/-- Both the logarithmic error and its product with log t vanish at the right endpoint. -/
theorem tendsto_i1BoundaryLogModel {f F : ℝ → ℝ} {n : ℤ}
    (hf : DifferentiableAt ℝ f 0) (h0 : 0 < f 0)
    (hF : ∀ᶠ t in 𝓝[>] 0, F t = t^n*f t) :
    Tendsto (fun t => log (F t)-i1BoundaryLogModel n (f 0) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => (log (F t)-i1BoundaryLogModel n (f 0) t)*log t) (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ t in 𝓝[>] 0, 0 < f t :=
    hf.continuousAt.eventually (lt_mem_nhds h0) |>.filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] 0, log (F t)-i1BoundaryLogModel n (f 0) t =
      log (f t)-log (f 0) := by
    filter_upwards [self_mem_nhdsWithin,hF,hpos] with t ht h₁ h₂
    have ht' : 0 < t := ht
    rw [h₁, log_mul (zpow_ne_zero _ ht'.ne') h₂.ne', log_zpow, i1BoundaryLogModel]
    ring
  have H₀ := ((hf.continuousAt.log h0.ne').tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).sub_const (log (f 0))
  have H₁ := tendsto_i1BoundaryLogError_mul_log hf h0
  exact ⟨by simpa only [sub_self] using H₀.congr' (he.mono fun _ h => h.symm),
    H₁.congr' (he.mono fun _ h => congrArg (· * _) h.symm)⟩

/-- Products of logarithms may be replaced by products of their leading terms. -/
theorem tendsto_i1BoundaryLogProduct {F G : ℝ → ℝ} {m n : ℤ} {c d : ℝ}
    (hF : Tendsto (fun t => log (F t)-i1BoundaryLogModel m c t) (𝓝[>] 0) (𝓝 0))
    (hG : Tendsto (fun t => log (G t)-i1BoundaryLogModel n d t) (𝓝[>] 0) (𝓝 0))
    (hF' : Tendsto (fun t => (log (F t)-i1BoundaryLogModel m c t)*log t) (𝓝[>] 0) (𝓝 0))
    (hG' : Tendsto (fun t => (log (G t)-i1BoundaryLogModel n d t)*log t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => log (F t)*log (G t)-
      i1BoundaryLogModel m c t*i1BoundaryLogModel n d t) (𝓝[>] 0) (𝓝 0) := by
  have E := hF.mul hG
  have H := (E.add ((hF'.const_mul (n : ℝ)).add (hF.mul_const (log d)))).add
    ((hG'.const_mul (m : ℝ)).add (hG.mul_const (log c)))
  simp only [zero_mul,mul_zero,add_zero] at H
  apply H.congr
  intro t
  unfold i1BoundaryLogModel
  ring

end QED.ThreeLoopE

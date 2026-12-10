/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1BoundaryMoments
import QED.ThreeLoopE.SetEMastersI1BoundaryFactor

/-!
# Laurent models of outside photon moments

The logarithmic model of a moment at a diverging pole uses the
finite limit of the direct ratio or of its reciprocal.
-/

public section

open Set Filter Topology Real

namespace QED.ThreeLoopE

private theorem i1LaurentMoment_pos {f : ℝ → ℝ} (n : ℤ)
    (hf : DifferentiableAt ℝ f 0) (h₀ : 0 < f 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t^n*f t := by
  filter_upwards [self_mem_nhdsWithin,
    (hf.continuousAt.eventually (lt_mem_nhds h₀)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with t ht ht'
  exact mul_pos (zpow_pos (show 0 < t from ht) _) ht'

private theorem i1LaurentMoment_log {f : ℝ → ℝ} (n : ℤ)
    (hf : DifferentiableAt ℝ f 0) (h₀ : 0 < f 0) :
    Tendsto (fun t => log (t^n*f t)-i1BoundaryLogModel n (f 0) t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t => (log (t^n*f t)-i1BoundaryLogModel n (f 0) t)*log t)
        (𝓝[>] 0) (𝓝 0) :=
  tendsto_i1BoundaryLogModel (F := fun t => t^n*f t) hf h₀
    (Eventually.of_forall fun _ => rfl)

/-- Leading expression of a constant logarithm at a Laurent pole. -/
theorem tendsto_i1LaurentConstantMoment {s r : ℝ → ℝ} (n k : ℤ)
    (hs : DifferentiableAt ℝ s 0) (hr : DifferentiableAt ℝ r 0)
    (hs₀ : 0 < s 0) (hr₀ : 0 < r 0) :
    Tendsto (fun t => i1LastPoleMoment 0 (t^n*s t) (-(t^k*r t)) 1 0 +
      i1BoundaryLogModel n (s 0) t*i1BoundaryLogModel k (r 0) t)
      (𝓝[>] 0) (𝓝 0) := by
  have hs' := i1LaurentMoment_log n hs hs₀
  have hr' := i1LaurentMoment_log k hr hr₀
  have H := (tendsto_i1BoundaryLogProduct hs'.1 hr'.1 hs'.2 hr'.2).neg
  simp only [neg_zero] at H
  refine H.congr ?_
  intro t
  rw [i1LastPoleMoment_constant_simple]
  ring

/-- A direct relative ratio with zero order leaves a finite dilogarithm. -/
theorem tendsto_i1LaurentOutsideDirect {b s r : ℝ → ℝ} (m n k : ℤ)
    (hb : DifferentiableAt ℝ b 0) (hs : DifferentiableAt ℝ s 0)
    (hr : DifferentiableAt ℝ r 0) (hb₀ : 0 < b 0) (hs₀ : 0 < s 0) (hr₀ : 0 < r 0)
    (hn : n=m+k) :
    Tendsto (fun t => i1LastPoleMoment (t^m*b t) (t^n*s t) (-(t^k*r t)) 1 0 +
      i1BoundaryLogModel m (b 0) t*i1BoundaryLogModel k (r 0) t+
      (i1BoundaryLogModel k (r 0) t)^2/2+i1DilogRatioValue (s 0/(b 0*r 0)))
      (𝓝[>] 0) (𝓝 0) := by
  have hb' := i1LaurentMoment_log m hb hb₀
  have hr' := i1LaurentMoment_log k hr hr₀
  have hBR := tendsto_i1BoundaryLogProduct hb'.1 hr'.1 hb'.2 hr'.2
  have hRR := tendsto_i1BoundaryLogProduct hr'.1 hr'.1 hr'.2 hr'.2
  have hp := (i1LaurentMoment_pos m hb hb₀).and
    ((i1LaurentMoment_pos n hs hs₀).and (i1LaurentMoment_pos k hr hr₀))
  have hV : Tendsto (fun t => (t^n*s t)/((t^m*b t)*(t^k*r t))) (𝓝[>] 0)
      (𝓝 (s 0/(b 0*r 0))) := by
    have H := (hs.continuousAt.div (hb.continuousAt.mul hr.continuousAt)
      (mul_pos hb₀ hr₀).ne').tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
    have ht' : 0 < t := ht
    rw [show (t^m*b t)*(t^k*r t) = t^n*(b t*r t) by rw [hn,zpow_add₀ ht'.ne']; ring,
      mul_div_mul_left _ _ (zpow_ne_zero _ ht'.ne')]
    rfl
  have H := tendsto_i1BoundaryOutsideDirect hp hBR (by simpa only [pow_two] using hRR)
    hV (div_pos hs₀ (mul_pos hb₀ hr₀)).le
  have H' := H.add_const (i1DilogRatioValue (s 0/(b 0*r 0)))
  simpa only [neg_add_cancel] using H'

/-- A reciprocal ratio of positive order tends to zero. -/
theorem tendsto_i1LaurentOutsideReciprocal {b s r : ℝ → ℝ} (m n k : ℤ) (l : ℕ)
    (hb : DifferentiableAt ℝ b 0) (hs : DifferentiableAt ℝ s 0)
    (hr : DifferentiableAt ℝ r 0) (hb₀ : 0 < b 0) (hs₀ : 0 < s 0) (hr₀ : 0 < r 0)
    (hl : 0 < l) (hn : m+k=n+l) :
    Tendsto (fun t => i1LastPoleMoment (t^m*b t) (t^n*s t) (-(t^k*r t)) 1 0 +
      i1BoundaryLogModel n (s 0) t*i1BoundaryLogModel k (r 0) t-
      (i1BoundaryLogModel (n-m) (s 0/b 0) t)^2/2-π^2/6)
      (𝓝[>] 0) (𝓝 0) := by
  have hs' := i1LaurentMoment_log n hs hs₀
  have hr' := i1LaurentMoment_log k hr hr₀
  have hSR := tendsto_i1BoundaryLogProduct hs'.1 hr'.1 hs'.2 hr'.2
  have hSB := tendsto_i1BoundaryLogModel
    (F := fun t => (t^n*s t)/(t^m*b t)) (n := n-m)
    (hs.div hb hb₀.ne') (div_pos hs₀ hb₀) (by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
      exact i1BoundaryMonomial_div (show 0 < t from ht))
  have hSS := tendsto_i1BoundaryLogProduct hSB.1 hSB.1 hSB.2 hSB.2
  have hp := (i1LaurentMoment_pos m hb hb₀).and
    ((i1LaurentMoment_pos n hs hs₀).and (i1LaurentMoment_pos k hr hr₀))
  have hU : ContinuousAt (fun t => b t*r t/s t) 0 :=
    (hb.continuousAt.mul hr.continuousAt).div hs.continuousAt hs₀.ne'
  have hV : Tendsto (fun t => (t^m*b t)*(t^k*r t)/(t^n*s t)) (𝓝[>] 0) (𝓝 0) := by
    have H := ((continuousAt_id.pow l).mul hU).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto (fun t => t^l*(b t*r t/s t)) (𝓝[>] 0) (𝓝 ((0 : ℝ)^l*(b 0*r 0/s 0))) at H
    rw [zero_pow hl.ne',zero_mul] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with t ht
    have ht' : 0 < t := ht
    rw [show (t^m*b t)*(t^k*r t) = t^(m+k)*(b t*r t) by rw [zpow_add₀ ht'.ne']; ring,
      i1BoundaryMonomial_div ht', hn, add_sub_cancel_left, zpow_natCast]
  have H := tendsto_i1BoundaryOutsideReciprocal hp hSR
    (by simpa only [pow_two] using hSS) hV le_rfl
  have H' := H.sub_const (π^2/6)
  simpa only [i1DilogRatioValue,ite_true,sub_self,Pi.div_apply] using H'

end QED.ThreeLoopE

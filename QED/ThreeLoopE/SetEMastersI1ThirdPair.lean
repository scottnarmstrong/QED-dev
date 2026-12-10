/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1ThirdOutside
import QED.ThreeLoopD.SetDMastersI3FValE3

/-!
# Last-photon logarithmic integral with a removable pole

The determinant identity gives a vanishing logarithm and first derivative
at the positive pole. Subtract these two Taylor terms before differentiating.
A second pole, off the ray, cancels the growth at infinity.
-/

public section

open MeasureTheory Set Real Filter Topology
open scoped BigOperators

namespace QED.ThreeLoopE

variable {ι : Type*} [Fintype ι]

/-- Primitive for the last-photon pair of poles. -/
@[expose] noncomputable def i1ThirdPairPrimitive (σ p s : ι → ℝ)
    (r v a b c x : ℝ) : ℝ :=
  ∑ i, σ i * (a * (i1ThirdCenteredOne (p i / (s i + p i * r)) (x-r) -
    i1ThirdReciprocalPrim (p i) (s i + p i * v) (x-v)) +
    b * i1ThirdCenteredTwo (p i / (s i + p i * r)) (x-r) +
    c * i1ThirdDoublePrim (p i) (s i + p i * v) (x-v))

/-- The derivative of the last-photon primitive with the removable pole filled in. -/
@[expose] noncomputable def i1ThirdPairDensity (σ p s : ι → ℝ)
    (r v a b c x : ℝ) : ℝ :=
  ∑ i, σ i * (a * (i1ThirdCenteredDensityOne (p i / (s i + p i * r)) (x-r) -
    log (p i*x+s i) / (x-v)) +
    b * i1ThirdCenteredDensityTwo (p i / (s i + p i * r)) (x-r) +
    c * (log (p i*x+s i) / (x-v)^2))

/-- Differentiate the last-photon primitive on the closed ray. -/
theorem hasDerivAt_i1ThirdPairPrimitive {σ p s : ι → ℝ} {r v a b c x : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i)
    (hq : ∀ i, 0 < s i + p i*r) (hv : v < 0) (hx : 0 ≤ x) :
    HasDerivAt (i1ThirdPairPrimitive σ p s r v a b c) (i1ThirdPairDensity σ p s r v a b c x) x := by
  have H := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
    have hL : 0 < p i*x+s i := by
      have := hp i
      have := hs i
      positivity
    have hh : 1 + (p i / (s i+p i*r)) * (x-r) = (p i*x+s i)/(s i+p i*r) := by
      field_simp [(hq i).ne']
      ring
    have ht : 0 < 1 + (p i / (s i+p i*r)) * (x-r) := hh ▸ div_pos hL (hq i)
    have hxr := (hasDerivAt_id' x).sub_const r
    have hxv := (hasDerivAt_id' x).sub_const v
    have hvx := sub_pos.mpr (hv.trans_le hx)
    have hL' : p i*(x-v)+(s i+p i*v)=p i*x+s i := by ring
    have h1 := (hasDerivAt_i1ThirdCenteredOne ht).comp x hxr
    have h2 := (hasDerivAt_i1ThirdCenteredTwo ht).comp x hxr
    have h3 := (hasDerivAt_i1ThirdReciprocalPrim (hp i) hvx (hL' ▸ hL)).comp x hxv
    have h4 := (hasDerivAt_i1ThirdDoublePrim hvx.ne' (hL' ▸ hL.ne')).comp x hxv
    exact ((((h1.sub h3).const_mul a).add (h2.const_mul b)).add (h4.const_mul c)).const_mul (σ i)
  refine H.congr_deriv ?_
  simp only [i1ThirdPairDensity, mul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show p i*(x-v)+(s i+p i*v)=p i*x+s i by ring]

/-- Away from the removable pole, the derivative is the original weighted logarithm. -/
theorem i1ThirdPairDensity_eq {σ p s : ι → ℝ} {r v a b c x : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) (hq : ∀ i, 0 < s i + p i*r)
    (hzero : ∑ i, σ i * log (s i + p i*r) = 0)
    (hlinear : ∑ i, σ i * (p i/(s i + p i*r)) = 0)
    (hx : 0 ≤ x) (hxr : x ≠ r) :
    i1ThirdPairDensity σ p s r v a b c x =
      (a/(x-r) - a/(x-v) + b/(x-r)^2 + c/(x-v)^2) * ∑ i, σ i * log (p i*x+s i) := by
  have hn := sub_ne_zero.mpr hxr
  have he (i : ι) : log (1 + p i/(s i+p i*r)*(x-r)) =
      log (p i*x+s i) - log (s i+p i*r) := by
    have hpi := hp i
    have hsi := hs i
    have hL : 0 < p i*x+s i := by positivity
    rw [show 1 + p i/(s i+p i*r)*(x-r) = (p i*x+s i)/(s i+p i*r) by
      field_simp [(hq i).ne']; ring, log_div hL.ne' (hq i).ne']
  unfold i1ThirdPairDensity
  simp only [i1ThirdCenteredDensityOne, i1ThirdCenteredDensityTwo, ite_eq_right hn, he]
  have hpoint (i : ι) :
      σ i * (a * ((log (p i*x+s i) - log (s i+p i*r))/(x-r) - log (p i*x+s i)/(x-v)) +
        b * ((log (p i*x+s i) - log (s i+p i*r) - p i/(s i+p i*r)*(x-r))/(x-r)^2) +
        c * (log (p i*x+s i)/(x-v)^2)) =
        (a/(x-r) - a/(x-v) + b/(x-r)^2 + c/(x-v)^2) * (σ i * log (p i*x+s i)) -
        (a/(x-r) + b/(x-r)^2) * (σ i * log (s i+p i*r)) -
        b/(x-r) * (σ i * (p i/(s i+p i*r))) := by
    field_simp [hn]
    ring
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, hlinear, mul_zero, sub_zero]

private theorem tendsto_i1ThirdCenteredOne_shift {k : ℝ} (hk : 0 < k) (r : ℝ) :
    Tendsto (fun x => i1ThirdCenteredOne k (x-r) - i1ThirdLogBaseline k x) atTop
      (𝓝 (π^2/6 + log k^2/2)) := by
  have h := ((tendsto_i1ThirdCenteredOne hk).comp (tendsto_i1Third_shift r)).add
    (tendsto_i1ThirdLogBaseline_shift k r)
  rw [add_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply]
  ring

private theorem tendsto_i1ThirdCenteredTwo_shift {k : ℝ} (hk : 0 < k) (r : ℝ) :
    Tendsto (fun x => i1ThirdCenteredTwo k (x-r) + k * log x) atTop
      (𝓝 (k * (1 - log k))) := by
  have h₁ := (tendsto_i1ThirdCenteredTwo hk).comp (tendsto_i1Third_shift r)
  have h₂ := (QED.ThreeLoopD.i3E_tendsto_log_sub (p := r) (q := 0)).const_mul k
  have h := h₁.sub h₂
  simp only [add_zero, mul_zero, sub_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply]
  ring

/-- The logarithmic divergences at infinity cancel for the split pair. -/
theorem i1ThirdPair_tendsto {σ p s : ι → ℝ} {r v a b c : ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < s i + p i*r)
    (hzero : ∑ i, σ i * log (s i + p i*r) = 0)
    (hlinear : ∑ i, σ i * (p i/(s i + p i*r)) = 0) :
    Tendsto (i1ThirdPairPrimitive σ p s r v a b c) atTop
      (𝓝 (∑ i, σ i * (a*(π^2/6 + log (p i/(s i+p i*r))^2/2) +
        b*(p i/(s i+p i*r) * (1 - log (p i/(s i+p i*r)))) +
        c*(-(p i/(s i+p i*v)*log (p i)))))) := by
  let k := fun i => p i/(s i+p i*r)
  have h := tendsto_finsetSum Finset.univ fun i _ => by
    have hk : 0 < k i := div_pos (hp i) (hq i)
    have h1 := tendsto_i1ThirdCenteredOne_shift hk r
    have h2 := tendsto_i1ThirdReciprocalPrim_shift (hp i) v (s i+p i*v)
    have h3 := tendsto_i1ThirdCenteredTwo_shift hk r
    have h4 := (tendsto_i1ThirdDoublePrim (hp i) (s i+p i*v)).comp (tendsto_i1Third_shift v)
    exact ((((h1.sub h2).const_mul a).add (h3.const_mul b)).add (h4.const_mul c)).const_mul (σ i)
  simp only [sub_zero, k] at h
  refine h.congr fun x => ?_
  have hpoint (i : ι) :
      σ i * (a*(i1ThirdCenteredOne (k i) (x-r) - i1ThirdLogBaseline (k i) x -
          (i1ThirdReciprocalPrim (p i) (s i+p i*v) (x-v) - i1ThirdLogBaseline (p i) x)) +
        b*(i1ThirdCenteredTwo (k i) (x-r) + k i*log x) +
        c*i1ThirdDoublePrim (p i) (s i+p i*v) (x-v)) =
      σ i * (a*(i1ThirdCenteredOne (k i) (x-r) -
          i1ThirdReciprocalPrim (p i) (s i+p i*v) (x-v)) +
        b*i1ThirdCenteredTwo (k i) (x-r) + c*i1ThirdDoublePrim (p i) (s i+p i*v) (x-v)) +
      a * log x * (σ i*log (s i+p i*r)) + b * log x * (σ i*k i) := by
    rw [i1ThirdLogBaseline, i1ThirdLogBaseline, show log (k i) =
      log (p i) - log (s i+p i*r) from log_div (hp i).ne' (hq i).ne']
    ring
  change (∑ i, _) = _
  simp only [Function.comp_apply]
  rw [show (∑ i, _) = ∑ i, _ from Finset.sum_congr rfl (fun i _ => hpoint i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hzero, show ∑ i, σ i * k i = 0 from hlinear, mul_zero, mul_zero, add_zero, add_zero]
  rfl

/-- Integrate a pair with one removable pole on the positive ray and one negative pole. -/
theorem integral_Ioi_i1ThirdPair {σ p s : ι → ℝ} {r v a b c : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) (hr : 0 ≤ r) (hv : v < 0)
    (hzero : ∑ i, σ i * log (s i + p i*r) = 0)
    (hlinear : ∑ i, σ i * (p i/(s i + p i*r)) = 0)
    (hint : IntegrableOn (fun x =>
      (a/(x-r) - a/(x-v) + b/(x-r)^2 + c/(x-v)^2) * ∑ i, σ i * log (p i*x+s i)) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ),
      (a/(x-r) - a/(x-v) + b/(x-r)^2 + c/(x-v)^2) * ∑ i, σ i * log (p i*x+s i)) =
      (∑ i, σ i * (a*(π^2/6 + log (p i/(s i+p i*r))^2/2) +
        b*(p i/(s i+p i*r) * (1 - log (p i/(s i+p i*r)))) +
        c*(-(p i/(s i+p i*v)*log (p i))))) - i1ThirdPairPrimitive σ p s r v a b c 0 := by
  have hq (i : ι) : 0 < s i + p i*r :=
    add_pos_of_pos_of_nonneg (hs i) (mul_nonneg (hp i).le hr)
  have hAE : (fun x => (a/(x-r) - a/(x-v) + b/(x-r)^2 + c/(x-v)^2) *
      ∑ i, σ i * log (p i*x+s i)) =ᵐ[volume.restrict (Ioi 0)]
      i1ThirdPairDensity σ p s r v a b c := by
    have hn : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ r := Measure.ae_ne volume r
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hn] with x hx hne
    exact (i1ThirdPairDensity_eq hp hs hq hzero hlinear hx.le hne).symm
  exact (integral_congr_ae hAE).trans (integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx => hasDerivAt_i1ThirdPairPrimitive hp hs hq hv hx)
    (hint.congr hAE) (i1ThirdPair_tendsto hp hq hzero hlinear))

end QED.ThreeLoopE

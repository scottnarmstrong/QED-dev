/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPL
import QED.ThreeLoopD.SetDMastersI5C2AngClosed
import QED.Polylog.HPLLowWeight
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Logarithms in the outer variable

The real moving poles give real logarithms. The two imaginary poles give
a real logarithm of their quadratic factor when combined.
-/

public section

open Set Real Filter Topology
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

theorem iterated_zero_log (s v : ℝ) : iterated s [.zero] v = (Real.log v : ℂ) := by
  rw [iterated_of_allZero (by decide : AllZero ([I5C2Pole.zero].map shadow))]
  simp [shadow, hpl_zero]

theorem iterated_realPole_log {s v a : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    {p : I5C2Pole} (hp : a ≠ 0) (hpos : position s p = (a : ℂ))
    (harg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < 1 - t / a) :
    iterated s [p] v = (Real.log (1 - v / a) : ℂ) := by
  have hp0 : p ≠ .zero := by
    intro he
    subst p
    have hh : (a : ℂ) = 0 := hpos.symm
    exact hp (Complex.ofReal_eq_zero.mp hh)
  have h0 := tendsto_iterated_zero hs (w := [p]) (by
    simp only [List.map_cons, List.map_nil, allZero_cons, allZero_nil, and_true,
      shadow_eq_zero_iff, hp0, not_false_eq_true])
  have hc : ContinuousAt (fun t : ℝ => Real.log (1 - t / a)) 0 :=
    (continuousAt_const.sub (continuousAt_id.div_const _)).log (by simp)
  have hL : Tendsto (fun t => Real.log (1 - t / a)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply i5C2_eq_of_deriv_eq_of_tendsto_zero _ h0 (Filter.tendsto_ofReal_iff.2 hL) hv
  intro t ht
  have hd := hasDerivAt_iterated_cons hs ht p []
  rw [iterated_nil, mul_one] at hd
  refine ⟨_, hd, ?_⟩
  have hp' : 1 - t / a ≠ 0 := (harg t ht).ne'
  have h := ((((hasDerivAt_id' t).div_const a).const_sub 1).log hp').ofReal_comp
  refine h.congr_deriv ?_
  rw [kernel, hpos, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_inj]
  have hne : t - a ≠ 0 := by
    intro he
    have e : t = a := sub_eq_zero.mp he
    exact hp' (by simp [e, hp])
  have he : 1 - t / a = -(t - a) / a := by
    field_simp
    ring
  rw [he]
  field_simp [hp, hne]

theorem iterated_negInv_log {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    iterated s [.negInv] v = (Real.log (1 + s ^ 2 * v) : ℂ) := by
  have hs0 := hs.1
  have h (t : ℝ) : 1 - t / (-(s ^ 2)⁻¹) = 1 + s ^ 2 * t := by
    rw [div_neg, div_inv_eq_mul, sub_neg_eq_add, mul_comm t]
  rw [iterated_realPole_log hs hv (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hs0.ne'))) rfl]
  · rw [h]
  · intro t ht
    have ht0 := ht.1
    rw [h]
    positivity

theorem iterated_aboveOne_log {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    iterated s [.aboveOne] v = (Real.log (1 - (1 - s ^ 2) * v) : ℂ) := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hd : 0 < 1 - s ^ 2 := by nlinarith
  have h (t : ℝ) : 1 - t / (1 - s ^ 2)⁻¹ = 1 - (1 - s ^ 2) * t := by rw [div_inv_eq_mul, mul_comm t]
  rw [iterated_realPole_log hs hv (inv_ne_zero hd.ne') rfl]
  · rw [h]
  · intro t ht
    rw [h]
    nlinarith [mul_nonneg (sq_nonneg s) ht.1.le, ht.2]

theorem iterated_negSubInv_log {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    iterated s [.negSubInv] v = (Real.log (1 + s ^ 2 * v / (1 - s ^ 2)) : ℂ) := by
  have hs0 := hs.1
  have hs1 := hs.2
  have hd : 0 < 1 - s ^ 2 := by nlinarith
  have ha : (s ^ 2 - 1) / s ^ 2 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (by nlinarith)) (pow_ne_zero _ hs0.ne')
  have h (t : ℝ) : 1 - t / ((s ^ 2 - 1) / s ^ 2) = 1 + s ^ 2 * t / (1 - s ^ 2) := by
    rw [show s ^ 2 - 1 = -(1 - s ^ 2) by ring, neg_div, div_neg, sub_neg_eq_add, div_div_eq_mul_div]
    ring
  rw [iterated_realPole_log hs hv ha rfl]
  · rw [h]
  · intro t ht
    have ht0 := ht.1
    rw [h]
    positivity

theorem kernel_imagPair {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) :
    kernel s .posImag t + kernel s .negImag t =
      ((2 * s ^ 2 * t / (1 + s ^ 2 * t ^ 2) : ℝ) : ℂ) := by
  have hs0 := hs.1
  have h0 := sub_position_ne_zero hs ht .posImag
  have h1 := sub_position_ne_zero hs ht .negImag
  simp only [position, Complex.ofReal_neg, Complex.ofReal_inv] at h0 h1
  simp only [kernel, position, Complex.ofReal_neg, Complex.ofReal_inv]
  push_cast
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have e0 : (t : ℂ) - Complex.I * (s : ℂ)⁻¹ =
      ((t : ℂ) * (s : ℂ) - Complex.I) / (s : ℂ) := by
    field_simp
  have e1 : (t : ℂ) - Complex.I * (-(s : ℂ)⁻¹) =
      ((t : ℂ) * (s : ℂ) + Complex.I) / (s : ℂ) := by
    field_simp
    rw [sub_neg_eq_add]
  rw [e0] at h0
  rw [e1] at h1
  have n0 : (t : ℂ) * (s : ℂ) - Complex.I ≠ 0 := fun h => h0 (by rw [h, zero_div])
  have n1 : (t : ℂ) * (s : ℂ) + Complex.I ≠ 0 := fun h => h1 (by rw [h, zero_div])
  rw [e0, e1, inv_div, inv_div, div_add_div _ _ n0 n1]
  have e2 : ((t : ℂ) * (s : ℂ) - Complex.I) * ((t : ℂ) * (s : ℂ) + Complex.I) =
      1 + (s : ℂ) ^ 2 * (t : ℂ) ^ 2 := by
    linear_combination -Complex.I_sq
  rw [e2]
  ring

theorem iterated_imagPair_log {s v : ℝ} (hs : s ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    iterated s [.posImag] v + iterated s [.negImag] v =
      (Real.log (1 + s ^ 2 * v ^ 2) : ℂ) := by
  have h0 := (tendsto_iterated_zero hs (w := [.posImag]) (by decide)).add
    (tendsto_iterated_zero hs (w := [.negImag]) (by decide))
  rw [add_zero] at h0
  have hL : Tendsto (fun x : ℝ => log (1 + s ^ 2 * x ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun x : ℝ => log (1 + s ^ 2 * x ^ 2)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp)
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply i5C2_eq_of_deriv_eq_of_tendsto_zero _ h0 (Filter.tendsto_ofReal_iff.2 hL) hv
  intro t ht
  have hp := hasDerivAt_iterated_cons hs ht .posImag []
  have hm := hasDerivAt_iterated_cons hs ht .negImag []
  rw [iterated_nil, mul_one] at hp hm
  have h := hp.add hm
  rw [kernel_imagPair hs ht] at h
  refine ⟨_, h, ?_⟩
  have hx : 1 + s ^ 2 * t ^ 2 ≠ 0 := by positivity
  have hd := ((((hasDerivAt_id t).fun_pow 2).const_mul (s ^ 2)).const_add 1).log hx
  refine hd.ofReal_comp.congr_deriv ?_
  simp only [Complex.ofReal_inj, id_eq, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide,
    pow_one, mul_one]
  ring

end QED.ThreeLoopD.I5C2Pole

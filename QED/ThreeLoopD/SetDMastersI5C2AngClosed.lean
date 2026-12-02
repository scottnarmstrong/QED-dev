/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2AngBase
import QED.Polylog.Deriv
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Angular moments with no resolvent

The parameter derivative of the angular logarithm expresses these moments
in terms of the known lower moments with one resolvent.
-/

public section

open Set Real MeasureTheory Filter Topology
open QED.Polylog

namespace QED.ThreeLoopD

/-- Uniqueness from a common derivative and a common right limit at zero. -/
theorem i5C2_eq_of_deriv_eq_of_tendsto_zero {F G : ℝ → ℂ} {c : ℂ}
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d : ℂ, HasDerivAt F d s ∧ HasDerivAt G d s)
    (hF : Tendsto F (𝓝[>] 0) (𝓝 c)) (hG : Tendsto G (𝓝[>] 0) (𝓝 c))
    {s : ℝ} (hs : s ∈ Ioo 0 1) : F s = G s := by
  apply sub_eq_zero.mp
  let H := fun x => F x - G x
  have hdH : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt H 0 x := by
    intro x hx
    obtain ⟨d, h1, h2⟩ := hd x hx
    simpa only [sub_self] using h1.fun_sub h2
  have hC : ∀ y ∈ Ioo (0 : ℝ) 1, H y = H s := fun y hy =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (hdH z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hdH z hz).deriv) hy hs
  have ht : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using hF.sub hG
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy using (hC y hy).symm

theorem i5C2_angularPower_zero_noCarrier (k : ℝ) :
    i5C2AngularPower k 0 0 = (π : ℂ) / 2 := by
  rw [← i5C2_angularPower_zero_zero 0]
  simp only [i5C2AngularPower, i5C2AngDensity, pow_zero, mul_one, div_one]

theorem i5C2_angularPower_zero_carrier {k : ℝ} (hk : k ∈ Ioo 0 1) :
    i5C2AngularPower k 0 1 = (π : ℂ) / 2 := by
  simpa only [i5C2AngularPower, i5C2AngDensity, pow_zero, pow_one, mul_one] using
    i5_integral_angD hk

theorem i5C2_angularPower_one_carrier {k : ℝ} (hk : k ∈ Ioo 0 1) :
    i5C2AngularPower k 1 1 =
      ((π / 2 * (-1 - 2 * log 2 + 2 * (1 + k ^ 2) / k ^ 2 * log (1 + k ^ 2)) : ℝ) : ℂ) := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  let S := fun z : ℝ => ((√(1 - z ^ 2) : ℝ) : ℂ)
  let A := fun z : ℝ => S z * Complex.log (i5Dk k z) / i5Dk k z
  let B := fun z : ℝ => ((√(1 - z ^ 2) * log (1 - z ^ 2) : ℝ) : ℂ) / i5Dk k z
  have hc : Continuous (i5Dk k) := by unfold i5Dk; fun_prop
  have hA : Continuous A := ((by unfold S; fun_prop : Continuous S).mul
    (continuous_log_i5Dk hk2)).div hc (i5Dk_ne_zero hk2)
  have hB : Continuous B := (Complex.continuous_ofReal.comp continuous_i5SqLog).div hc
    (i5Dk_ne_zero hk2)
  have he (z : ℝ) : i5C2AngDensity k 1 1 z = A z + B z := by
    simp only [A, B, S, i5C2AngDensity, i5C2AngLog, pow_one, mul_add, add_div,
      Complex.ofReal_mul]
  unfold i5C2AngularPower
  simp_rw [he]
  rw [integral_add (hA.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hB.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  unfold A B S
  rw [i5_integral_angLogDD hk hk, i5_integral_angLogW hk]
  rw [← Complex.ofReal_add, Complex.ofReal_inj, neg_div, div_self hk.1.ne',
    ← pow_two]
  ring

/-- Normalized angular first moment without a resolvent. -/
@[expose] noncomputable def i5C2AngF1 (k : ℝ) : ℝ := 1 - 2 * log 2 - k ^ 2 / 2

/-- Normalized angular second moment without a resolvent. -/
@[expose] noncomputable def i5C2AngF2 (k : ℝ) : ℝ :=
  i5C2AngularW20 - 2 + 2 * (1 / k ^ 2 - k ^ 2) * log (1 + k ^ 2) +
    4 * Li₂ (-k ^ 2) + (5 / 2 + 2 * log 2) * k ^ 2

theorem i5C2_angularPower_one_closed {k : ℝ} (hk : k ∈ Ioo 0 1) :
    i5C2AngularPower k 1 0 = (π : ℂ) / 2 * (i5C2AngF1 k : ℂ) := by
  have h0 := (continuousAt_i5C2AngularPower_zero 1 0 (by decide)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [i5C2_angularPower_one_zero] at h0
  have hc : ContinuousAt (fun x => (π : ℂ) / 2 * (i5C2AngF1 x : ℂ)) 0 := by
    unfold i5C2AngF1
    fun_prop
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have he : (π : ℂ) / 2 * (i5C2AngF1 0 : ℂ) = ((π / 2 * (1 - 2 * log 2) : ℝ) : ℂ) := by
    simp [i5C2AngF1]
  rw [he] at h1
  apply i5C2_eq_of_deriv_eq_of_tendsto_zero _ h0 h1 hk
  intro x hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have ha := hasDerivAt_i5C2AngularPower hx 1 0 (by decide)
  have hd : HasDerivAt i5C2AngF1 (-x) x := by
    have h := (((hasDerivAt_id x).fun_pow 2).div_const 2).const_sub (1 - 2 * log 2)
    apply h.congr_deriv
    simp
  have hh := hd.ofReal_comp.const_mul ((π : ℂ) / 2)
  refine ⟨_, ha, hh.congr_deriv ?_⟩
  simp only [i5C2AngularPowerD, Nat.cast_one, Nat.cast_zero, Nat.sub_self, Nat.zero_add,
    i5C2_angularPower_zero_noCarrier, i5C2_angularPower_zero_carrier hx, zero_mul,
    sub_zero, one_mul, Complex.ofReal_neg]
  field_simp
  ring

theorem i5C2_hasDerivAt_log_one_add_sq (k : ℝ) :
    HasDerivAt (fun x => log (1 + x ^ 2)) (2 * k / (1 + k ^ 2)) k := by
  have h := (((hasDerivAt_id k).fun_pow 2).const_add 1).log (by simp; positivity)
  simpa using h

theorem i5C2_hasDerivAt_Li₂_neg_sq {k : ℝ} (hk : k ∈ Ioo 0 1) :
    HasDerivAt (fun x => Li₂ (-x ^ 2)) (-2 * log (1 + k ^ 2) / k) k := by
  have hk0 := hk.1
  have hn : k ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hk0, by nlinarith [hk.2]⟩
  have h := (hasDerivAt_Li₂_neg hn).comp k (h := fun y : ℝ => y ^ 2)
    ((hasDerivAt_id k).fun_pow 2)
  apply h.congr_deriv
  simp only [id_eq, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one, mul_one]
  field_simp

private theorem i5C2_tendsto_AngF2_zero : Tendsto i5C2AngF2 (𝓝[>] 0) (𝓝 i5C2AngularW20) := by
  have hq : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝 0) :=
    i5C2_tendsto_sq_zero.mono_right nhdsWithin_le_nhds
  have h0 := i5C2_tendsto_log_one_add_div.comp i5C2_tendsto_sq_zero
  have hL : Tendsto (fun k : ℝ => log (1 + k ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun k : ℝ => log (1 + k ^ 2)) 0 :=
      (i5C2_hasDerivAt_log_one_add_sq 0).continuousAt
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hLi : Tendsto (fun k : ℝ => Li₂ (-k ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hh := hasDerivAt_Li₂_zero.continuousAt.tendsto.comp
      (show Tendsto (fun k : ℝ => -(k ^ 2)) (𝓝[>] 0) (𝓝 0) by simpa using hq.neg)
    simpa only [neg_zero, Li₂_zero, Function.comp_def] using hh
  have h := (((h0.sub (hq.mul hL)).const_mul 2).const_add (i5C2AngularW20 - 2)).add
    (hLi.const_mul 4) |>.add (hq.const_mul (5 / 2 + 2 * log 2))
  have he : i5C2AngularW20 - 2 + 2 * (1 - 0 * 0) + 4 * 0 + (5 / 2 + 2 * log 2) * 0 =
      i5C2AngularW20 := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [] with x
  unfold i5C2AngF2
  simp only [Function.comp_def]
  ring

theorem i5C2_angularPower_two_closed {k : ℝ} (hk : k ∈ Ioo 0 1) :
    i5C2AngularPower k 2 0 = (π : ℂ) / 2 * (i5C2AngF2 k : ℂ) := by
  have h0 := (continuousAt_i5C2AngularPower_zero 2 0 (by decide)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [i5C2_angularPower_two_zero] at h0
  have h1 := (Filter.tendsto_ofReal_iff.2 i5C2_tendsto_AngF2_zero).const_mul ((π : ℂ) / 2)
  have he : (π : ℂ) / 2 * (i5C2AngularW20 : ℂ) = ((π / 2 * i5C2AngularW20 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he] at h1
  apply i5C2_eq_of_deriv_eq_of_tendsto_zero _ h0 h1 hk
  intro x hx
  have hx0 := hx.1
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have ha := hasDerivAt_i5C2AngularPower hx 2 0 (by decide)
  have hq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id x).fun_pow 2
  have hB := ((hq.fun_inv (pow_ne_zero _ hx0.ne')).sub hq)
  have hL := i5C2_hasDerivAt_log_one_add_sq x
  have hD := i5C2_hasDerivAt_Li₂_neg_sq hx
  have hF := (((hB.mul hL).const_mul 2).const_add (i5C2AngularW20 - 2)).add
    (hD.const_mul 4) |>.add (hq.const_mul (5 / 2 + 2 * log 2))
  have hd := hF.ofReal_comp.const_mul ((π : ℂ) / 2)
  refine ⟨_, ha, ?_⟩
  have hev : (fun y => (π : ℂ) / 2 * (i5C2AngF2 y : ℂ)) =
      (fun y => (π : ℂ) / 2 * ((i5C2AngularW20 - 2 +
        2 * (((y ^ 2)⁻¹ - y ^ 2) * log (1 + y ^ 2)) +
        4 * Li₂ (-y ^ 2) + (5 / 2 + 2 * log 2) * y ^ 2 : ℝ) : ℂ)) := by
    funext y
    unfold i5C2AngF2
    rw [one_div]
    push_cast
    ring
  rw [hev]
  refine hd.congr_deriv ?_
  simp only [i5C2AngularPowerD, Nat.cast_ofNat, Nat.cast_zero, show (2 - 1 : ℕ) = 1 by decide,
    Nat.zero_add, zero_mul, sub_zero, Pi.sub_apply, i5C2_angularPower_one_closed hx,
    i5C2_angularPower_one_carrier hx]
  unfold i5C2AngF1
  push_cast
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have h1c : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1x.ne'
  field_simp [hxC, h1c]
  ring

end QED.ThreeLoopD

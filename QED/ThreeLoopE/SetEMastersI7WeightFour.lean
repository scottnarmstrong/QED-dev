/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Basic
import QED.Polylog.LogLogSq
import QED.Polylog.Reflection
import QED.ThreeLoopD.SetDMastersI2P1USig

/-!
# One-dimensional weight-four integrals of the dotted I7

The scale integrals reduce to a square of a dilogarithm kernel and a second
moment with a rational factor. Integrating their dilogarithm primitives
uses only the cubic-log and mixed-log moments.
-/

public section

open MeasureTheory Set Real Filter QED.Polylog
open scoped Topology

namespace QED.ThreeLoopE

/-- The scale kernel restricted to the open unit interval. -/
@[expose] noncomputable def i7UnitK (x : ℝ) : ℝ :=
  π ^ 2 / 6 + Li₂ (1 - x) + log x ^ 2 / 2

/-- The second weight-four integrand after inversion of the scale. -/
@[expose] noncomputable def i7WeightFourB (x : ℝ) : ℝ :=
  (π ^ 2 / 6 - Li₂ x) * log x ^ 2 / (1 - x) ^ 2

private theorem i7_deriv_Li₂_one_sub {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => Li₂ (1 - x)) (log x / (1 - x)) x := by
  have hh : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hi : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub 1
  simpa only [Function.comp_def, sub_sub_cancel, mul_neg, mul_one, neg_div, neg_neg] using
    (hasDerivAt_Li₂' hh).comp x hi

private theorem i7_Li₂_one_sub_zero :
    Tendsto (fun x : ℝ => Li₂ (1 - x)) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) :=
  tendsto_Li₂_one_left.comp tendsto_one_sub_nhdsGT_zero

private theorem i7_Li₂_one_sub_one :
    Tendsto (fun x : ℝ => Li₂ (1 - x)) (𝓝[<] 1) (𝓝 0) :=
  tendsto_Li₂_zero_right.comp tendsto_one_sub_nhdsLT_one

private theorem i7_primitive_interval_continuous {g : ℝ → ℝ}
    (hi : IntervalIntegrable g volume 0 1) :
    ContinuousOn (fun x : ℝ => ∫ t in 0..x, g t) (Icc 0 1) := by
  rw [← uIcc_of_le zero_le_one]
  exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc

private theorem i7_primitive_deriv {g : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 1)
    (hm : Measurable g) (hc : ContinuousOn g (Ioo 0 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => ∫ t in 0..x, g t) (g x) x := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le))
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (hc.continuousAt (Ioo_mem_nhds hx.1 hx.2))

private theorem i7_primitive_tendsto_zero {g : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 1) :
    Tendsto (fun x : ℝ => ∫ t in 0..x, g t) (𝓝[>] 0) (𝓝 0) := by
  have hc := i7_primitive_interval_continuous hi
  have ht := (hc 0 (by simp)).tendsto.mono_left
    (nhdsWithin_le_of_mem (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx using
        Ioo_subset_Icc_self hx))
  simpa using ht

private theorem i7_primitive_tendsto_one {g : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 1) :
    Tendsto (fun x : ℝ => ∫ t in 0..x, g t) (𝓝[<] 1) (𝓝 (∫ t in 0..1, g t)) := by
  have hc := i7_primitive_interval_continuous hi
  exact (hc 1 (by simp)).tendsto.mono_left
    (nhdsWithin_le_of_mem (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx using
        Ioo_subset_Icc_self hx))

private theorem i7_log_pow_scaled_zero (n : ℕ) (hn : 0 < n) :
    Tendsto (fun x : ℝ => x * log x ^ n) (𝓝[>] 0) (𝓝 0) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / n) (by positivity)).pow n
  rw [zero_pow hn.ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / (n : ℝ))), ← Real.rpow_mul hx.le,
    one_div_mul_cancel (ne_of_gt hnR), Real.rpow_one, mul_comm]

private theorem i7_A_boundary_zero :
    Tendsto (fun x : ℝ => x * i7UnitK x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let L (x : ℝ) := π ^ 2 / 6 + Li₂ (1 - x)
  have hl : Tendsto L (𝓝[>] 0) (𝓝 (π ^ 2 / 6 + π ^ 2 / 6)) :=
    i7_Li₂_one_sub_zero.const_add _
  have hx : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((hx.mul (hl.pow 2)).add ((i7_log_pow_scaled_zero 2 (by decide)).mul hl)).add
    ((i7_log_pow_scaled_zero 4 (by decide)).div_const 4)
  simp only [zero_mul, zero_div, add_zero] at h
  refine h.congr fun x => ?_
  unfold L i7UnitK
  dsimp only [id_eq]
  ring

private theorem i7_A_boundary_one :
    Tendsto (fun x : ℝ => x * i7UnitK x ^ 2) (𝓝[<] 1) (𝓝 ((π ^ 2 / 6) ^ 2)) := by
  have hlog : Tendsto log (𝓝[<] 1) (𝓝 0) := by
    simpa only [log_one] using (continuousAt_log one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hx : Tendsto (id : ℝ → ℝ) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  unfold i7UnitK
  simpa using hx.mul (((i7_Li₂_one_sub_one.const_add (π ^ 2 / 6)).add
    ((hlog.pow 2).div_const 2)).pow 2)

/-- The square moment of the unit dilogarithm kernel. -/
theorem integral_i7UnitK_sq :
    IntervalIntegrable (fun x => i7UnitK x ^ 2) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, i7UnitK x ^ 2) = 8 * π ^ 4 / 45 := by
  let Z : ℝ := π ^ 2 / 6
  let g (x : ℝ) := log x ^ 3 / (1 - x)
  let P (x : ℝ) :=
    x * i7UnitK x ^ 2 - 2 * Z * Li₂ (1 - x) - Li₂ (1 - x) ^ 2 - ∫ t in 0..x, g t
  obtain ⟨hgi, hgv⟩ := QED.ThreeLoopD.i2P1USig_log_cube
  have hg0 := i7_primitive_tendsto_zero hgi
  have hg1 := i7_primitive_tendsto_one hgi
  rw [hgv] at hg1
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt P (i7UnitK x ^ 2) x := by
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hL := i7_deriv_Li₂_one_sub hx
    have hK : HasDerivAt i7UnitK (log x / (x * (1 - x))) x := by
      have hh := (hL.const_add Z).add (((hasDerivAt_log hx.1.ne').pow 2).div_const 2)
      convert hh using 1
      · rfl
      · simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
        field_simp [hx.1.ne', hx1.ne']
        ring
    have hP := i7_primitive_deriv hgi (g := g) (by unfold g; fun_prop)
      (((continuousOn_log.mono fun y hy => hy.1.ne').pow 3).div
        (continuousOn_const.sub continuousOn_id) fun y hy => (sub_pos.mpr hy.2).ne') hx
    have hh := (((hasDerivAt_id' x).mul (hK.pow 2)).sub (hL.const_mul (2 * Z))).sub
      (hL.pow 2) |>.sub hP
    convert hh using 1
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.pow_apply]
    unfold g i7UnitK Z
    field_simp [hx.1.ne', hx1.ne']
    ring
  have hlim0 : Tendsto P (𝓝[>] 0) (𝓝 (-(3 * Z ^ 2))) := by
    unfold P
    convert (((i7_A_boundary_zero.sub (i7_Li₂_one_sub_zero.const_mul (2 * Z))).sub
      (i7_Li₂_one_sub_zero.pow 2)).sub hg0) using 1
    congr 1; unfold Z; ring
  have hlim1 : Tendsto P (𝓝[<] 1) (𝓝 (Z ^ 2 + π ^ 4 / 15)) := by
    unfold P
    simpa [Z] using (((i7_A_boundary_one.sub (i7_Li₂_one_sub_one.const_mul (2 * Z))).sub
      (i7_Li₂_one_sub_one.pow 2)).sub hg1)
  obtain ⟨hi, hv⟩ := intervalIntegrable_and_integral_eq_of_nonneg' zero_lt_one hd
    (fun x _ => sq_nonneg (i7UnitK x)) hlim0 hlim1
  refine ⟨hi, hv.trans ?_⟩
  unfold Z
  ring

private noncomputable def i7WeightFourQ (x : ℝ) : ℝ :=
  x * (π ^ 2 / 6 - Li₂ x) * log x ^ 2 / (1 - x)

private theorem i7_Q_boundary_zero :
    Tendsto i7WeightFourQ (𝓝[>] 0) (𝓝 0) := by
  have h := ((i7_log_pow_scaled_zero 2 (by decide)).mul
    (tendsto_Li₂_zero_right.const_sub (π ^ 2 / 6))).div
    (tendsto_const_nhds.sub (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simp only [zero_mul, zero_div] at h
  refine h.congr fun x => ?_
  unfold i7WeightFourQ
  simp only [id_eq, Pi.div_apply]
  ring

private theorem i7_Q_boundary_one :
    Tendsto i7WeightFourQ (𝓝[<] 1) (𝓝 0) := by
  have hx : Tendsto (id : ℝ → ℝ) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto log (𝓝[<] 1) (𝓝 0) := by
    simpa only [log_one] using (continuousAt_log one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hdiv : Tendsto (fun x : ℝ => log x / (1 - x)) (𝓝[<] 1) (𝓝 (-1)) := by
    simpa only [Function.comp_def, sub_sub_cancel] using
      tendsto_log_one_sub_div_zero'.comp tendsto_one_sub_nhdsLT_one
  have h := (((hx.mul (tendsto_Li₂_one_left.const_sub (π ^ 2 / 6))).mul hl).mul hdiv)
  simp only [sub_self, mul_zero, zero_mul] at h
  refine h.congr fun x => ?_
  unfold i7WeightFourQ
  dsimp only [id_eq]
  ring

/-- The second weight-four moment. -/
theorem integral_i7WeightFourB :
    IntervalIntegrable i7WeightFourB volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, i7WeightFourB x) = 2 * π ^ 4 / 45 := by
  let Z : ℝ := π ^ 2 / 6
  let g (x : ℝ) := log (1 - x) * log x ^ 2 / (1 - x)
  let P (x : ℝ) :=
    i7WeightFourQ x - Li₂ (1 - x) ^ 2 - 3 * ∫ t in 0..x, g t
  obtain ⟨hi', hv'⟩ := intervalIntegrable_and_integral_log_mul_log_one_sub_sq_div
  have hi : IntervalIntegrable g volume 0 1 := by
    have h := (hi'.comp_sub_left 1).symm
    norm_num only [sub_self, sub_zero, sub_sub_cancel] at h
    exact h
  have hv : (∫ x in (0 : ℝ)..1, g x) = -(π ^ 4 / 180) := by
    have h := intervalIntegral.integral_comp_sub_left g (a := 0) (b := 1) 1
    norm_num only [sub_self, sub_zero] at h
    rw [← h]
    simpa only [g, sub_sub_cancel] using hv'
  have hg0 := i7_primitive_tendsto_zero hi
  have hg1 := i7_primitive_tendsto_one hi
  rw [hv] at hg1
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt P (i7WeightFourB x) x := by
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hl := hasDerivAt_log hx.1.ne'
    have hL := i7_deriv_Li₂_one_sub hx
    have hLi := (hasDerivAt_Li₂' hx).const_sub Z
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    have hQ := (((hasDerivAt_id' x).mul hLi).mul (hl.pow 2)).div hsub hx1.ne'
    have hP := i7_primitive_deriv hi (by unfold g; fun_prop)
      (((continuousOn_const.sub continuousOn_id).log (fun y hy => (sub_pos.mpr hy.2).ne')).mul
        ((continuousOn_log.mono fun y hy => hy.1.ne').pow 2) |>.div
          (continuousOn_const.sub continuousOn_id) fun y hy => (sub_pos.mpr hy.2).ne') hx
    have h := (hQ.sub (hL.pow 2)).sub (hP.const_mul 3)
    convert h using 1
    · rfl
    · have hrefl := Li₂_add_Li₂_one_sub hx.1.le hx.2.le
      have hli : Z - Li₂ x = Li₂ (1 - x) + log x * log (1 - x) := by
        unfold Z
        linarith
      simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply]
      unfold g i7WeightFourB
      change (Z - Li₂ x) * log x ^ 2 / (1 - x) ^ 2 = _
      rw [hli]
      field_simp [hx.1.ne', hx1.ne']
      ring
  have he0 : Tendsto P (𝓝[>] 0) (𝓝 (-(Z ^ 2))) := by
    unfold P
    simpa [Z] using (i7_Q_boundary_zero.sub (i7_Li₂_one_sub_zero.pow 2)).sub (hg0.const_mul 3)
  have he1 : Tendsto P (𝓝[<] 1) (𝓝 (3 * (π ^ 4 / 180))) := by
    unfold P
    convert (i7_Q_boundary_one.sub (i7_Li₂_one_sub_one.pow 2)).sub (hg1.const_mul 3) using 1
    congr 1
    ring
  obtain ⟨hI, hV⟩ := intervalIntegrable_and_integral_eq_of_nonneg' zero_lt_one hd
    (fun x hx => by
      have h := Li₂_le_pi_sq_div_six (show x ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hx.1], hx.2.le⟩)
      unfold i7WeightFourB
      positivity) he0 he1
  refine ⟨hI, hV.trans ?_⟩
  unfold Z
  ring

end QED.ThreeLoopE

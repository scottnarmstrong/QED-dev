/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI10KabVal
import QED.Polylog.ParamHPL
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Set (e), master I₄: the reflected mixed logarithm

The bounded coordinate of the `l`-section leaves mixed logarithms on a variable
subinterval of the unit interval. The primitive for the full unit integral in
`QED/ThreeLoopE/SetEMastersI10KabVal.lean` also gives all these subinterval integrals.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real QED.Polylog

namespace QED.ThreeLoopE

/-- The mixed logarithm primitive, with its values at the endpoints. -/
noncomputable def i4P2ReflectedMixedPrim (x : ℝ) : ℝ :=
  (x * log x - x + 1) * log (1 - x) - x * log x + 2 * x + Li₂ (1 - x)

theorem hasDerivAt_i4P2ReflectedMixedPrim {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt i4P2ReflectedMixedPrim (log x * log (1 - x)) x := by
  unfold i4P2ReflectedMixedPrim
  have hx1 : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hL := ((hasDerivAt_Li₂' hx1).comp x ((hasDerivAt_id x).const_sub 1))
  have hl := Real.hasDerivAt_log hx.1.ne'
  have hl1 := ((hasDerivAt_id x).const_sub 1).log (by linarith [hx.2] : (1 : ℝ) - x ≠ 0)
  have hm := (hasDerivAt_id x).mul hl
  have h := ((((hm.sub (hasDerivAt_id x)).add_const 1).mul hl1).sub hm).add
    ((hasDerivAt_id x).const_mul 2) |>.add hL
  convert h using 1
  · funext y; simp
  · have h1 : 1 - x ≠ 0 := by linarith [hx.2]
    have h0 := hx.1.ne'
    simp only [id, sub_sub_cancel, Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring

theorem tendsto_i4P2ReflectedMixedPrim_zero :
    Tendsto i4P2ReflectedMixedPrim (𝓝[>] 0) (𝓝 (i4P2ReflectedMixedPrim 0)) := by
  have e : i4P2ReflectedMixedPrim 0 = π ^ 2 / 6 := by
    simp [i4P2ReflectedMixedPrim, Li₂_one]
  rw [e]
  unfold i4P2ReflectedMixedPrim
  have hc : ContinuousAt (fun x : ℝ => (x * log x - x + 1) * log (1 - x) - x * log x + 2 * x)
      0 := by
    have hm := Real.continuous_mul_log.continuousAt (x := (0 : ℝ))
    have hl : ContinuousAt (fun x : ℝ => log (1 - x)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp
        (by fun_prop : Continuous fun x : ℝ => 1 - x).continuousAt
    exact (((hm.sub continuousAt_id).add continuousAt_const).mul hl).sub hm |>.add
      (continuousAt_const.mul continuousAt_id)
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [zero_mul, sub_zero, zero_add, sub_self, Real.log_one, mul_zero, add_zero] at h1
  have hy : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((by fun_prop : Continuous fun x : ℝ => 1 - x).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_Iio]; linarith [mem_Ioi.mp hx]
  simpa using h1.add (tendsto_Li₂_one_left.comp hy)

theorem tendsto_i4P2ReflectedMixedPrim_one :
    Tendsto i4P2ReflectedMixedPrim (𝓝[<] 1) (𝓝 (i4P2ReflectedMixedPrim 1)) := by
  have e : i4P2ReflectedMixedPrim 1 = 2 := by
    simp [i4P2ReflectedMixedPrim, Li₂_zero]
  rw [e]
  unfold i4P2ReflectedMixedPrim
  have hm : Tendsto (fun x : ℝ => x * log x) (𝓝[<] 1) (𝓝 0) := by
    have := (Real.continuous_mul_log.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using this
  have h2 : Tendsto (fun x : ℝ => 2 * x) (𝓝[<] 1) (𝓝 2) := by
    have := ((by fun_prop : Continuous fun x : ℝ => 2 * x).tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa using this
  have hy : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((by fun_prop : Continuous fun x : ℝ => 1 - x).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_Ioi]; linarith [mem_Iio.mp hx]
  have := ((i10_tendsto_xlogx_log_one_sub.sub hm).add h2).add (tendsto_Li₂_zero_right.comp hy)
  simpa using this


/-- The mixed logarithm evaluated on any nonempty subinterval of `(0,1)`. -/
theorem i4P2_integral_reflected_mixed {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, log x * log (1 - x) =
      i4P2ReflectedMixedPrim b - i4P2ReflectedMixedPrim a := by
  have hs : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha hb
  have hunit := (i10_ioo_of_interval intervalIntegrable_and_integral_log_mul_log_one_sub).1
  have hi := hunit.mono_set hs
  refine ParamHPL.setIntegral_Ioo_deriv hab
    (fun x hx => hasDerivAt_i4P2ReflectedMixedPrim (hs hx)) hi ?_ ?_
  · rcases ha.eq_or_lt with rfl | ha
    · exact tendsto_i4P2ReflectedMixedPrim_zero
    · exact (hasDerivAt_i4P2ReflectedMixedPrim
        ⟨ha, hab.trans_le hb⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · rcases hb.eq_or_lt with rfl | hb
    · exact tendsto_i4P2ReflectedMixedPrim_one
    · exact (hasDerivAt_i4P2ReflectedMixedPrim
        ⟨ha.trans_lt hab, hb⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end QED.ThreeLoopE

end

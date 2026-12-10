/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterHPL
import QED.Polylog.HPLLowWeight
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Set (e), master I₄: the linear harmonic primitive at zero

Two words have terms of order `x log x` with the same coefficient.
Their difference divided by `x` tends to zero by the derivative
formula. The rest of the primitive has an ordinary zero limit.
-/

public section

open Set Real Filter Topology QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

private theorem i4_tendsto_p1_hpl_ratio_diff :
    Tendsto (fun x => (hpl [one, zero] x - hpl [negOne, zero] x) / x) (𝓝[>] 0) (𝓝 0) := by
  let d : ℝ → ℝ := fun x => (one.kernel x - negOne.kernel x) * hpl [zero] x
  have hd : ∀ᶠ x in 𝓝[>] 0, HasDerivAt (fun x => hpl [one, zero] x - hpl [negOne, zero] x)
      (d x) x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact ((hasDerivAt_hpl_cons one [zero] hx).sub
      (hasDerivAt_hpl_cons negOne [zero] hx)).congr_deriv (by dsimp [d]; ring)
  have hc : ContinuousAt (fun x : ℝ => 2 / ((1 - x) * (1 + x))) 0 := by
    fun_prop (disch := norm_num)
  have hD : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have h := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_mul_log_zero
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    simp only [d, hpl_zero, kernel_one, kernel_negOne]
    field_simp [(sub_pos.mpr hx.2).ne', (add_pos zero_lt_one hx.1).ne']
    ring
  have hF := (tendsto_hpl_zero (w := [one, zero]) (by decide)).sub
    (tendsto_hpl_zero (w := [negOne, zero]) (by decide))
  exact HasDerivAt.lhopital_zero_nhdsGT hd (Eventually.of_forall hasDerivAt_id')
    (Eventually.of_forall fun _ => one_ne_zero)
    (by simpa only [sub_zero] using hF) (tendsto_id.mono_left nhdsWithin_le_nhds)
    (by simpa only [div_one] using hD)

private theorem i4_tendsto_p1_hpl_ratio_nn :
    Tendsto (fun x => hpl [negOne, negOne] x / x) (𝓝[>] 0) (𝓝 0) := by
  have hd : ∀ᶠ x in 𝓝[>] 0, HasDerivAt (hpl [negOne, negOne])
      (negOne.kernel x * hpl [negOne] x) x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact hasDerivAt_hpl_cons negOne [negOne] hx
  have hc : ContinuousAt negOne.kernel 0 := by
    simp only [show negOne.kernel = fun t => (1 + t)⁻¹ from rfl]
    fun_prop (disch := norm_num)
  have hD := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul
    (tendsto_hpl_zero (w := [negOne]) (by decide))
  exact HasDerivAt.lhopital_zero_nhdsGT hd (Eventually.of_forall hasDerivAt_id')
    (Eventually.of_forall fun _ => one_ne_zero)
    (tendsto_hpl_zero (by decide)) (tendsto_id.mono_left nhdsWithin_le_nhds)
    (by simpa only [mul_zero, div_one] using hD)

private noncomputable def i4P1HPLZeroBlock (x : ℝ) : ℝ :=
  3 * ((hpl [one, zero] x - hpl [negOne, zero] x) / x) +
  6 * (hpl [negOne, negOne] x / x) +
  3 * x * hpl [negOne, zero] x - 6 * x * hpl [negOne, negOne] x +
  3 * (x - 2) * hpl [one, zero] x

private theorem i4_tendsto_p1_zero_block : Tendsto i4P1HPLZeroBlock (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have a := i4_tendsto_p1_hpl_ratio_diff.const_mul 3
  have b := i4_tendsto_p1_hpl_ratio_nn.const_mul 6
  have c := (hx.const_mul 3).mul (tendsto_hpl_zero (w := [negOne, zero]) (by decide))
  have d := (hx.const_mul 6).mul (tendsto_hpl_zero (w := [negOne, negOne]) (by decide))
  have e := ((hx.sub_const 2).const_mul 3).mul (tendsto_hpl_zero (w := [one, zero]) (by decide))
  unfold i4P1HPLZeroBlock
  simpa only [mul_zero, add_zero, sub_zero] using
    ((((a.add b).add c).sub d).add e)

theorem i4_tendsto_p1_hpl_prim_zero :
    Tendsto i4P1HPLPrim (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have H (w : List Letter) (hw : ¬AllZero w) := tendsto_hpl_zero hw
  have h₀ := hx.const_mul (π ^ 2 / 2)
  have h1 := (H [zero, zero, zero, negOne] (by decide)).const_mul (-8)
  have h2 := (H [zero, zero, negOne, zero] (by decide)).const_mul 2
  have h3 := (H [zero, zero, negOne, negOne] (by decide)).const_mul 8
  have h4 := (H [zero, zero, one, zero] (by decide)).const_mul (-6)
  have h5 := ((hx.sub_const 1).const_mul 6).mul (H [zero, negOne] (by decide))
  have h6 := (H [zero, negOne, zero] (by decide)).const_mul 6
  have h7 := (H [zero, negOne, negOne] (by decide)).const_mul (-12)
  have h8 := (H [zero, one] (by decide)).const_mul (-π ^ 2 / 3)
  have h9 := (H [zero, one, zero, zero] (by decide)).const_mul (-2)
  have h10 := (H [zero, one, zero, negOne] (by decide)).const_mul 4
  have h11 := (H [one] (by decide)).const_mul (-2 * zeta3 + π ^ 2)
  have h12 := (H [one, zero, zero] (by decide)).const_mul 6
  have h13 := (H [one, zero, zero, zero] (by decide)).const_mul 6
  have h14 := (H [one, zero, zero, negOne] (by decide)).const_mul (-4)
  have h15 := (H [one, zero, negOne] (by decide)).const_mul (-12)
  have h16 := (H [one, zero, negOne, zero] (by decide)).const_mul (-8)
  have h17 := (H [one, zero, negOne, negOne] (by decide)).const_mul 16
  have h18 := (H [one, one] (by decide)).const_mul (-2 * π ^ 2 / 3)
  have h19 := (H [one, one, zero, zero] (by decide)).const_mul (-4)
  have h20 := (H [one, one, zero, negOne] (by decide)).const_mul 8
  have G₁ := ((((h₀.add h1).add h2).add h3).add h4).add h5
  have G₂ := ((((G₁.add h6).add h7).add h8).add h9).add h10
  have G₃ := ((((G₂.add h11).add h12).add h13).add h14).add h15
  have G₄ := ((((G₃.add h16).add h17).add h18).add h19).add h20
  have h := G₄.add i4_tendsto_p1_zero_block
  simp only [mul_zero, add_zero] at h
  refine h.congr fun x => ?_
  unfold i4P1HPLPrim i4P1HPLZeroBlock
  simp only [div_eq_mul_inv]
  ring

end QED.ThreeLoopE

end

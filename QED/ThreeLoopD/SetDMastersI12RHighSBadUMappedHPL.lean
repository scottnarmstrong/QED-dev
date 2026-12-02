/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.Deriv
public import QED.Polylog.HPLLowWeight
import QED.Polylog.ExtraIntegrals
import QED.Polylog.ParamHPL

/-!
# Set (d), master I₁₂: log and dilogarithm at the quadratic scale

The squared Möbius argument of the regular bulk moment has logarithm and
dilogarithm expressions in the same HPL alphabet as the scale system.
-/

public section

open Real Set Filter
open scoped Topology

namespace QED.ThreeLoopD

open QED.Polylog QED.Polylog.HPL
open Letter

/-- Argument of the bulk dilogarithm after the quadratic scale change. -/
@[expose] noncomputable def i12HSBadUArg (x : ℝ) : ℝ := ((1 - x) / (1 + x)) ^ 2

theorem i12HSBadUArg_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i12HSBadUArg x ∈ Ioo (0 : ℝ) 1 := by
  have hp : 0 < (1 - x) / (1 + x) := div_pos (sub_pos.mpr hx.2) (by linarith [hx.1])
  have hl : (1 - x) / (1 + x) < 1 := (div_lt_one (by linarith [hx.1])).2 (by linarith [hx.1])
  exact ⟨sq_pos_of_pos hp, by unfold i12HSBadUArg; nlinarith⟩

/-- Logarithm of the complement in the quadratic argument. -/
@[expose] noncomputable def i12HSBadULogHPL (x : ℝ) : ℝ :=
  2 * log 2 + hpl [zero] x - 2 * hpl [negOne] x

theorem i12HSBadULogHPL_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    log (1 - i12HSBadUArg x) = i12HSBadULogHPL x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have h : 1 - i12HSBadUArg x = 2 ^ 2 * x / (1 + x) ^ 2 := by
    unfold i12HSBadUArg
    field_simp [hp.ne']
    ring
  rw [h, i12HSBadULogHPL, hpl_zero, hpl_negOne hx, log_div (by positivity [hx.1])
    (by positivity), log_mul (by norm_num) hx.1.ne', log_pow, log_pow]
  norm_num

/-- HPL expression whose value at the left endpoint is π²/6. -/
@[expose] noncomputable def i12HSBadULiHPL (x : ℝ) : ℝ :=
  π ^ 2 / 6 + 4 * log 2 * (hpl [one] x + hpl [negOne] x) +
    2 * (hpl [one, zero] x + hpl [negOne, zero] x) -
    4 * (hpl [one, negOne] x + hpl [negOne, negOne] x)

private theorem hasDerivAt_i12HSBadUArg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i12HSBadUArg (-4 * (1 - x) / (1 + x) ^ 3) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have ha := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)) hp.ne'
  apply (ha.pow 2).congr_deriv
  simp only [Nat.cast_ofNat, Pi.sub_apply, Pi.add_apply, Pi.div_apply, id_eq]
  field_simp [hp.ne']
  ring_nf
  field_simp [hp.ne']
  ring

private theorem i12HSBadULiHPL_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt i12HSBadULiHPL
      (2 * ((1 - x)⁻¹ + (1 + x)⁻¹) * i12HSBadULogHPL x) x := by
  have d₁ := hasDerivAt_hpl_cons one [] hx
  have d₂ := hasDerivAt_hpl_cons negOne [] hx
  have d₃ := hasDerivAt_hpl_cons one [zero] hx
  have d₄ := hasDerivAt_hpl_cons negOne [zero] hx
  have d₅ := hasDerivAt_hpl_cons one [negOne] hx
  have d₆ := hasDerivAt_hpl_cons negOne [negOne] hx
  have h := (((d₁.add d₂).const_mul (4 * log 2)).const_add (π ^ 2 / 6)).add
    ((d₃.add d₄).const_mul 2) |>.sub ((d₅.add d₆).const_mul 4)
  apply h.congr_deriv
  simp only [kernel_one, kernel_negOne, hpl_nil, mul_one, i12HSBadULogHPL]
  ring

private theorem i12HSBadULiHPL_tendsto :
    Tendsto i12HSBadULiHPL (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
  have h₁ := tendsto_hpl_zero (w := [one]) (by decide)
  have h₂ := tendsto_hpl_zero (w := [negOne]) (by decide)
  have h₃ := tendsto_hpl_zero (w := [one, zero]) (by decide)
  have h₄ := tendsto_hpl_zero (w := [negOne, zero]) (by decide)
  have h₅ := tendsto_hpl_zero (w := [one, negOne]) (by decide)
  have h₆ := tendsto_hpl_zero (w := [negOne, negOne]) (by decide)
  unfold i12HSBadULiHPL
  simpa only [add_zero, mul_zero, sub_zero] using
    (((h₁.add h₂).const_mul (4 * log 2)).const_add (π ^ 2 / 6)).add
      ((h₃.add h₄).const_mul 2) |>.sub ((h₅.add h₆).const_mul 4)

/-- The dilogarithm of the squared Möbius argument in the scale alphabet. -/
theorem i12HSBadULiHPL_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Li₂ (i12HSBadUArg x) = i12HSBadULiHPL x := by
  apply ParamHPL.eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
    (F := Li₂ ∘ i12HSBadUArg) (c := π ^ 2 / 6) ?_
    (fun y hy => i12HSBadULiHPL_deriv hy) ?_ i12HSBadULiHPL_tendsto hx
  · intro y hy
    have hu := i12HSBadUArg_mem hy
    have hs : |i12HSBadUArg y| < 1 := by rw [abs_of_pos hu.1]; exact hu.2
    have hd := (hasDerivAt_Li₂ hs hu.1.ne').comp y (hasDerivAt_i12HSBadUArg hy)
    apply hd.congr_deriv
    rw [i12HSBadULogHPL_eq hy]
    unfold i12HSBadUArg
    field_simp [sub_ne_zero.mpr hy.2.ne', show 1 + y ≠ 0 by linarith [hy.1]]
    ring
  · have hcont : ContinuousAt i12HSBadUArg 0 := by
      unfold i12HSBadUArg
      fun_prop (disch := norm_num)
    have hlim : Tendsto i12HSBadUArg (𝓝[>] 0) (𝓝 1) := by
      simpa [i12HSBadUArg] using hcont.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    apply tendsto_Li₂_one_left.comp
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    exact (i12HSBadUArg_mem hy).2

end QED.ThreeLoopD

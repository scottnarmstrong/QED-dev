/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Limits
public import QED.FourLoop.LoopB.MixedTadpole
public import QED.FourLoop.LoopD.Wheel.Value

/-!
# The label of the wheel

The lines `0, 1, 2, 3` of the family 0 without mass form the rim of a wheel, the lines `7, 8, 9, 10`
of the closed loop with the mass square `x` are its spokes; the line `7` has the power two, all
others have the power one.

* `wheelLab`: the label;
* `tendsto_wheel_of_one_le`: the limit for `d → 4` for `1 ≤ x`;
* `tendsto_wheel_dim`: **the limit for `d → 4`** is `5 * zeta5 / x` for each `x > 0`.
-/

@[expose] public section

open Set Filter Topology
open QED.DimReg QED.DimReg.DilVal QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.LoopD.Wheel (cert cert_good fn_eq)

namespace QED.FourLoop.LoopB.Families

/-- The label of the wheel with four massive spokes, one of them with the power two. -/
def wheelLab : ℕ := 0x66677786667777

/-- The limit for the mass squares at least `1`, from the certificate. -/
theorem tendsto_wheel_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (fun d : ℝ => (prob.packVal 14 d x wheelLab).re) SetThree.Num.toFour
      (𝓝 (5 * Polylog.zeta5 / x ^ 1)) := by
  have h3 := (shell 0).serLe_fn (e := cert.lab) (K := 14) (q := 1) (Dd := 1000) (by norm_num)
    (card_eq 0) (by norm_num) (by norm_num) cert_good hx
  have h1 : ∀ᶠ d : ℝ in SetThree.Num.toFour, |d - 4| ≤ rad 1 1000 ∧ Irr d :=
    eventually_near nhdsWithin_le_nhds
      (SetThree.Num.toFour_dims.mono fun d hd z h => hd.2.2 ⟨z, by exact_mod_cast h.symm⟩)
      (by norm_num [rad])
  have h2 : Tendsto (cert.lab.fn prob 0 1000 x) (𝓝 0) (𝓝 (5 * Polylog.zeta5 / x ^ 1)) := by
    rw [← fn_eq hx]
    have hr : (0 : ℝ) < 2 * (1 : ℕ) / (1000 : ℕ) := by norm_num
    obtain ⟨M, hM⟩ : ∃ M, SerLe (2 * (1 : ℕ) / (1000 : ℕ)) (cert.lab.fn prob 0 1000 x) M :=
      ⟨_, h3.1⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (g := fun y => M / (2 * (1 : ℕ) / (1000 : ℕ)) * |y - 0|) ?_ ?_)
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hr)] with y hy
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy
      exact hM.sub_le hr hy (by rw [abs_zero]; exact (half_pos hr).le)
    · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h4 : Tendsto (fun d : ℝ => d - 4) SetThree.Num.toFour (𝓝 0) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (continuous_id.sub continuous_const).tendsto' _ _ (by simp)
  refine (h2.comp h4).congr' ?_
  filter_upwards [h1] with d hd
  have h6 := h3.2.2 d hd.1 hd.2 (by
    have := (abs_le.1 hd.1).1
    norm_num [rad] at this
    linarith)
  change _ = (prob.packVal 14 d x cert.lab.key).re
  rw [h6, Complex.ofReal_re]
  rfl

theorem wheelLab_conv :
    wheelLab / 16 ^ 14 < 8 ∧ prob.packConv 14 baseTable wheelLab = true := by decide +kernel

/-- **The wheel**: the limit for `d → 4` at a fixed mass square `x > 0` is `5 * zeta5 / x`. -/
theorem tendsto_wheel_dim (x : ℝ) (hx : 0 < x) :
    Tendsto (fun d : ℝ => (prob.packVal 14 d x wheelLab).re) SetThree.Num.toFour
      (𝓝 (5 * Polylog.zeta5 / x ^ 1)) := by
  have hi : ∀ᶠ d : ℝ in SetThree.Num.toFour, Irr d :=
    SetThree.Num.toFour_dims.mono fun d hd z h => hd.2.2 ⟨z, by exact_mod_cast h.symm⟩
  obtain ⟨g, h1, h2⟩ := limit_conv (l := SetThree.Num.toFour) wheelLab_conv.1 wheelLab_conv.2
    nhdsWithin_le_nhds hi
  have h3 (y : ℝ) (hy : 0 < y) : Tendsto (fun d : ℝ => (prob.packVal 14 d y wheelLab).re)
      SetThree.Num.toFour (𝓝 (g y).re) := by
    have h4 : Tendsto (fun d : ℝ => (d, y)) SetThree.Num.toFour (SetThree.Num.toFour ×ˢ 𝓝 y) :=
      tendsto_id.prodMk tendsto_const_nhds
    have h8 := (h2 y hy).1.comp h4
    simp only [Function.comp_def] at h8
    have h9 := (Complex.continuous_re.tendsto (g y)).comp h8
    simp only [Function.comp_def] at h9
    exact h9
  have h5 : AnalyticOnNhd ℝ (fun y => (g y).re) (Ioi 0) := fun y hy =>
    (Complex.reCLM.analyticAt (g y)).comp (h1 y hy)
  have h6 : AnalyticOnNhd ℝ (fun y : ℝ => 5 * Polylog.zeta5 / y ^ 1) (Ioi 0) := fun y hy =>
    analyticAt_const.div (analyticAt_id.pow 1) (pow_ne_zero 1 (ne_of_gt hy))
  have h7 : EqOn (fun y => (g y).re) (fun y : ℝ => 5 * Polylog.zeta5 / y ^ 1) (Ioi 0) := by
    refine h5.eqOn_of_preconnected_of_eventuallyEq h6 isPreconnected_Ioi (z₀ := 2) (by simp) ?_
    filter_upwards [lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with y hy
    exact tendsto_nhds_unique (h3 y (by linarith)) (tendsto_wheel_of_one_le hy.le)
  have h8 : (g x).re = 5 * Polylog.zeta5 / x ^ 1 := h7 hx
  rw [← h8]
  exact h3 x hx

end QED.FourLoop.LoopB.Families

end

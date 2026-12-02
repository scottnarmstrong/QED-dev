/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Wire
public import QED.ThreeLoopD.SetDMastersI3FAnalytic
import Mathlib.Analysis.Complex.ReImTopology

/-!
# From normalized continued values to the I3 relation

The dotted certificate applies at nonreal dimensions. Once the physical
functions are identified there, continuity away from the pole extends
the identity to the punctured neighborhood used in the Laurent expansion.
-/

@[expose] public section

open Complex Filter Topology Set
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopD

open SetDCertI3

private theorem nonreal_mem_closure8 (ε : ℂ) : ε ∈ closure {z : ℂ | z.im ≠ 0} := by
  by_cases h : ε.im ≠ 0
  · exact subset_closure h
  · have H : ε ∈ closure {z : ℂ | 0 < z.im} := by
      rw [closure_setOfPred_lt_im]
      exact le_of_eq (not_ne_iff.mp h).symm
    exact closure_mono (fun _ hx => (lt_of_lt_of_le hx le_rfl).ne') H

private theorem eventuallyEq_of_nonreal8 {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝[{ε : ℂ | ε.im ≠ 0}] 0] g)
    (hc : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ContinuousAt f ε ∧ ContinuousAt g ε) :
    f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
  have H := eventually_nhdsWithin_iff.mp h
  obtain ⟨U, hU, hUo, h0⟩ := mem_nhds_iff.mp H
  filter_upwards [hc, nhdsWithin_le_nhds (hUo.mem_nhds h0)] with ε hε hεU
  have := mem_closure_iff_nhdsWithin_neBot.mp (nonreal_mem_closure8 ε)
  have he : f =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] ε] g := by
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hεU), self_mem_nhdsWithin] with z hz hz'
    exact hU hz hz'
  exact tendsto_nhds_unique ((hε.1.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hε.2.tendsto.mono_left nhdsWithin_le_nhds)

/-- Identification on the nonreal neighborhood and continuity at punctured points
suffice to transfer the dotted certificate to the analytic master functions. -/
theorem i3Rel_of_val8On_nonreal (M : SetDMasters)
    (hId : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ),
      M.I3 ε = setDVal8Normalized sdM3.1 ε ∧
      M.I12 ε = setDVal8Normalized sdM12.1 ε ∧
      M.I13 ε = setDVal8Normalized sdM13.1 ε ∧
      M.I14 ε = setDVal8Normalized sdM14.1 ε ∧
      M.I18 ε = setDVal8Normalized sdM18.1 ε ∧
      setDI3F ε = setDVal8Normalized sdTarget_0.head!.1 ε)
    (hC : ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ContinuousAt M.I3 ε ∧ ContinuousAt M.I12 ε ∧ ContinuousAt M.I13 ε ∧
        ContinuousAt M.I14 ε ∧ ContinuousAt M.I18 ε) :
    M.I3Rel setDI3F := by
  unfold SetDMasters.I3Rel
  apply eventuallyEq_of_nonreal8
  · filter_upwards [hId, self_mem_nhdsWithin] with ε hε hi
    have hd : Irr (4 - 2 * ε) := by
      intro q hq
      have hh := congrArg Complex.im hq
      norm_num [sub_im, mul_im] at hh
      exact hi (by linarith)
    rcases hε with ⟨h3, h12, h13, h14, h18, hF⟩
    rw [h3, h12, h13, h14, h18, hF]
    exact i3Rel_val8Normalized_at ε hd
  · have hB : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ε ∈ Metric.ball (0 : ℂ) (1 / 40) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [hC, hB] with ε hε hεB
    rcases hε with ⟨h3, h12, h13, h14, h18⟩
    have hF := (analyticOnNhd_setDI3F ε hεB).continuousAt
    constructor <;> fun_prop

end QED.ThreeLoopD

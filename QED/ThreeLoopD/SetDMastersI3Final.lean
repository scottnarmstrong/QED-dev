/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Def
public import QED.ThreeLoopD.SetDMastersI3FAnalytic
public import QED.ThreeLoopD.SetDMastersGamma2
public import QED.ThreeLoopD.SetDMastersI2Def
public import QED.ThreeLoopD.SetDMastersI5Def
public import QED.ThreeLoopD.SetDMastersI8Def
public import QED.ThreeLoopD.SetDMastersI9Def
public import QED.ThreeLoopD.SetDMastersI12Def
public import QED.ThreeLoopD.SetDMastersI13Def
public import QED.ThreeLoopD.SetDMastersI15Def
import QED.ThreeLoopD.SetDMastersI3FValX
import QED.ThreeLoopD.SetDMastersI3Val8Identification
import QED.ThreeLoopD.SetDMastersI3IdentifyI3
import QED.ThreeLoopD.SetDMastersI3IdentifyDot
import QED.ThreeLoopD.SetDMastersI3IdentifyI12
import QED.ThreeLoopD.SetDMastersI3IdentifyI13
import QED.ThreeLoopD.SetDMastersI3IdentifyI14
import QED.ThreeLoopD.SetDMastersI3IdentifyI18
import QED.ThreeLoopD.SetDMastersI13R4

/-!
# The physical I₃ identity and truncated Laurent expansion

The six physical functions entering the IBP identity agree with the
normalized val8 values at nearby nonreal dimensions. Continuity at
punctured points transfers the identity to the Laurent expansion.
The expansion theorem takes the independently evaluated I₁₂ input.
-/

@[expose] public section

open Complex Filter Metric Set Topology

namespace QED.ThreeLoopD

/-- The Laporta–Remiddi master functions in their common Laurent normalization. -/
noncomputable def setDPhysicalMasters : SetDMasters where
  I2 := setDMasterI2
  I3 := setDMasterI3
  I5 := setDMasterI5
  I8 := setDMasterI8
  I9 := setDMasterI9
  I12 := setDMasterI12
  I13 := setDMasterI13
  I14 := setDMasterI14
  I15 := setDMasterI15
  I16 := setDMasterI16
  I18 := setDMasterI18

private theorem meromorphicAt_i3WireLaurent (a b c d e f : ℂ) :
    MeromorphicAt
      (fun z : ℂ => a * z⁻¹ ^ (3 : ℕ) + b * z⁻¹ ^ (2 : ℕ) + c * z⁻¹ + d + e * z + f * z ^ (2 : ℕ))
      0 := by
  have h := MeromorphicAt.id (0 : ℂ)
  have hi := h.inv
  exact (((((MeromorphicAt.const a _).mul (hi.pow 3)).add
    ((MeromorphicAt.const b _).mul (hi.pow 2))).add ((MeromorphicAt.const c _).mul hi)).add
    (MeromorphicAt.const d _)).add ((MeromorphicAt.const e _).mul h) |>.add
    ((MeromorphicAt.const f _).mul (h.pow 2))

private theorem i3Wire_eventually_continuous {f L : ℂ → ℂ} {n : ℕ}
    (h : HasTruncLaurent f L n) (hL : MeromorphicAt L 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt f z := by
  obtain ⟨R,hR,hEq⟩ := h
  change f =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => L z + z ^ n * R z) at hEq
  have hm := (hL.add (((MeromorphicAt.id _).pow n).mul hR.meromorphicAt)).congr hEq.symm
  exact hm.eventually_continuousAt

private theorem i3Wire_eventually_in_ball :
    ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 / 40 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 40)] with z hz
  simpa only [Metric.mem_ball, dist_zero_right] using hz

private theorem i3Physical_eventually_continuous :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt setDMasterI3 z ∧ ContinuousAt setDMasterI12 z ∧
      ContinuousAt setDMasterI13 z ∧ ContinuousAt setDMasterI14 z ∧
      ContinuousAt setDMasterI18 z := by
  have h13 := i3Wire_eventually_continuous hasTruncLaurent_setDMasterI13
    (show MeromorphicAt setDLaurentI13 0 from meromorphicAt_i3WireLaurent _ _ _ _ _ _)
  have h14 := i3Wire_eventually_continuous hasTruncLaurent_setDMasterI14
    (show MeromorphicAt setDLaurentI14 0 from meromorphicAt_i3WireLaurent _ _ _ _ _ _)
  have h18 := i3Wire_eventually_continuous hasTruncLaurent_setDMasterI18
    (show MeromorphicAt setDLaurentI18 0 from meromorphicAt_i3WireLaurent _ _ _ _ _ _)
  have hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < 1 / 40 :=
    nhdsWithin_le_nhds i3Wire_eventually_in_ball
  have hn : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := self_mem_nhdsWithin
  filter_upwards [hb, hn, meromorphicAt_setDMasterI12_zero.eventually_continuousAt,
    h13, h14, h18] with z hz h0 h12 h13' h14' h18'
  exact ⟨continuousAt_setDMasterI3 ((abs_re_le_norm z).trans_lt hz) h0,h12,h13',h14',h18'⟩

/-- The dotted IBP identity for the physical master functions. -/
theorem setDPhysicalMasters_I3Rel : setDPhysicalMasters.I3Rel setDI3F := by
  refine i3Rel_of_val8On_nonreal setDPhysicalMasters ?_ i3Physical_eventually_continuous
  have hb : ∀ᶠ z in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), ‖z‖ < 1 / 40 :=
    nhdsWithin_le_nhds i3Wire_eventually_in_ball
  filter_upwards [hb, self_mem_nhdsWithin, setDMasterI12_eq_val8Normalized_of_nonreal,
    setDMasterI13_eq_val8Normalized_of_nonreal] with z hz him h12 h13
  exact ⟨setDMasterI3_eq_val8Normalized_of_nonreal ((abs_re_le_norm z).trans_lt hz) him,
    h12, h13, setDMasterI14_eq_val8Normalized_of_nonreal him,
    setDMasterI18_eq_val8Normalized_of_nonreal him, setDI3F_eq_val8Normalized_of_nonreal hz him⟩

/-- The physical I₃ Laurent expansion, given the Laurent expansion of I₁₂. -/
theorem hasTruncLaurent_setDMasterI3_of_I12
    (h12 : HasTruncLaurent setDMasterI12 setDLaurentI12 3) :
    HasTruncLaurent setDMasterI3 setDLaurentI3 1 :=
  hasTruncLaurent_I3_of_I3Rel setDPhysicalMasters_I3Rel h12 hasTruncLaurent_setDMasterI13
    hasTruncLaurent_setDMasterI14 hasTruncLaurent_setDMasterI18

end QED.ThreeLoopD

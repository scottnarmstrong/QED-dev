/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterAtoms
public import QED.ThreeLoopE.SetEMastersI4OuterMovingEndpoint
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Set (e), master I₄: the four moving reciprocal sector charts

The five roots on the lower half ray are strictly ordered. Each
consecutive pair gives one chart from the unit interval, and its
normalized endpoint words satisfy the moving-root differential.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

deriving instance DecidableEq for I4OuterRoot

/-- The four reciprocal intervals on a lower half ray. -/
inductive I4ReciprocalSector
  | zeroProd | prodLeft | leftRight | rightOne
  deriving DecidableEq

/-- The starting root of the reciprocal interval. -/
def I4ReciprocalSector.start : I4ReciprocalSector → I4OuterRoot
  | .zeroProd => .zero
  | .prodLeft => .prod
  | .leftRight => .left
  | .rightOne => .right

/-- The terminating root of the reciprocal interval. -/
def I4ReciprocalSector.finish : I4ReciprocalSector → I4OuterRoot
  | .zeroProd => .prod
  | .prodLeft => .left
  | .leftRight => .right
  | .rightOne => .one

theorem i4_outer_half_root_chain {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) :
    0 < z * (1 - z) ∧ z * (1 - z) < z ∧ z < 1 - z ∧ 1 - z < 1 := by
  have hc : 0 < 1 - z := by linarith [hz.2]
  have hc₁ : 1 - z < 1 := sub_lt_self 1 hz.1
  exact ⟨mul_pos hz.1 hc, by simpa only [mul_one] using mul_lt_mul_of_pos_left hc₁ hz.1,
    by linarith [hz.2], hc₁⟩

theorem i4_outer_half_root_injective {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) :
    Function.Injective (I4OuterRoot.value z) := by
  obtain ⟨h0, h1, h2, h3⟩ := i4_outer_half_root_chain hz
  intro a b h
  cases a <;> cases b <;> first | rfl | simp only [I4OuterRoot.value] at h; linarith

theorem i4_outer_sector_start_lt_finish (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) : j.start.value z < j.finish.value z := by
  obtain ⟨h0, h1, h2, h3⟩ := i4_outer_half_root_chain hz
  cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem i4_outer_sector_root_avoids (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (e : I4OuterRoot) :
    e.value z ∉ Ioo (j.start.value z) (j.finish.value z) := by
  obtain ⟨h0, h1, h2, h3⟩ := i4_outer_half_root_chain hz
  intro h
  obtain ⟨hL, hR⟩ := h
  cases j <;> cases e <;>
    simp only [I4ReciprocalSector.start, I4ReciprocalSector.finish, I4OuterRoot.value] at hL hR <;>
      linarith

/-- The physical root position derivative along the ray. -/
def I4OuterRoot.velocity (z : ℝ) : I4OuterRoot → ℝ
  | .zero | .one => 0
  | .left => 1
  | .right => -1
  | .prod => 1 - 2 * z

theorem i4_hasDerivAt_outer_root_value (e : I4OuterRoot) (z : ℝ) :
    HasDerivAt (fun x => e.value x) (e.velocity z) z := by
  cases e with
  | zero => exact hasDerivAt_const z 0
  | one => exact hasDerivAt_const z 1
  | left => exact hasDerivAt_id' z
  | right => exact (hasDerivAt_id' z).const_sub 1
  | prod =>
    refine ((hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 1)).congr_deriv ?_
    dsimp only [I4OuterRoot.velocity, id_eq]
    ring

private theorem i4_outer_root_velocity_continuous (e : I4OuterRoot) :
    Continuous (fun z => e.velocity z) := by
  cases e <;> unfold I4OuterRoot.velocity <;> fun_prop

/-- The coordinate of a root in the sector's affine unit chart. -/
noncomputable def I4ReciprocalSector.chart (j : I4ReciprocalSector) (z : ℝ) (e : I4OuterRoot) : ℝ :=
  i4ReciprocalCoordinate (I4OuterRoot.value z) j.start j.finish e

/-- The derivative of the root coordinate in the moving chart. -/
noncomputable def I4ReciprocalSector.chartVelocity (j : I4ReciprocalSector)
    (z : ℝ) (e : I4OuterRoot) : ℝ :=
  let L := j.finish.value z - j.start.value z
  let dL := j.finish.velocity z - j.start.velocity z
  ((e.velocity z - j.start.velocity z) * L - (e.value z - j.start.value z) * dL) / L ^ 2

theorem i4_hasDerivAt_outer_chart (j : I4ReciprocalSector) {z : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) (e : I4OuterRoot) :
    HasDerivAt (fun t => j.chart t e) (j.chartVelocity z e) z :=
  ((i4_hasDerivAt_outer_root_value e z).sub (i4_hasDerivAt_outer_root_value j.start z)).div
    ((i4_hasDerivAt_outer_root_value j.finish z).sub (i4_hasDerivAt_outer_root_value j.start z))
    (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne'

theorem i4_outer_chart_velocity_continuous (j : I4ReciprocalSector) (e : I4OuterRoot) :
    ContinuousOn (fun z => j.chartVelocity z e) (Ioo 0 (1 / 2)) := by
  have hR (a : I4OuterRoot) : Continuous (fun z => a.value z) :=
    continuous_iff_continuousAt.mpr fun z => (i4_hasDerivAt_outer_root_value a z).continuousAt
  have hV := i4_outer_root_velocity_continuous
  exact (((hV e).sub (hV j.start)).mul ((hR j.finish).sub (hR j.start))).continuousOn.sub
      ((((hR e).sub (hR j.start)).mul ((hV j.finish).sub (hV j.start))).continuousOn) |>.div
      ((((hR j.finish).sub (hR j.start)).pow 2).continuousOn)
      (fun z hz => pow_ne_zero _ (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne')

theorem i4_outer_sector_chart_injective (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) : Function.Injective (j.chart z) := by
  intro a b hab
  have hL : j.finish.value z - j.start.value z ≠ 0 :=
    (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne'
  apply i4_outer_half_root_injective hz
  exact sub_left_inj.mp ((div_left_inj' hL).mp hab)

theorem i4_outer_sector_chart_avoids (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) (e : I4OuterRoot) :
    j.chart z e ∉ Ioo 0 1 := by
  intro h
  have hL := sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)
  exact i4_outer_sector_root_avoids j hz e
    ⟨sub_pos.mp ((div_pos_iff_of_pos_right hL).mp h.1),
      by linarith [(div_lt_one₀ hL).mp h.2]⟩

theorem i4_outer_sector_start_chart (j : I4ReciprocalSector) (z : ℝ) : j.chart z j.start = 0 := by
  simp [I4ReciprocalSector.chart, i4ReciprocalCoordinate]

theorem i4_outer_sector_finish_chart (j : I4ReciprocalSector) {z : ℝ}
    (hz : z ∈ Ioo 0 (1 / 2)) : j.chart z j.finish = 1 :=
  div_self (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne'

theorem i4_outer_sector_start_velocity (j : I4ReciprocalSector) (z : ℝ) :
    j.chartVelocity z j.start = 0 := by
  simp [I4ReciprocalSector.chartVelocity]

theorem i4_outer_sector_finish_velocity (j : I4ReciprocalSector) (z : ℝ) :
    j.chartVelocity z j.finish = 0 := by
  simp [I4ReciprocalSector.chartVelocity, mul_comm]

/-- Normalized GPL finite part at the far endpoint of one reciprocal sector. -/
noncomputable def i4OuterSectorGPL (j : I4ReciprocalSector) (w : List I4OuterRoot) (z : ℝ) : ℝ :=
  i4OuterMovingEndpoint j.chart j.start j.finish w z

theorem i4_hasDerivAt_outer_sector_gpl (j : I4ReciprocalSector) (w : List I4OuterRoot)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) :
    HasDerivAt (i4OuterSectorGPL j w)
      (i4OuterWordGapSum (i4OuterGapVariation (j.chart z) (j.chartVelocity z))
        j.start j.finish (i4OuterSectorGPL j) w z) z :=
  i4_outer_moving_endpoint_hasDerivAt (fun _ h e => i4_hasDerivAt_outer_chart j h e)
    (i4_outer_chart_velocity_continuous j) (fun _ h => i4_outer_sector_chart_injective j h)
    (fun z _ => i4_outer_sector_start_chart j z) (fun z _ => i4_outer_sector_start_velocity j z)
    (fun _ h => i4_outer_sector_finish_chart j h) (fun z _ => i4_outer_sector_finish_velocity j z)
    (fun _ h => i4_outer_sector_chart_avoids j h) w hz

end QED.ThreeLoopE

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorGPL

/-!
# Set (e), master I₄: letters of the moving sector differential

Physical root gaps factor into the linear and quadratic ray
polynomials. Normalizing the sector subtracts its width's
logarithmic derivative from each nonzero root gap.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- The nonconstant factors of all physical root gaps. -/
inductive I4SectorGapLetter
  | zero | one | half | quadratic
  deriving DecidableEq

/-- Logarithmic derivative of a ray factor. -/
noncomputable def I4SectorGapLetter.kernel (z : ℝ) : I4SectorGapLetter → ℝ
  | .zero => z⁻¹
  | .one => (z - 1)⁻¹
  | .half => (z - 1 / 2)⁻¹
  | .quadratic => (2 * z - 1) / (z ^ 2 - z + 1)

/-- Factor multiplicities of a physical root gap, independent of orientation. -/
def I4OuterRoot.gapFactors : I4OuterRoot → I4OuterRoot → List I4SectorGapLetter
  | .zero, .prod | .prod, .zero => [.zero, .one]
  | .zero, .left | .left, .zero | .right, .one | .one, .right => [.zero]
  | .zero, .right | .right, .zero | .left, .one | .one, .left => [.one]
  | .prod, .left | .left, .prod => [.zero, .zero]
  | .prod, .right | .right, .prod => [.one, .one]
  | .prod, .one | .one, .prod => [.quadratic]
  | .left, .right | .right, .left => [.half]
  | _, _ => []

theorem i4_outer_physical_gap_variation {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
    (a b : I4OuterRoot) :
    i4OuterGapVariation (I4OuterRoot.value z) (I4OuterRoot.velocity z) a b =
      ((a.gapFactors b).map (I4SectorGapLetter.kernel z)).sum := by
  have hz0 : z ≠ 0 := hz.1.ne'
  have hz1 : z - 1 ≠ 0 := ne_of_lt (by linarith [hz.2])
  have hz2 : z - 1 / 2 ≠ 0 := sub_ne_zero.mpr hz.2.ne
  have hq : z ^ 2 - z + 1 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (z - 1 / 2)])
  obtain ⟨h0, h1, h2, h3⟩ := i4_outer_half_root_chain hz
  have hZK := h0.ne
  have hZC := (h0.trans (h1.trans h2)).ne
  have hKL := h1.ne
  have hKC := (h1.trans h2).ne
  have hKO := (h1.trans (h2.trans h3)).ne
  have hLC := h2.ne
  have hLO := (h2.trans h3).ne
  have hCO := h3.ne
  have hθ : -1 + z * 2 ≠ 0 := ne_of_lt (by linarith [hz.2])
  have hq' : 1 - z + z ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (z - 1 / 2)])
  cases a <;> cases b <;>
    simp only [i4OuterGapVariation, I4OuterRoot.velocity, I4OuterRoot.value,
      I4OuterRoot.gapFactors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      I4SectorGapLetter.kernel, sub_self, zero_div]
  all_goals
    field_simp [hz0, hz1, hz2, hq, sub_ne_zero, hZK, hZK.symm, hZC, hZC.symm,
      hKL, hKL.symm, hKC, hKC.symm, hKO, hKO.symm, hLC, hLC.symm, hLO, hLO.symm,
      hCO, hCO.symm, hz0.symm]
    ring
  all_goals
    field_simp [hθ, hq']
    ring
  all_goals
    have he := mul_inv_cancel₀ hθ
    first | linear_combination 2 * he | linear_combination -2 * he

theorem i4_outer_chart_gap_variation (j : I4ReciprocalSector)
    {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2)) {a b : I4OuterRoot} (hab : a ≠ b) :
    i4OuterGapVariation (j.chart z) (j.chartVelocity z) a b =
      ((a.gapFactors b).map (I4SectorGapLetter.kernel z)).sum -
        ((j.finish.gapFactors j.start).map (I4SectorGapLetter.kernel z)).sum := by
  rw [← i4_outer_physical_gap_variation hz, ← i4_outer_physical_gap_variation hz]
  have hL := (sub_pos.mpr (i4_outer_sector_start_lt_finish j hz)).ne'
  have hN := sub_ne_zero.mpr ((i4_outer_half_root_injective hz).ne hab)
  have he : j.chart z a - j.chart z b =
      (a.value z - b.value z) / (j.finish.value z - j.start.value z) := by
    simp only [I4ReciprocalSector.chart, i4ReciprocalCoordinate, ← sub_div,
      sub_sub_sub_cancel_right]
  simp only [i4OuterGapVariation, he, I4ReciprocalSector.chartVelocity]
  field_simp [hL, hN]
  ring

end QED.ThreeLoopE

end

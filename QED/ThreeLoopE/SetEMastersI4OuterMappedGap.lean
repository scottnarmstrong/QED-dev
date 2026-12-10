/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterMappedRay
public import QED.ThreeLoopE.SetEMastersI4OuterSectorGap
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Set (e), master I₄: moving gap kernels in the harmonic coordinate

The fractional-linear substitution sends the gap letters to
linear combinations of the three reciprocal harmonic kernels
and the logarithmic derivative of the transformed quadratic.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

/-- Reciprocal kernels after mapping the lower half ray to the unit interval. -/
inductive I4MappedGapLetter
  | zero | one | negOne | quadratic
  deriving DecidableEq

/-- Kernel of a mapped gap letter, with the reciprocal sign convention. -/
noncomputable def I4MappedGapLetter.kernel (x : ℝ) : I4MappedGapLetter → ℝ
  | .zero => x⁻¹
  | .one => (x - 1)⁻¹
  | .negOne => (x + 1)⁻¹
  | .quadratic => (2 * x + 1) / (x ^ 2 + x + 1)

/-- Linear map on letters induced by the coordinate change. -/
def I4SectorGapLetter.mapped : I4SectorGapLetter → List (ℤ × I4MappedGapLetter)
  | .zero => [(1, .zero), (-1, .negOne)]
  | .one => [(-1, .negOne)]
  | .half => [(1, .one), (-1, .negOne)]
  | .quadratic => [(1, .quadratic), (-2, .negOne)]

theorem i4_outer_half_map_mem {x : ℝ} (hx : x ∈ Ioo 0 1) :
    i4OuterHalfMap x ∈ Ioo 0 (1 / 2) := by
  have h : 0 < 1 + x := by linarith [hx.1]
  exact ⟨div_pos hx.1 h, (div_lt_iff₀ h).mpr (by linarith [hx.2])⟩

theorem i4_outer_hasDerivAt_half_map {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt i4OuterHalfMap ((1 + x)⁻¹ ^ 2) x := by
  have hN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
  have H := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) hN
  refine H.congr_deriv ?_
  rw [inv_pow]
  field_simp [hN]
  ring

theorem i4_outer_mapped_gap_kernel {x : ℝ} (hx : x ∈ Ioo 0 1) (e : I4SectorGapLetter) :
    (1 + x)⁻¹ ^ 2 * e.kernel (i4OuterHalfMap x) =
      (e.mapped.map fun q => (q.1 : ℝ) * q.2.kernel x).sum := by
  have h₀ := hx.1.ne'
  have h₁ : x - 1 ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hN : 1 + x ≠ 0 := (add_pos zero_lt_one hx.1).ne'
  have hN' : x + 1 ≠ 0 := (add_pos hx.1 zero_lt_one).ne'
  have hQ : x ^ 2 + x + 1 ≠ 0 := (add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg x) hx.1.le) zero_lt_one).ne'
  have hZ : i4OuterHalfMap x - 1 ≠ 0 := by
    have H := i4_outer_half_map_mem hx
    exact ne_of_lt (by linarith [H.2])
  have hH : i4OuterHalfMap x - 1 / 2 ≠ 0 :=
    sub_ne_zero.mpr (i4_outer_half_map_mem hx).2.ne
  have hT : i4OuterHalfMap x ^ 2 - i4OuterHalfMap x + 1 ≠ 0 := by
    have h := sq_nonneg (i4OuterHalfMap x - 1 / 2)
    exact ne_of_gt (by nlinarith)
  cases e <;>
    norm_num [I4SectorGapLetter.kernel, I4SectorGapLetter.mapped, I4MappedGapLetter.kernel]
  all_goals
    simp only [i4OuterHalfMap] at hZ hH hT ⊢
    field_simp [h₀, h₁, hN, hN', hQ, hZ, hH, hT]
    ring_nf
  case half =>
    have he := mul_inv_cancel₀ (show -1 + x ≠ 0 from ne_of_lt (by linarith [hx.2]))
    linear_combination (2 + 2 * x) * he
  case quadratic =>
    have he := mul_inv_cancel₀ (show 1 + x + x ^ 2 ≠ 0 from ne_of_gt
      (by nlinarith [hx.1, sq_nonneg x]))
    linear_combination -(2 + 2 * x) * he

end QED.ThreeLoopE

end

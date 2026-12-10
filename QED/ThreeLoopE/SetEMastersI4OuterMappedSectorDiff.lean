/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterMappedGap
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Set (e), master I₄: mapped moving-sector differentials

The sector differential in the harmonic coordinate is a sum
over one-letter deletions with integer combinations of the
mapped gap kernels.
-/

@[expose] public section

open Set Real

namespace QED.ThreeLoopE

abbrev I4MappedGapTerm := ℤ × I4MappedGapLetter

/-- Apply the half-ray map to a product of gap factors. -/
def i4MappedGapFactors (u : List I4SectorGapLetter) : List I4MappedGapTerm :=
  u.flatMap I4SectorGapLetter.mapped

/-- Transformed normalized gap differential coefficients. -/
def i4MappedNormalizedGap (j : I4ReciprocalSector) (a b : I4OuterRoot) :
    List I4MappedGapTerm :=
  if a = b then [] else
    i4MappedGapFactors (a.gapFactors b) ++
      (i4MappedGapFactors (j.finish.gapFactors j.start)).map (fun q => (-q.1, q.2))

/-- Value of a linear combination of mapped gap kernels. -/
noncomputable def i4MappedGapValue (x : ℝ) (u : List I4MappedGapTerm) : ℝ :=
  (u.map fun q => (q.1 : ℝ) * q.2.kernel x).sum

private theorem i4_mapped_gap_value_append (x : ℝ) (u v : List I4MappedGapTerm) :
    i4MappedGapValue x (u ++ v) = i4MappedGapValue x u + i4MappedGapValue x v := by
  simp only [i4MappedGapValue, List.map_append, List.sum_append]

private theorem i4_mapped_gap_value_neg (x : ℝ) (u : List I4MappedGapTerm) :
    i4MappedGapValue x (u.map fun q => (-q.1, q.2)) = -i4MappedGapValue x u := by
  induction u with
  | nil => simp [i4MappedGapValue]
  | cons q u ih =>
    simp only [i4MappedGapValue, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, Int.cast_neg, neg_mul] at ih ⊢
    rw [ih, neg_add]

private theorem i4_mapped_gap_factors_value {x : ℝ} (hx : x ∈ Ioo 0 1)
    (u : List I4SectorGapLetter) :
    i4MappedGapValue x (i4MappedGapFactors u) =
      (1 + x)⁻¹ ^ 2 * (u.map (I4SectorGapLetter.kernel (i4OuterHalfMap x))).sum := by
  induction u with
  | nil => simp [i4MappedGapFactors, i4MappedGapValue]
  | cons e u ih =>
    rw [i4MappedGapFactors, List.flatMap_cons, i4_mapped_gap_value_append,
      show u.flatMap I4SectorGapLetter.mapped = i4MappedGapFactors u from rfl, ih]
    rw [show i4MappedGapValue x e.mapped = (1 + x)⁻¹ ^ 2 * e.kernel (i4OuterHalfMap x)
      from (i4_outer_mapped_gap_kernel hx e).symm]
    simp only [List.map_cons, List.sum_cons, mul_add]

theorem i4_mapped_normalized_gap_value {x : ℝ} (hx : x ∈ Ioo 0 1)
    (j : I4ReciprocalSector) (a b : I4OuterRoot) :
    i4MappedGapValue x (i4MappedNormalizedGap j a b) =
      (1 + x)⁻¹ ^ 2 * i4OuterGapVariation (j.chart (i4OuterHalfMap x))
        (j.chartVelocity (i4OuterHalfMap x)) a b := by
  by_cases hab : a = b
  · subst b
    simp [i4MappedNormalizedGap, i4MappedGapValue, i4OuterGapVariation]
  · rw [i4MappedNormalizedGap, ite_eq_right hab, i4_mapped_gap_value_append,
      i4_mapped_gap_value_neg, i4_mapped_gap_factors_value hx,
      i4_mapped_gap_factors_value hx, i4_outer_chart_gap_variation j (i4_outer_half_map_mem hx) hab]
    ring

private theorem i4_outer_word_gap_sum_smul {α : Type*} (l : α → α → ℝ)
    (F : List α → ℝ → ℝ) (a b : α) (w : List α) (c x : ℝ) :
    i4OuterWordGapSum (fun e f => c * l e f) a b F w x =
      c * i4OuterWordGapSum l a b F w x := by
  induction w generalizing F b with
  | nil => simp [i4OuterWordGapSum]
  | cons e w ih =>
    simp only [i4OuterWordGapSum]
    rw [ih]
    ring

private theorem i4_outer_word_gap_sum_comp {α : Type*} (l : α → α → ℝ)
    (F : List α → ℝ → ℝ) (g : ℝ → ℝ) (a b : α) (w : List α) (x : ℝ) :
    i4OuterWordGapSum l a b (fun u t => F u (g t)) w x =
      i4OuterWordGapSum l a b F w (g x) := by
  induction w generalizing F b with
  | nil => rfl
  | cons e w ih => simp only [i4OuterWordGapSum, ih]

theorem i4_hasDerivAt_outer_sector_gpl_mapped (j : I4ReciprocalSector)
    (w : List I4OuterRoot) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun t => i4OuterSectorGPL j w (i4OuterHalfMap t))
      (i4OuterWordGapSum (fun a b => i4MappedGapValue x (i4MappedNormalizedGap j a b))
        j.start j.finish (fun u t => i4OuterSectorGPL j u (i4OuterHalfMap t)) w x) x := by
  have H := (i4_hasDerivAt_outer_sector_gpl j w (i4_outer_half_map_mem hx)).comp x
    (i4_outer_hasDerivAt_half_map hx)
  refine H.congr_deriv ?_
  simp only [i4_mapped_normalized_gap_value hx, i4_outer_word_gap_sum_smul,
    i4_outer_word_gap_sum_comp]
  exact mul_comm _ _

end QED.ThreeLoopE

end

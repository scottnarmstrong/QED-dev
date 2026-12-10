/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterSectorGap
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# Set (e), master I₄: initial expansions of physical root-gap logarithms

Every nonzero physical gap is a product of the positive ray
factors. Only the factor z contributes an initial logarithm, and
the constant term of every root-gap logarithm is zero.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- Positive representative of a factor of a physical gap. -/
def I4SectorGapLetter.factor (z : ℝ) : I4SectorGapLetter → ℝ
  | .zero => z
  | .one => 1 - z
  | .half => 1 - 2 * z
  | .quadratic => z ^ 2 - z + 1

private theorem i4_sector_gap_factor_pos {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
    (e : I4SectorGapLetter) : 0 < e.factor z := by
  cases e <;> simp only [I4SectorGapLetter.factor]
  · exact hz.1
  · linarith [hz.2]
  · linarith [hz.2]
  · nlinarith [sq_nonneg (z - 1 / 2)]

private theorem i4_outer_gap_abs_factor {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
    (a b : I4OuterRoot) :
    |a.value z - b.value z| =
      if a = b then 0 else ((a.gapFactors b).map (I4SectorGapLetter.factor z)).prod := by
  obtain ⟨h0, h1, h2, h3⟩ := i4_outer_half_root_chain hz
  cases a <;> cases b <;>
    norm_num [I4OuterRoot.value, I4OuterRoot.gapFactors, I4SectorGapLetter.factor]
  all_goals try linarith [hz.1, hz.2]
  all_goals
    first
    | rw [abs_of_nonneg (by linarith [hz.1, hz.2])]
    | rw [abs_of_nonpos (by linarith [hz.1, hz.2])]
    ring_nf
  all_goals
    rw [abs_of_pos (show 0 < 1 - z by linarith [hz.2])]
    ring

private theorem i4_outer_gap_log_prod {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
    (u : List I4SectorGapLetter) :
    log ((u.map (I4SectorGapLetter.factor z)).prod) =
      (u.map fun q => log (q.factor z)).sum := by
  have hp (v : List I4SectorGapLetter) : 0 < (v.map (I4SectorGapLetter.factor z)).prod := by
    induction v with
    | nil => exact zero_lt_one
    | cons e v ih => exact mul_pos (i4_sector_gap_factor_pos hz e) ih
  induction u with
  | nil => simp
  | cons e u ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [log_mul (i4_sector_gap_factor_pos hz e).ne' (hp u).ne', ih]

theorem i4_outer_gap_log_value {z : ℝ} (hz : z ∈ Ioo 0 (1 / 2))
    (a b : I4OuterRoot) :
    log (a.value z - b.value z) = ((a.gapFactors b).map fun q => log (q.factor z)).sum := by
  rw [← log_abs, i4_outer_gap_abs_factor hz]
  by_cases hab : a = b
  · subst b
    cases a <;> simp [I4OuterRoot.gapFactors]
  · rw [ite_eq_right hab, i4_outer_gap_log_prod hz]

private theorem i4_sector_gap_factor_log_expansion (e : I4SectorGapLetter) :
    I4OuterLogExpansion (𝓝[>] 0) (fun z => log (e.factor z)) (if e = .zero then X else 0) := by
  by_cases he : e = .zero
  · subst e
    exact i4_outer_log_expansion_log (𝓝[>] 0)
  rw [ite_eq_right he]
  have h₀ : e.factor 0 = 1 := by
    cases e <;> first | exact (he rfl).elim | norm_num [I4SectorGapLetter.factor]
  have hD₁ : DifferentiableAt ℝ (fun z => e.factor z) 0 := by
    cases e <;> simp only [I4SectorGapLetter.factor] <;> fun_prop
  have hn : e.factor 0 ≠ 0 := by rw [h₀]; exact one_ne_zero
  have hD := (Real.differentiableAt_log hn).comp 0 hD₁
  simpa only [Function.comp_def, h₀, log_one, map_zero] using
    i4_outer_log_expansion_of_differentiable hD

private theorem i4_outer_gap_log_sum_expansion (u : List I4SectorGapLetter) :
    ∃ P : Polynomial ℝ, P.coeff 0 = 0 ∧
      I4OuterLogExpansion (𝓝[>] 0) (fun z => (u.map fun q => log (q.factor z)).sum) P := by
  induction u with
  | nil =>
    exact ⟨0, coeff_zero 0, by
      simpa only [map_zero, List.map_nil, List.sum_nil] using
        i4_outer_log_expansion_const (𝓝[>] 0) 0⟩
  | cons e u ih =>
    obtain ⟨P, hP, h⟩ := ih
    let Q : Polynomial ℝ := if e = .zero then X else 0
    exact ⟨Q + P, by
      rw [coeff_add, hP, add_zero]
      dsimp only [Q]
      split <;> simp,
      i4_outer_log_expansion_add (i4_sector_gap_factor_log_expansion e) h⟩

theorem i4_outer_gap_log_expansion (a b : I4OuterRoot) :
    ∃ P : Polynomial ℝ, P.coeff 0 = 0 ∧
      I4OuterLogExpansion (𝓝[>] 0) (fun z => log (a.value z - b.value z)) P := by
  obtain ⟨P, hP, h⟩ := i4_outer_gap_log_sum_expansion (a.gapFactors b)
  refine ⟨P, hP, i4_outer_log_expansion_congr h ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
  exact (i4_outer_gap_log_value hz a b).symm

end QED.ThreeLoopE

end

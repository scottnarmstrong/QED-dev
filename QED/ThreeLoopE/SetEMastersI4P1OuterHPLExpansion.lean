/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
public import QED.Polylog.HPLRegular
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLRate
import QED.Polylog.HPLLowWeight

/-!
# Set (e), master I₄: logarithmic polynomial of a harmonic word

Shuffle regularization gives the polynomial in the endpoint logarithm.
The coefficients are convergent words, and their endpoint remainders
vanish against every logarithmic power.
-/

@[expose] public section

open Set Real Filter Topology Polynomial QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

/-- Shuffle regularization with the endpoint values as polynomial coefficients. -/
noncomputable def i4OuterHPLPolynomial (w : List Letter) : Polynomial ℝ :=
  ((regExpandWord w).map fun (c, n, v) => C (c : ℝ) * (-X) ^ n * C (hpl v 1)).sum

theorem i4_tendsto_sub_to_one :
    Tendsto (fun u : ℝ => 1 - u) (𝓝[>] 0) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · simpa only [sub_zero, id_eq] using
      (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_sub 1
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact sub_lt_self 1 hu

theorem i4_outer_hpl_expansion_one (w : List Letter) :
    I4OuterLogExpansion (𝓝[>] 0) (fun u => hpl w (1 - u)) (i4OuterHPLPolynomial w) := by
  unfold i4OuterHPLPolynomial
  have H (v : List Letter) (hv : v.head? ≠ some one) :
      I4OuterLogExpansion (𝓝[>] 0) (fun u => hpl v (1 - u)) (C (hpl v 1)) := by
    intro k
    simpa only [eval_C, Function.comp_def, sub_sub_cancel] using
      (i4_outer_hpl_remainder_one hv k).comp i4_tendsto_sub_to_one
  have hL : I4OuterLogExpansion (𝓝[>] 0) (fun u => -log u) (-X) := by
    have h := i4_outer_log_expansion_mul_const (i4_outer_log_expansion_log (𝓝[>] 0)) (-1)
    simpa only [neg_one_mul, map_neg, map_one] using h
  have hh (t : ℚ × ℕ × List Letter) (ht : t ∈ regExpandWord w) :
      I4OuterLogExpansion (𝓝[>] 0)
        (fun u => (t.1 : ℝ) * (-log u) ^ t.2.1 * hpl t.2.2 (1 - u))
        (C (t.1 : ℝ) * (-X) ^ t.2.1 * C (hpl t.2.2 1)) :=
    i4_outer_log_expansion_mul
      (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow hL _) _)
      (H _ (head_ne_one_of_mem_regExpandWord w ht))
  refine i4_outer_log_expansion_congr
    (i4_outer_log_expansion_sum (regExpandWord w) _ _ hh) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  have hu' : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [hpl_eq_regExpand w hu', hpl_one hu', sub_sub_cancel]
  rfl

end QED.ThreeLoopE

end

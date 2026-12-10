/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2OuterHPLAtOne
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QED.ThreeLoopE.SetEMastersI4P2OuterHPLZeroRate
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLRate

/-!
# Set (e), master I₄: the quadratic harmonic integral

The reciprocal coefficients need the first-order HPL expansions.
Their logarithmic terms cancel and their constant terms contribute
`3π²` at zero.
-/

public section

open MeasureTheory Set Real Filter Topology QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopE

open Letter

private noncomputable def i4P2HPLRegularAtZero (x : ℝ) : ℝ :=
  (i4P2HPLTerms.map fun (a, b, _, w) => (a * x + b) * hpl w x).sum

private theorem i4_tendsto_p2_hpl_regular_zero :
    Tendsto i4P2HPLRegularAtZero (𝓝[>] 0) (𝓝 0) := by
  have ha : ∀ t ∈ i4P2HPLTerms, ¬AllZero t.2.2.2 ∨ t.2.1 = 0 := by
    simp [i4P2HPLTerms, AllZero]
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  unfold i4P2HPLRegularAtZero
  have H (t : I4HPLTerm) (ht : t ∈ i4P2HPLTerms) :
      Tendsto (fun x => (t.1 * x + t.2.1) * hpl t.2.2.2 x) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨a, b, c, w⟩ := t
    by_cases hw : AllZero w
    · have hb : b = 0 := (ha _ ht).resolve_left (not_not.mpr hw)
      have h := (i4_tendsto_rpow_mul_log_pow 1 one_pos w.length).const_mul
        (a / (w.length.factorial : ℝ))
      rw [mul_zero] at h
      refine h.congr fun x => ?_
      simp only [rpow_one, hb, add_zero, hpl_of_allZero hw]
      ring
    · simpa only [mul_zero] using
        (((hx.const_mul a).add_const b).mul (tendsto_hpl_zero hw))
  have hzero (l : List I4HPLTerm) : (l.map fun _ => (0 : ℝ)).sum = 0 := by
    induction l <;> simp [*]
  simpa only [hzero] using (tendsto_list_sum i4P2HPLTerms H)

theorem i4_tendsto_p2_hpl_prim_zero :
    Tendsto i4P2HPLPrim (𝓝[>] 0) (𝓝 (3 * π ^ 2)) := by
  have h0 := (i4_tendsto_hpl_zero_log_ratio (e := negOne) (by decide)).const_mul (-18)
  have h1 :=
    (i4_tendsto_hpl_zero_mixed_tail_ratio (e := negOne) (w := [negOne])
      (by decide) (by decide)).const_mul (36)
  have h2 := (i4_tendsto_hpl_zero_log_ratio (e := one) (by decide)).const_mul (18)
  have h3 := ((i4_tendsto_hpl_short_ratio (e := negOne) (by decide)).sub_const 1).const_mul (-π ^ 2)
  have h4 := (i4_tendsto_hpl_log_ratio (e := negOne) (by decide)).const_mul (-84)
  have h5 :=
    (i4_tendsto_hpl_mixed_tail_ratio (e := negOne) (w := [zero, negOne])
      (by decide) (by decide)).const_mul (30)
  have h6 :=
    (i4_tendsto_hpl_mixed_tail_ratio (e := negOne) (w := [negOne])
      (by decide) (by decide)).const_mul (150)
  have h7 :=
    (i4_tendsto_hpl_mixed_tail_ratio (e := negOne) (w := [negOne, zero])
      (by decide) (by decide)).const_mul (30)
  have h8 :=
    (i4_tendsto_hpl_mixed_tail_ratio (e := negOne) (w := [negOne, negOne])
      (by decide) (by decide)).const_mul (-60)
  have h9 := ((i4_tendsto_hpl_short_ratio (e := one) (by decide)).sub_const 1).const_mul (4 * π ^ 2)
  have h10 := (i4_tendsto_hpl_log_ratio (e := one) (by decide)).const_mul (84)
  have h11 :=
    (i4_tendsto_hpl_mixed_tail_ratio (e := one) (w := [zero, negOne])
      (by decide) (by decide)).const_mul (48)
  have h12 :=
    (i4_tendsto_hpl_mixed_tail_ratio (e := one) (w := [one, zero])
      (by decide) (by decide)).const_mul (48)
  have s0 := (i4_tendsto_p2_hpl_regular_zero).add h0
  have s4 := ((((s0).add h1).add h2).add h3).add h4
  have s8 := ((((s4).add h5).add h6).add h7).add h8
  have s12 := ((((s8).add h9).add h10).add h11).add h12
  have h := (s12).add_const (3 * π ^ 2)
  simp only [sub_self, mul_zero, add_zero, zero_add] at h
  refine h.congr fun x => ?_
  simp only [i4P2HPLPrim, i4P2HPLRegularAtZero, i4P2HPLTerms, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, div_eq_mul_inv]
  ring

theorem i4_integral_p2_hpl_density (hi : IntegrableOn i4P2HPLDensity (Ioo 0 1)) :
    (∫ x in Ioo (0 : ℝ) 1, i4P2HPLDensity x) =
      -5 * π ^ 2 * zeta3 - 41 * π ^ 4 / 30 + 132 * zeta5 - 36 * zeta3 + 14 * π ^ 2 := by
  have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hi
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun _ hx => i4_hasDerivAt_p2_hpl_prim hx) hI i4_tendsto_p2_hpl_prim_zero
      i4_tendsto_p2_hpl_prim_one]
  ring

end QED.ThreeLoopE

end

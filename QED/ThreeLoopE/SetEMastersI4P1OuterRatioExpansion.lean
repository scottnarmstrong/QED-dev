/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterFactorPolylog

/-!
# Set (e), master I₄: endpoint expansions of affine ratios

Ratios of affine functions and their complements have at most one
affine factor in their numerator and denominator. Their logarithms
and polylogarithms therefore use the factored endpoint formulas.
-/

@[expose] public section

open Set Real Filter Topology Polynomial QED.TwoLoop.UnitXClose

namespace QED.ThreeLoopE

/-- An affine-over-affine argument, with the endpoint coordinate excluded only when needed. -/
noncomputable def i4OuterAffineRatio (a b c d t : ℝ) : ℝ := (a + b * t) / (c + d * t)

/-- Constant and affine factors for a ratio. -/
noncomputable def i4OuterRatioData (a b c d : ℝ) : ℝ × List (ℤ × ℝ) :=
  let an := if b = 0 then a else b
  let ad := if d = 0 then c else d
  let u := if b = 0 then [] else [(1, -a / b)]
  let v := if d = 0 then [] else [(-1, -c / d)]
  (an / ad, u ++ v)

theorem i4_outer_ratio_factor_eq (a b c d t : ℝ) :
    i4OuterAffineRatio a b c d t =
      i4OuterFactor (i4OuterRatioData a b c d).1 (i4OuterRatioData a b c d).2 t := by
  have hn (hb : b ≠ 0) : a + b * t = b * (t - -a / b) := by
    field_simp
    ring
  have hd (hd : d ≠ 0) : c + d * t = d * (t - -c / d) := by
    field_simp
    ring
  by_cases hb : b = 0 <;> by_cases he : d = 0 <;>
    simp [i4OuterAffineRatio, i4OuterRatioData, i4OuterFactor, hb, he] <;> first
      | rw [hn hb, hd he]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
      | rw [hn hb]; simp only [div_eq_mul_inv]; ring
      | rw [hd he]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

private theorem i4_outer_ratio_data_nonzero {a b c d : ℝ}
    (hu : a ≠ 0 ∨ b ≠ 0) (hv : c ≠ 0 ∨ d ≠ 0) : (i4OuterRatioData a b c d).1 ≠ 0 := by
  have hn : (if b = 0 then a else b) ≠ 0 := by
    split
    · exact hu.resolve_right (fun k => k ‹b = 0›)
    · assumption
  have hd : (if d = 0 then c else d) ≠ 0 := by
    split
    · exact hv.resolve_right (fun k => k ‹d = 0›)
    · assumption
  exact div_ne_zero hn hd

private theorem i4_outer_affine_eventually_ne {c d e s : ℝ} (hs : s ≠ 0)
    (h : c ≠ 0 ∨ d ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), c + d * (e + s * t) ≠ 0 := by
  by_cases h₀ : c + d * e = 0
  · have hd : d ≠ 0 := by
      intro hd
      subst d
      have hc : c = 0 := by simpa using h₀
      exact h.elim (fun h => h hc) (fun h => h rfl)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have he : c + d * (e + s * t) = d * s * t := by linear_combination h₀
    rw [he]
    exact mul_ne_zero (mul_ne_zero hd hs) ht.ne'
  · have he : ContinuousAt (fun t : ℝ => c + d * (e + s * t)) 0 := by fun_prop
    have hh : c + d * (e + s * 0) ≠ 0 := by simpa using h₀
    exact (he.eventually_ne hh).filter_mono nhdsWithin_le_nhds

/-- The logarithmic expansion of a ratio of affine functions. -/
noncomputable def i4OuterRatioLogPolynomial (a b c d e s : ℝ) : Polynomial ℝ :=
  let q := i4OuterRatioData a b c d
  i4OuterLogFactorPolynomial q.1 q.2 e s

/-- The dilogarithm expansion of a ratio of affine functions. -/
noncomputable def i4OuterRatioDilogPolynomial (a b c d e s : ℝ) : Polynomial ℝ :=
  let q := i4OuterRatioData a b c d
  i4OuterDilogFactorPolynomial q.1 q.2 e s

/-- The trilogarithm expansion of a ratio of affine functions. -/
noncomputable def i4OuterRatioTrilogPolynomial (a b c d e s : ℝ) : Polynomial ℝ :=
  let q := i4OuterRatioData a b c d
  i4OuterTrilogFactorPolynomial q.1 q.2 e s

theorem i4_outer_ratio_log_expansion {a b c d e s : ℝ} (hs : s ≠ 0)
    (hu : a ≠ 0 ∨ b ≠ 0) (hv : c ≠ 0 ∨ d ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0) (fun t => log (i4OuterAffineRatio a b c d (e + s * t)))
      (i4OuterRatioLogPolynomial a b c d e s) := by
  simp_rw [i4_outer_ratio_factor_eq a b c d]
  exact i4_outer_log_expansion_factor (i4_outer_ratio_data_nonzero hu hv) hs _

theorem i4_outer_ratio_comp_log_expansion {a b c d e s : ℝ} (hs : s ≠ 0)
    (hv : c ≠ 0 ∨ d ≠ 0) (hw : c - a ≠ 0 ∨ d - b ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun t => log (1 - i4OuterAffineRatio a b c d (e + s * t)))
      (i4OuterRatioLogPolynomial (c - a) (d - b) c d e s) := by
  refine i4_outer_log_expansion_congr (i4_outer_ratio_log_expansion hs hw hv) ?_
  filter_upwards [i4_outer_affine_eventually_ne (e := e) hs hv] with t ht
  congr 1
  unfold i4OuterAffineRatio
  field_simp
  ring

theorem i4_outer_ratio_dilog_expansion {a b c d e s : ℝ} (hs : s ≠ 0)
    (hu : a ≠ 0 ∨ b ≠ 0) (hv : c ≠ 0 ∨ d ≠ 0) (hw : c - a ≠ 0 ∨ d - b ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun t => i4RealDilog (i4OuterAffineRatio a b c d (e + s * t)))
      (i4OuterRatioDilogPolynomial a b c d e s) := by
  have hL := i4_outer_ratio_comp_log_expansion (e := e) hs hv hw
  simp_rw [i4_outer_ratio_factor_eq a b c d] at hL ⊢
  exact i4_outer_dilog_factor_expansion (i4_outer_ratio_data_nonzero hu hv) hs _ hL

theorem i4_outer_ratio_dilogI_expansion {a b c d e s : ℝ} (hs : s ≠ 0)
    (hu : a ≠ 0 ∨ b ≠ 0) (hv : c ≠ 0 ∨ d ≠ 0)
    (hlt : ∀ᶠ t in 𝓝[>] 0, i4OuterAffineRatio a b c d (e + s * t) < 1) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun t => dilogI (i4OuterAffineRatio a b c d (e + s * t)))
      (i4OuterRatioDilogPolynomial a b c d e s) := by
  have hw : c - a ≠ 0 ∨ d - b ≠ 0 := by
    by_contra! h
    obtain ⟨t, hden, hlt⟩ := ((i4_outer_affine_eventually_ne (e := e) hs hv).and hlt).exists
    rw [i4OuterAffineRatio, ← sub_eq_zero.mp h.1, ← sub_eq_zero.mp h.2, div_self hden] at hlt
    exact (lt_irrefl 1) hlt
  refine i4_outer_log_expansion_congr (i4_outer_ratio_dilog_expansion hs hu hv hw) ?_
  filter_upwards [hlt] with t ht
  rw [i4RealDilog, ite_eq_left ht]

theorem i4_outer_ratio_trilog_expansion {a b c d e s : ℝ} (hs : s ≠ 0)
    (hu : a ≠ 0 ∨ b ≠ 0) (hv : c ≠ 0 ∨ d ≠ 0)
    (hlt : ∀ᶠ t in 𝓝[>] 0, i4OuterAffineRatio a b c d (e + s * t) < 1) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun t => i4Trilog (i4OuterAffineRatio a b c d (e + s * t)))
      (i4OuterRatioTrilogPolynomial a b c d e s) := by
  simp_rw [i4_outer_ratio_factor_eq a b c d] at hlt ⊢
  exact i4_outer_trilog_factor_expansion (i4_outer_ratio_data_nonzero hu hv) hs _ hlt

end QED.ThreeLoopE

end

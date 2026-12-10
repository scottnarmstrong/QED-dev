/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterLogSqExpansion
public import QED.ThreeLoopE.SetEMastersI4P2ScaleRatioSq

/-!
# Set (e), master I₄: branch selection for outer log squares

The leading coefficients of shifted affine functions determine the
one-sided signs of any affine ratio. This selects the log-square
formula and its endpoint polynomial at each boundary.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The nonzero leading term of a nonzero affine function at a punctured endpoint. -/
noncomputable def i4OuterAffineLead (a b e s : ℝ) : ℝ :=
  if a + b * e = 0 then b * s else a + b * e

/-- Leading coefficient of the quotient of two affine functions. -/
noncomputable def i4OuterRatioLead (a b c d e s : ℝ) : ℝ :=
  i4OuterAffineLead a b e s / i4OuterAffineLead c d e s

private theorem i4_outer_affine_sign_same {a b e s : ℝ} (hs : s ≠ 0) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < (a + b * (e + s * u)) * i4OuterAffineLead a b e s := by
  by_cases he : a + b * e = 0
  · have hb : b ≠ 0 := by
      intro hb
      subst b
      exact h.elim (fun h => h (by simpa using he)) (fun h => h rfl)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have h₀ : a + b * (e + s * u) = b * s * u := by linear_combination he
    rw [i4OuterAffineLead, ite_eq_left he, h₀, mul_comm (b * s) u, mul_assoc]
    exact mul_pos hu (mul_self_pos.mpr (mul_ne_zero hb hs))
  · rw [i4OuterAffineLead, ite_eq_right he]
    have hD : ContinuousAt (fun u => (a + b * (e + s * u)) * (a + b * e)) 0 := by fun_prop
    have h0 : 0 < (a + b * (e + s * 0)) * (a + b * e) := by
      simpa only [mul_zero, add_zero] using mul_self_pos.mpr he
    exact (hD.eventually (Ioi_mem_nhds h0)).filter_mono nhdsWithin_le_nhds

theorem i4_outer_ratio_sign_same {a b c d e s : ℝ} (hs : s ≠ 0)
    (ha : a ≠ 0 ∨ b ≠ 0) (hc : c ≠ 0 ∨ d ≠ 0) :
    ∀ᶠ u in 𝓝[>] 0, 0 < i4OuterAffineRatio a b c d (e + s * u) *
      i4OuterRatioLead a b c d e s := by
  filter_upwards [i4_outer_affine_sign_same (e := e) hs ha,
    i4_outer_affine_sign_same (e := e) hs hc] with u hu hv
  rw [i4OuterAffineRatio, i4OuterRatioLead, div_mul_div_comm]
  exact div_pos hu hv

/-- Compute the log-square endpoint polynomial after selecting a one-sided branch. -/
noncomputable def i4OuterLogSqPolynomial (a b c d k e s : ℝ) : Polynomial ℝ :=
  if k = 0 then C (1 / 3) * i4OuterRatioLogPolynomial a b c d e s ^ 3
  else if k < 0 ∨ i4OuterRatioLead (a - k * c) (b - k * d) c d e s < 0 then
    i4OuterLogSqSmallPolynomial a b c d k e s
  else i4OuterLogSqLargePolynomial a b c d k e s

theorem i4_outer_logsq_endpoint {a b c d k e s : ℝ} (hs : s ≠ 0)
    (hnd : b * c - a * d ≠ 0)
    (hpos : ∀ᶠ u in 𝓝[>] 0, 0 < i4OuterAffineRatio a b c d (e + s * u)) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun u => i4LogSqPolePrim k (i4OuterAffineRatio a b c d (e + s * u)))
      (i4OuterLogSqPolynomial a b c d k e s) := by
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hnd (by simp [h.1, h.2])
  have hd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! h
    exact hnd (by simp [h.1, h.2])
  have hm : a - k * c ≠ 0 ∨ b - k * d ≠ 0 := by
    by_contra! h
    exact hnd (by rw [sub_eq_zero.mp h.1, sub_eq_zero.mp h.2]; ring)
  let v := i4OuterRatioLead (a - k * c) (b - k * d) c d e s
  have hv : ∀ᶠ u in 𝓝[>] 0, 0 < (i4OuterAffineRatio a b c d (e + s * u) - k) * v := by
    filter_upwards [i4_outer_ratio_sign_same (e := e) hs hm hd,
      i4_outer_affine_sign_same (e := e) hs hd] with u hu hden
    have hden' := (mul_ne_zero_iff.mp hden.ne').1
    have hR : i4OuterAffineRatio (a - k * c) (b - k * d) c d (e + s * u) =
        i4OuterAffineRatio a b c d (e + s * u) - k := by
      unfold i4OuterAffineRatio
      field_simp
      ring
    rwa [hR] at hu
  by_cases h0 : k = 0
  · subst k
    unfold i4OuterLogSqPolynomial
    rw [ite_eq_left rfl]
    exact i4_outer_logsq_zero_expansion hs hn hd
  unfold i4OuterLogSqPolynomial
  rw [ite_eq_right h0]
  by_cases hsmall : k < 0 ∨ v < 0
  · rw [ite_eq_left hsmall]
    refine i4_outer_logsq_small_expansion hs h0 hnd hpos ?_
    rcases hsmall with hk | hnv
    · exact Eventually.of_forall fun _ => Or.inl hk
    · filter_upwards [hv] with u hu
      exact Or.inr (sub_neg.mp ((mul_pos_iff.mp hu).resolve_left
        (fun h => (not_lt_of_ge hnv.le) h.2)).1)
  · rw [ite_eq_right hsmall]
    have hk : 0 < k := lt_of_le_of_ne (le_of_not_gt (fun h => hsmall (Or.inl h))) (Ne.symm h0)
    refine i4_outer_logsq_large_expansion hs hk hnd ?_
    filter_upwards [hv] with u hu
    have hnv : 0 < v := lt_of_le_of_ne (le_of_not_gt (fun h => hsmall (Or.inr h)))
      ((mul_ne_zero_iff.mp hu.ne').2.symm)
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hnv).mp hu)

/-- Endpoint logarithmic polynomial for the square of a ratio over a simple pole. -/
noncomputable def i4OuterLogSqRatioPolynomial (a b c d k e s : ℝ) : Polynomial ℝ :=
  if b * c - a * d = 0 then
    C (log (if d = 0 then a / c else b / d) ^ 2) *
      i4OuterRatioLogPolynomial (-k) 1 1 0 e s
  else if d = 0 then i4OuterLogSqPolynomial a b c d ((a + b * k) / c) e s
  else if c + d * k = 0 then -i4OuterLogSqPolynomial a b c d (b / d) e s
  else
    i4OuterLogSqPolynomial a b c d ((a + b * k) / (c + d * k)) e s -
      i4OuterLogSqPolynomial a b c d (b / d) e s

theorem i4_outer_logsq_ratio_endpoint {a b c d k e s : ℝ} (hs : s ≠ 0)
    (hpos : ∀ᶠ u in 𝓝[>] 0, 0 < i4OuterAffineRatio a b c d (e + s * u)) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun u => i4LogSqRatioPolePrim a b c d k (e + s * u))
      (i4OuterLogSqRatioPolynomial a b c d k e s) := by
  by_cases hnd : b * c - a * d = 0
  · rw [i4OuterLogSqRatioPolynomial, ite_eq_left hnd]
    have h := i4_outer_ratio_log_expansion (a := -k) (b := 1) (c := 1) (d := 0)
      (e := e) hs (Or.inr one_ne_zero) (Or.inl one_ne_zero)
    refine i4_outer_log_expansion_congr
      (i4_outer_log_expansion_mul_const h (log (if d = 0 then a / c else b / d) ^ 2)) ?_
    exact Eventually.of_forall fun u => by
      simp only [i4LogSqRatioPolePrim, ite_eq_left hnd, i4OuterAffineRatio]
      simp only [one_mul, zero_mul, add_zero, div_one, neg_add_eq_sub]
  · have h (p : ℝ) := i4_outer_logsq_endpoint (k := p) (e := e) hs hnd hpos
    rw [i4OuterLogSqRatioPolynomial, ite_eq_right hnd]
    by_cases hd : d = 0
    · rw [ite_eq_left hd]
      refine i4_outer_log_expansion_congr (h ((a + b * k) / c)) ?_
      exact Eventually.of_forall fun u => by
        simp only [i4LogSqRatioPolePrim, ite_eq_right hnd, ite_eq_left hd, i4OuterAffineRatio]
    · rw [ite_eq_right hd]
      by_cases he : c + d * k = 0
      · rw [ite_eq_left he]
        have h' := i4_outer_log_expansion_mul_const (h (b / d)) (-1)
        simp only [map_neg, map_one, neg_one_mul] at h'
        refine i4_outer_log_expansion_congr h' ?_
        exact Eventually.of_forall fun u => by
          simp only [i4LogSqRatioPolePrim, ite_eq_right hnd, ite_eq_right hd, ite_eq_left he,
            i4OuterAffineRatio]
      · rw [ite_eq_right he]
        refine i4_outer_log_expansion_congr
          (i4_outer_log_expansion_sub (h ((a + b * k) / (c + d * k))) (h (b / d))) ?_
        exact Eventually.of_forall fun u => by
          simp only [i4LogSqRatioPolePrim, ite_eq_right hnd, ite_eq_right hd, ite_eq_right he,
            i4OuterAffineRatio]

end QED.ThreeLoopE

end

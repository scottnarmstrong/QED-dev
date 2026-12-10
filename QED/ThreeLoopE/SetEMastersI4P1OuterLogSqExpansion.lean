/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P1OuterRatioExpansion
public import QED.ThreeLoopE.SetEMastersI4P2ScaleLogSq

/-!
# Set (e), master I₄: the log-square primitive at outer endpoints

For each branch of the log-square primitive, combine the polynomial
expansions of the affine ratio, its complement, and its polylogarithms.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

private theorem i4_outer_ratio_num_ne {a b c d : ℝ} (hn : b * c - a * d ≠ 0) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra! h
  exact hn (by simp [h.1, h.2])

private theorem i4_outer_ratio_den_ne {a b c d : ℝ} (hn : b * c - a * d ≠ 0) :
    c ≠ 0 ∨ d ≠ 0 := by
  by_contra! h
  exact hn (by simp [h.1, h.2])

private theorem i4_outer_ratio_complement_ne {a b c d : ℝ} (hn : b * c - a * d ≠ 0) :
    c - a ≠ 0 ∨ d - b ≠ 0 := by
  by_contra! h
  exact hn (by rw [sub_eq_zero.mp h.1, sub_eq_zero.mp h.2]; ring)

theorem i4_outer_logsq_zero_expansion {a b c d e s : ℝ} (hs : s ≠ 0)
    (hu : a ≠ 0 ∨ b ≠ 0) (hv : c ≠ 0 ∨ d ≠ 0) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun u => i4LogSqPolePrim 0 (i4OuterAffineRatio a b c d (e + s * u)))
      (C (1 / 3) * i4OuterRatioLogPolynomial a b c d e s ^ 3) := by
  refine i4_outer_log_expansion_congr
    (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow
      (i4_outer_ratio_log_expansion (e := e) hs hu hv) 3) (1 / 3)) ?_
  exact Eventually.of_forall fun x => by simp [i4LogSqPolePrim, div_eq_mul_inv, mul_comm]

/-- The nonzero pole branch that uses the ratio divided by the pole. -/
noncomputable def i4OuterLogSqSmallPolynomial (a b c d k e s : ℝ) : Polynomial ℝ :=
  let L := i4OuterRatioLogPolynomial a b c d e s
  let M := i4OuterRatioLogPolynomial (k * c - a) (k * d - b) (k * c) (k * d) e s
  let D := i4OuterRatioDilogPolynomial a b (k * c) (k * d) e s
  let T := i4OuterRatioTrilogPolynomial a b (k * c) (k * d) e s
  L ^ 2 * M + C 2 * (L * D) - C 2 * T

/-- The nonzero pole branch that uses the pole divided by the ratio. -/
noncomputable def i4OuterLogSqLargePolynomial (a b c d k e s : ℝ) : Polynomial ℝ :=
  let L := i4OuterRatioLogPolynomial a b c d e s
  let M := i4OuterRatioLogPolynomial (a - k * c) (b - k * d) a b e s
  let D := i4OuterRatioDilogPolynomial (k * c) (k * d) a b e s
  let T := i4OuterRatioTrilogPolynomial (k * c) (k * d) a b e s
  C (1 / 3) * L ^ 3 + L ^ 2 * M - C 2 * (L * D) - C 2 * T

theorem i4_outer_logsq_small_expansion {a b c d k e s : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (hnd : b * c - a * d ≠ 0)
    (hpos : ∀ᶠ u in 𝓝[>] 0, 0 < i4OuterAffineRatio a b c d (e + s * u))
    (hbranch : ∀ᶠ u in 𝓝[>] 0, k < 0 ∨ i4OuterAffineRatio a b c d (e + s * u) < k) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun u => i4LogSqPolePrim k (i4OuterAffineRatio a b c d (e + s * u)))
      (i4OuterLogSqSmallPolynomial a b c d k e s) := by
  have he (t : ℝ) : i4OuterAffineRatio a b (k * c) (k * d) t =
      i4OuterAffineRatio a b c d t / k := by
    simp only [i4OuterAffineRatio, mul_assoc, ← mul_add, div_div]
    rw [mul_comm k]
  have hnd' : b * (k * c) - a * (k * d) ≠ 0 := by
    convert mul_ne_zero hk hnd using 1
    ring
  have hlt : ∀ᶠ u in 𝓝[>] 0, i4OuterAffineRatio a b (k * c) (k * d) (e + s * u) < 1 := by
    filter_upwards [hpos, hbranch] with u hu hb
    rw [he]
    rcases hb with hk' | hb
    · exact (div_neg_of_pos_of_neg hu hk').trans zero_lt_one
    · exact (div_lt_one₀ (hu.trans hb)).2 hb
  have hL := i4_outer_ratio_log_expansion (e := e) hs
    (i4_outer_ratio_num_ne hnd) (i4_outer_ratio_den_ne hnd)
  have hM := i4_outer_ratio_comp_log_expansion (e := e) hs
    (i4_outer_ratio_den_ne hnd') (i4_outer_ratio_complement_ne hnd')
  have hD := i4_outer_ratio_dilogI_expansion hs
    (i4_outer_ratio_num_ne hnd') (i4_outer_ratio_den_ne hnd') hlt
  have hT := i4_outer_ratio_trilog_expansion hs
    (i4_outer_ratio_num_ne hnd') (i4_outer_ratio_den_ne hnd') hlt
  refine i4_outer_log_expansion_congr
    (i4_outer_log_expansion_sub
      (i4_outer_log_expansion_add (i4_outer_log_expansion_mul
        (i4_outer_log_expansion_pow hL 2) hM)
        (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_mul hL hD) 2))
      (i4_outer_log_expansion_mul_const hT 2)) ?_
  filter_upwards [hbranch] with u hu
  rw [i4LogSqPolePrim, ite_eq_right hk, ite_eq_left hu, he]
  ring

theorem i4_outer_logsq_large_expansion {a b c d k e s : ℝ} (hs : s ≠ 0) (hk : 0 < k)
    (hnd : b * c - a * d ≠ 0)
    (hbranch : ∀ᶠ u in 𝓝[>] 0, k < i4OuterAffineRatio a b c d (e + s * u)) :
    I4OuterLogExpansion (𝓝[>] 0)
      (fun u => i4LogSqPolePrim k (i4OuterAffineRatio a b c d (e + s * u)))
      (i4OuterLogSqLargePolynomial a b c d k e s) := by
  have he (t : ℝ) : i4OuterAffineRatio (k * c) (k * d) a b t =
      k / i4OuterAffineRatio a b c d t := by
    simp only [i4OuterAffineRatio, mul_assoc, ← mul_add, div_div_eq_mul_div]
  have hnd' : (k * d) * a - (k * c) * b ≠ 0 := by
    convert mul_ne_zero (neg_ne_zero.mpr hk.ne') hnd using 1
    ring
  have hlt : ∀ᶠ u in 𝓝[>] 0, i4OuterAffineRatio (k * c) (k * d) a b (e + s * u) < 1 := by
    filter_upwards [hbranch] with u hu
    rw [he]
    exact (div_lt_one₀ (hk.trans hu)).2 hu
  have hL := i4_outer_ratio_log_expansion (e := e) hs
    (i4_outer_ratio_num_ne hnd) (i4_outer_ratio_den_ne hnd)
  have hM := i4_outer_ratio_comp_log_expansion (e := e) hs
    (i4_outer_ratio_den_ne hnd') (i4_outer_ratio_complement_ne hnd')
  have hD := i4_outer_ratio_dilogI_expansion hs
    (i4_outer_ratio_num_ne hnd') (i4_outer_ratio_den_ne hnd') hlt
  have hT := i4_outer_ratio_trilog_expansion hs
    (i4_outer_ratio_num_ne hnd') (i4_outer_ratio_den_ne hnd') hlt
  refine i4_outer_log_expansion_congr
    (i4_outer_log_expansion_sub (i4_outer_log_expansion_sub (i4_outer_log_expansion_add
      (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow hL 3) (1 / 3))
      (i4_outer_log_expansion_mul (i4_outer_log_expansion_pow hL 2) hM))
      (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_mul hL hD) 2))
      (i4_outer_log_expansion_mul_const hT 2)) ?_
  filter_upwards [hbranch] with u hu
  have hb : ¬(k < 0 ∨ i4OuterAffineRatio a b c d (e + s * u) < k) := by
    exact not_or.mpr ⟨not_lt.mpr hk.le, not_lt.mpr hu.le⟩
  rw [i4LogSqPolePrim, ite_eq_right hk.ne', ite_eq_right hb, he]
  ring

end QED.ThreeLoopE

end

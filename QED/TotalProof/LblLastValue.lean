/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstDefs
import QED.TotalProof.LblLastPrim
import QED.TotalProof.LblLastForms
import QED.Polylog.Deriv
import QED.Polylog.ExtraIntegrals
import QED.Polylog.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The constant of the light-by-light term: the last integral

The remainders of the special functions at both ends of `(0, 1)` are bounded by explicit constants.
With the exact forms of `LblLastForms` this gives the limits of `lastPrim`, a logarithmic bound of
`lastInt`, and `∫₀¹ lastInt = 3/2 ζ(3) - 19/16`.
-/

public section

open QED.Polylog Set Filter Topology MeasureTheory

namespace QED.TotalProof.Lbl

/-! ### Remainders -/

theorem abs_Li₂_sub_le {y : ℝ} (hy : |y| ≤ 1) : |Li₂ y - y - y ^ 2 / 4| ≤ 2 * |y| ^ 3 := by
  have h := (hasSum_nat_add_iff' 2).2 (hasSum_Li₂ hy)
  have h1 := (hasSum_Li₂ (x := 1) (by norm_num)).mul_left (|y| ^ 3)
  have hb := h.norm_le_of_bounded h1 fun n => by
    rw [Real.norm_eq_abs, abs_div, abs_pow, one_pow, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (((n + 2 : ℕ) : ℝ) + 1) ^ 2), ← mul_div_assoc, mul_one]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one (abs_nonneg _) hy (by omega)
    · push_cast
      gcongr
      linarith
  rw [Li₂_one, Real.norm_eq_abs] at hb
  norm_num [Finset.sum_range_succ] at hb
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [show Li₂ y - y - y ^ 2 / 4 = Li₂ y - (y + y ^ 2 / 4) by ring]
  refine hb.trans ?_
  nlinarith [pow_nonneg (abs_nonneg y) 3]

theorem abs_Li₂_sub_self_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : |Li₂ y - y| ≤ 3 * y ^ 2 := by
  have h := abs_Li₂_sub_le (y := y) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h
  have : y ^ 3 ≤ y ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2, sq_nonneg y]

/-- A quantity of size `C D` is `D` times a quantity of size `C`. -/
theorem exists_eq_mul_of_abs_le {X C D : ℝ} (hD : 0 < D) (h : |X| ≤ C * D) :
    ∃ r, |r| ≤ C ∧ X = D * r :=
  ⟨X / D, by rwa [abs_div, abs_of_pos hD, div_le_iff₀ hD], by field_simp⟩

theorem abs_log_one_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) (n : ℕ) :
    |(∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - x)| ≤
      2 * |x| ^ (n + 1) := by
  refine (Real.abs_log_sub_add_sum_range_le (by linarith) n).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg (abs_nonneg x) (n + 1)]

theorem exists_zero_remainders {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) :
    ∃ a b c e : ℝ, |a| ≤ 4 ∧ |b| ≤ 4 ∧ |c| ≤ 4 ∧ |e| ≤ 4 ∧ oddTwo q = q + q ^ 3 * a ∧
      Li₂ (q ^ 2) = q ^ 2 + q ^ 4 * b ∧
      Real.log (1 - q ^ 2) = -q ^ 2 - q ^ 4 / 2 - q ^ 6 * c ∧ oddOne q = q + q ^ 3 * e := by
  have habs : |q| = q := abs_of_pos h0
  have hs : q ^ 2 ≤ 1 / 4 := by nlinarith
  have hsa : |q ^ 2| = q ^ 2 := abs_of_nonneg (sq_nonneg q)
  have ha : |oddTwo q - q| ≤ 4 * q ^ 3 := by
    have i := abs_Li₂_sub_le (y := q) (by rw [habs]; linarith)
    have j := abs_Li₂_sub_le (y := -q) (by rw [abs_neg, habs]; linarith)
    rw [abs_neg, habs] at j
    rw [habs] at i
    unfold oddTwo
    rw [abs_le] at i j ⊢
    constructor <;> nlinarith [i.1, i.2, j.1, j.2, pow_pos h0 3]
  have hb : |Li₂ (q ^ 2) - q ^ 2| ≤ 4 * q ^ 4 := by
    have i := abs_Li₂_sub_self_le (sq_nonneg q) (by linarith)
    refine i.trans ?_
    nlinarith [pow_pos h0 4]
  have hc : |-(q ^ 2 + q ^ 4 / 2 + Real.log (1 - q ^ 2))| ≤ 4 * q ^ 6 := by
    have i := abs_log_one_sub_le (x := q ^ 2) (by rw [hsa]; linarith) 2
    rw [hsa] at i
    norm_num [Finset.sum_range_succ] at i
    rw [abs_neg]
    calc |q ^ 2 + q ^ 4 / 2 + Real.log (1 - q ^ 2)|
        = |q ^ 2 + (q ^ 2) ^ 2 / 2 + Real.log (1 - q ^ 2)| := by ring_nf
      _ ≤ 2 * (q ^ 2) ^ 3 := i
      _ ≤ 4 * q ^ 6 := by nlinarith [pow_pos h0 6]
  have he : |oddOne q - q| ≤ 4 * q ^ 3 := by
    have i := abs_log_one_sub_le (x := q) (by rw [habs]; linarith) 2
    have j := abs_log_one_sub_le (x := -q) (by rw [abs_neg, habs]; linarith) 2
    rw [abs_neg, habs] at j
    rw [habs] at i
    norm_num [Finset.sum_range_succ] at i j
    unfold oddOne
    rw [abs_le] at i j ⊢
    constructor <;> nlinarith [i.1, i.2, j.1, j.2, pow_pos h0 3]
  obtain ⟨a, a1, a2⟩ := exists_eq_mul_of_abs_le (pow_pos h0 3) ha
  obtain ⟨b, b1, b2⟩ := exists_eq_mul_of_abs_le (pow_pos h0 4) hb
  obtain ⟨c, c1, c2⟩ := exists_eq_mul_of_abs_le (pow_pos h0 6) hc
  obtain ⟨e, e1, e2⟩ := exists_eq_mul_of_abs_le (pow_pos h0 3) he
  exact ⟨a, b, c, e, a1, b1, c1, e1, by linarith, by linarith, by linarith, by linarith⟩

theorem abs_log_one_add_sub_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |Real.log (1 + q) - Real.log 2| ≤ 1 - q := by
  have i := abs_log_one_sub_le (x := (1 - q) / 2)
    (by rw [abs_of_nonneg (by linarith)]; linarith) 0
  rw [abs_of_nonneg (by linarith : 0 ≤ (1 - q) / 2)] at i
  have e : Real.log (1 + q) = Real.log 2 + Real.log (1 - (1 - q) / 2) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    congr 1
    ring
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one] at i
  rw [e, add_sub_cancel_left]
  linarith

/-- The expansion of `Li₂ (-q)` at `q = 1`, by the mean value theorem. -/
theorem abs_Li₂_neg_sub_le {q : ℝ} (h0 : 1 / 2 ≤ q) (h1 : q < 1) :
    |Li₂ (-q) - (-Real.pi ^ 2 / 12 + Real.log 2 * (1 - q))| ≤ 4 * (1 - q) ^ 2 := by
  have hc : ContinuousOn (fun y => Li₂ (-y) + Real.log 2 * y) (Icc q 1) := by
    refine (continuousOn_Li₂.comp continuousOn_neg fun y hy => ?_).add (by fun_prop)
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (fun y => Li₂ (-y) + Real.log 2 * y)
    (fun y => -Real.log (1 + y) / y + Real.log 2) h1 hc fun y hy => by
      have hy0 : 0 < y := by linarith [hy.1]
      exact ((hasDerivAt_Li₂_neg ⟨hy0, hy.2⟩).add
        ((hasDerivAt_id' y).const_mul (Real.log 2))).congr_deriv (by rw [mul_one])
  have hy0 : 0 < y := by linarith [hy.1]
  have hd : 0 < 1 - q := by linarith
  rw [eq_div_iff hd.ne', Li₂_neg_one] at he
  have hs := abs_log_one_add_sub_le hy0.le hy.2.le
  have hl : |Real.log 2| ≤ 1 := by
    rw [abs_of_pos (Real.log_pos (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hB : |-Real.log (1 + y) / y + Real.log 2| ≤ 4 * (1 - q) := by
    have e : -Real.log (1 + y) / y + Real.log 2 =
        (-(Real.log (1 + y) - Real.log 2) - Real.log 2 * (1 - y)) / y := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
    have t := abs_sub (-(Real.log (1 + y) - Real.log 2)) (Real.log 2 * (1 - y))
    rw [abs_neg, abs_mul, abs_of_pos (by linarith [hy.2] : 0 < 1 - y)] at t
    have t2 : |Real.log 2| * (1 - y) ≤ 1 * (1 - y) :=
      mul_le_mul_of_nonneg_right hl (by linarith [hy.2])
    nlinarith [hy.1, hy.2]
  rw [show Li₂ (-q) - (-Real.pi ^ 2 / 12 + Real.log 2 * (1 - q)) =
    -((-Real.log (1 + y) / y + Real.log 2) * (1 - q)) by rw [he]; ring, abs_neg, abs_mul,
    abs_of_pos hd]
  nlinarith

theorem exists_one_remainders {q : ℝ} (h0 : 1 / 2 ≤ q) (h1 : q < 1) :
    ∃ u v w z : ℝ, |u| ≤ 4 ∧ |v| ≤ 4 ∧ |w| ≤ 4 ∧ |z| ≤ 4 ∧
      Real.log q = -(1 - q) + (1 - q) ^ 2 * u ∧
      Li₂ (1 - q) = (1 - q) + (1 - q) ^ 2 * v ∧
      Li₂ (-q) = -Real.pi ^ 2 / 12 + Real.log 2 * (1 - q) + (1 - q) ^ 2 * w ∧
      Real.log (1 + q) = Real.log 2 + (1 - q) * z := by
  have hd : 0 < 1 - q := by linarith
  have hd2 : 0 < (1 - q) ^ 2 := by positivity
  have hu : |(1 - q) + Real.log q| ≤ 4 * (1 - q) ^ 2 := by
    have i := abs_log_one_sub_le (x := 1 - q) (by rw [abs_of_pos hd]; linarith) 1
    rw [abs_of_pos hd] at i
    norm_num at i
    linarith
  have hv : |Li₂ (1 - q) - (1 - q)| ≤ 4 * (1 - q) ^ 2 := by
    linarith [abs_Li₂_sub_self_le hd.le (by linarith)]
  have hz : |Real.log (1 + q) - Real.log 2| ≤ 4 * (1 - q) := by
    linarith [abs_log_one_add_sub_le (by linarith : 0 ≤ q) h1.le]
  obtain ⟨u, u1, u2⟩ := exists_eq_mul_of_abs_le hd2 hu
  obtain ⟨v, v1, v2⟩ := exists_eq_mul_of_abs_le hd2 hv
  obtain ⟨w, w1, w2⟩ := exists_eq_mul_of_abs_le hd2 (abs_Li₂_neg_sub_le h0 h1)
  obtain ⟨z, z1, z2⟩ := exists_eq_mul_of_abs_le hd hz
  exact ⟨u, v, w, z, u1, v1, w1, z1, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Bounds of the regular parts -/

/-- A continuous function of five variables is bounded on a box. -/
theorem exists_box_bound (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hF : Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :
    ∃ C, 0 ≤ C ∧ ∀ q a b c e, |q| ≤ 4 → |a| ≤ 4 → |b| ≤ 4 → |c| ≤ 4 → |e| ≤ 4 →
      |F q a b c e| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ × ℝ × ℝ) 4).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun q a b c e h1 h2 h3 h4 h5 => ?_⟩
  refine (hC (q, a, b, c, e) ?_).trans (le_max_left _ _)
  simp [Prod.norm_def, h1, h2, h3, h4, h5]

theorem abs_div_le_of {N D L C k : ℝ} (hN : |N| ≤ C * L) (hk : 0 < k) (hD : 1 / k ≤ D) :
    |N / D| ≤ k * C * L := by
  have hD0 : 0 < D := (by positivity : 0 < 1 / k).trans_le hD
  have : 1 ≤ k * D := by rwa [div_le_iff₀' hk] at hD
  rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  nlinarith [abs_nonneg N]

theorem abs_add_mul_le {A B l C C' : ℝ} (hA : |A| ≤ C) (hB : |B| ≤ C') (h : 0 ≤ C)
    (h' : 0 ≤ C') : |A + B * l| ≤ (C + C') * (1 + |l|) := by
  have := abs_add_le A (B * l)
  rw [abs_mul] at this
  nlinarith [mul_le_mul_of_nonneg_right hB (abs_nonneg l), mul_nonneg h (abs_nonneg l)]

theorem exists_zero_bounds : ∃ C, 0 ≤ C ∧ ∀ q, 0 < q → q ≤ 1 / 2 →
    |lastInt q| ≤ C * (1 + |Real.log q|) ∧
      |lastPrim q - 3 / 2 * Li₃ (q ^ 2)| ≤ C * (q * (1 + |Real.log q|)) := by
  obtain ⟨C₁, p₁, b₁⟩ := exists_box_bound (fun q a b c _ => int0A q a b c)
    (by unfold int0A; fun_prop)
  obtain ⟨C₂, p₂, b₂⟩ := exists_box_bound (fun q _ _ c e => int0B q c e)
    (by unfold int0B; fun_prop)
  obtain ⟨C₃, p₃, b₃⟩ := exists_box_bound (fun q a b c _ => prim0A q a b c)
    (by unfold prim0A; fun_prop)
  obtain ⟨C₄, p₄, b₄⟩ := exists_box_bound (fun q _ b c e => prim0B q b c e)
    (by unfold prim0B; fun_prop)
  refine ⟨4 * (C₁ + C₂) + 4 * (C₃ + C₄), by positivity, fun q h0 h1 => ?_⟩
  obtain ⟨a, b, c, e, ha, hb, hc, he, e1, e2, e3, e4⟩ := exists_zero_remainders h0 h1
  have hq : |q| ≤ 4 := by rw [abs_of_pos h0]; linarith
  have hq1 : q < 1 := by linarith
  have hl : 0 ≤ 1 + |Real.log q| := by positivity
  constructor
  · rw [lastInt_zero_form h0 hq1 e1 e2 e3 e4]
    refine (abs_div_le_of (abs_add_mul_le (b₁ q a b c e hq ha hb hc he)
      (b₂ q a b c e hq ha hb hc he) p₁ p₂) (by norm_num : (0 : ℝ) < 4) ?_).trans ?_
    · nlinarith [mul_nonneg h0.le (by linarith : 0 ≤ 1 / 2 - q), sq_nonneg q,
        (by nlinarith : (1 / 2 : ℝ) ≤ (1 - q) * (q + 1)), mul_pow (1 - q) (q + 1) 2]
    · nlinarith [mul_nonneg (add_nonneg p₃ p₄) hl]
  · rw [lastPrim_zero_form h0 hq1 e1 e2 e3 e4, add_sub_cancel_left, mul_div_assoc, abs_mul,
      abs_of_pos h0]
    have := abs_div_le_of (D := (1 - q) * (q + 1)) (abs_add_mul_le (l := Real.log q)
      (b₃ q a b c e hq ha hb hc he) (b₄ q a b c e hq ha hb hc he) p₃ p₄)
      (by norm_num : (0 : ℝ) < 4) (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left this h0.le
    refine h2.trans ?_
    have h3 := mul_nonneg (mul_nonneg (add_nonneg p₁ p₂) hl) h0.le
    linarith

theorem exists_one_bounds : ∃ C, 0 ≤ C ∧ ∀ q, 1 / 2 ≤ q → q < 1 →
    |lastInt q| ≤ C * (1 + |Real.log (1 - q)|) ∧
      |lastPrim q - (3 / 2 * Li₃ (q ^ 2) - 19 / 16)| ≤
        C * ((1 - q) * (1 + |Real.log (1 - q)|)) := by
  set M := Real.log 2
  set P := Real.pi ^ 2 with hP
  obtain ⟨C₁, p₁, b₁⟩ := exists_box_bound (fun q u v w z => int1A M P q u v w z)
    (by unfold int1A; fun_prop)
  obtain ⟨C₂, p₂, b₂⟩ := exists_box_bound (fun q u _ _ _ => int1B q u)
    (by unfold int1B; fun_prop)
  obtain ⟨C₃, p₃, b₃⟩ := exists_box_bound (fun q u v w z => prim1A M P q u v w z)
    (by unfold prim1A; fun_prop)
  obtain ⟨C₄, p₄, b₄⟩ := exists_box_bound (fun q u _ _ _ => prim1B q u)
    (by unfold prim1B; fun_prop)
  refine ⟨32 * (C₁ + C₂) + 32 * (C₃ + C₄), by positivity, fun q h0 h1 => ?_⟩
  obtain ⟨u, v, w, z, hu, hv, hw, hz, e1, e2, e3, e4⟩ := exists_one_remainders h0 h1
  have h0' : 0 < q := by linarith
  have hd : 0 < 1 - q := by linarith
  have hq : |q| ≤ 4 := by rw [abs_of_pos h0']; linarith
  have hl : 0 ≤ 1 + |Real.log (1 - q)| := by positivity
  have hLi : Li₂ q = P / 6 - Real.log q * Real.log (1 - q) - ((1 - q) + (1 - q) ^ 2 * v) := by
    rw [← e2]; linarith [Li₂_add_Li₂_one_sub h0'.le h1.le]
  have hO2 : oddTwo q = ((P / 6 - Real.log q * Real.log (1 - q) -
      ((1 - q) + (1 - q) ^ 2 * v)) - (-P / 12 + M * (1 - q) + (1 - q) ^ 2 * w)) / 2 := by
    unfold oddTwo; rw [hLi, e3]
  have hL2 : Li₂ (q ^ 2) = 2 * ((P / 6 - Real.log q * Real.log (1 - q) -
      ((1 - q) + (1 - q) ^ 2 * v)) + (-P / 12 + M * (1 - q) + (1 - q) ^ 2 * w)) := by
    rw [← hLi, ← e3]
    linarith [Li₂_add_Li₂_neg (x := q) (by rw [abs_of_pos h0']; exact h1.le)]
  have hLG : Real.log (1 - q ^ 2) = M + (1 - q) * z + Real.log (1 - q) := by
    rw [← e4, ← Real.log_mul (by linarith) hd.ne']
    congr 1
    ring
  have hO1 : oddOne q = (M + (1 - q) * z - Real.log (1 - q)) / 2 := by
    unfold oddOne; rw [e4]
  have hq4 : (1 / 16 : ℝ) ≤ q ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) h0 4
    norm_num at this ⊢; exact this
  have hq5 : (1 / 32 : ℝ) ≤ q ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) h0 5
    norm_num at this ⊢; exact this
  constructor
  · rw [lastInt_one_form h0' h1 e1 hO2 hL2 hLG hO1]
    refine (abs_div_le_of (abs_add_mul_le (b₁ q u v w z hq hu hv hw hz)
      (b₂ q u v w z hq hu hv hw hz) p₁ p₂) (by norm_num : (0 : ℝ) < 32) ?_).trans ?_
    · nlinarith [(by nlinarith : (1 : ℝ) ≤ (q + 1) ^ 2)]
    · nlinarith [mul_nonneg (add_nonneg p₃ p₄) hl]
  · rw [lastPrim_one_form h0' h1 e1 hO2 hL2 hLG hO1, add_sub_cancel_left, mul_div_assoc, abs_mul,
      abs_of_pos hd]
    have := abs_div_le_of (D := q ^ 4 * (q + 1)) (abs_add_mul_le (l := Real.log (1 - q))
      (b₃ q u v w z hq hu hv hw hz) (b₄ q u v w z hq hu hv hw hz) p₃ p₄)
      (by norm_num : (0 : ℝ) < 32)
      (by linarith [mul_nonneg (by positivity : 0 ≤ q ^ 4) h0'.le, mul_add_one (q ^ 4) q])
    have h2 := mul_le_mul_of_nonneg_left this hd.le
    refine h2.trans ?_
    have h3 := mul_nonneg (mul_nonneg (add_nonneg p₁ p₂) hl) hd.le
    linarith

/-! ### The limits -/

theorem tendsto_mul_one_add_abs_log :
    Tendsto (fun x : ℝ => x * (1 + |Real.log x|)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x + |x * Real.log x|) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => x + |x * Real.log x| :=
      continuous_id'.add Real.continuous_mul_log.abs
    simpa only [zero_mul, abs_zero, add_zero] using hc.tendsto 0
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [abs_mul, abs_of_pos hx]
  ring

theorem continuousAt_Li₃_zero : ContinuousAt Li₃ 0 :=
  continuousOn_Li₃.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))

theorem tendsto_lastPrim_zero : Tendsto lastPrim (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_zero_bounds
  have h1 : Tendsto (fun q => lastPrim q - 3 / 2 * Li₃ (q ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using tendsto_mul_one_add_abs_log.const_mul C)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    exact (hC q hq.1 hq.2.le).2
  have h2 : Tendsto (fun q : ℝ => 3 / 2 * Li₃ (q ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hs : Tendsto (fun q : ℝ => q ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using (continuousAt_Li₃_zero.tendsto.comp hs).const_mul (3 / 2)
  simpa using h1.add h2

theorem tendsto_lastPrim_one : Tendsto lastPrim (𝓝[<] 1) (𝓝 (3 / 2 * zeta3 - 19 / 16)) := by
  obtain ⟨C, -, hC⟩ := exists_one_bounds
  have hd : Tendsto (fun q : ℝ => 1 - q) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ => 1 - q) (𝓝 1) (𝓝 (1 - 1)) := by
        exact (continuous_const.sub continuous_id).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact sub_pos.2 hq
  have h1 : Tendsto (fun q => lastPrim q - (3 / 2 * Li₃ (q ^ 2) - 19 / 16)) (𝓝[<] 1) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_mul_one_add_abs_log.comp hd).const_mul C)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with q hq
    exact (hC q hq.1.le hq.2).2
  have h2 : Tendsto (fun q : ℝ => 3 / 2 * Li₃ (q ^ 2) - 19 / 16) (𝓝[<] 1)
      (𝓝 (3 / 2 * zeta3 - 19 / 16)) := by
    have hs : Tendsto (fun q : ℝ => q ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_pow 2).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with q hq
        exact (sq_mem_Ioo hq.1 hq.2).2
    exact ((tendsto_Li₃_one_left.comp hs).const_mul (3 / 2)).sub_const _
  simpa using h1.add h2

/-! ### The integral -/

theorem intervalIntegrable_lastInt : IntervalIntegrable lastInt volume 0 1 := by
  obtain ⟨C, pC, hC⟩ := exists_zero_bounds
  obtain ⟨K, pK, hK⟩ := exists_one_bounds
  have hg : IntervalIntegrable
      (fun q : ℝ => C * (1 + |Real.log q|) + K * (1 + |Real.log (1 - q)|)) volume 0 1 := by
    have l1 : IntervalIntegrable Real.log volume 0 1 := intervalIntegral.intervalIntegrable_log'
    have l2 : IntervalIntegrable (fun q : ℝ => Real.log (1 - q)) volume 0 1 := by
      simpa using (l1.comp_sub_left 1).symm
    have c1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    exact ((c1.add l1.abs).const_mul C).add ((c1.add l2.abs).const_mul K)
  have hae : ∀ᵐ q ∂(volume.restrict (uIoc (0 : ℝ) 1)), q ∈ Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine hg.mono_fun' ?_ ?_
  · refine (measurable_deriv lastPrim).aestronglyMeasurable.congr ?_
    filter_upwards [hae] with q hq
    exact (hasDerivAt_lastPrim hq.1 hq.2).deriv
  · filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs]
    have a1 : 0 ≤ C * (1 + |Real.log q|) := by positivity
    have a2 : 0 ≤ K * (1 + |Real.log (1 - q)|) := by positivity
    rcases le_total q (1 / 2) with h | h
    · linarith [(hC q hq.1 h).1]
    · linarith [(hK q h hq.2).1]

/-- The last integral: `∫₀¹ lastInt = 3/2 ζ(3) - 19/16`. -/
theorem integral_lastInt : ∫ q in (0 : ℝ)..1, lastInt q = 3 / 2 * zeta3 - 19 / 16 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun q hq => hasDerivAt_lastPrim hq.1 hq.2) intervalIntegrable_lastInt
    tendsto_lastPrim_zero tendsto_lastPrim_one, sub_zero]

end QED.TotalProof.Lbl

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LblConstSeries
import all QED.TotalProof.LblConstSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import QED.Polylog.Deriv

/-!
# The constant of the light-by-light term: the master integrals of the angle

For `0 < q < 1`, with `s = sideSq q θ` and `S = sinTwo q θ - log q sinOne q θ`, the integrals over
`0 ≤ θ ≤ π` of `1/s`, `log s`, `log s/s`, `sinQuot q θ`, `sinQuot q θ cos θ` and `S sin θ/s`, each
with its integrability; the fourth and the fifth also with `S/sin θ` for `sinQuot q θ`. All
functions are series in `q` which converge uniformly in the angle, and the integrals follow from the
orthogonality of the cosines and of the sines.
-/

public section

open MeasureTheory Set Real
open QED.Polylog (Li₂)

namespace QED.TotalProof.Lbl

/-! ### Integration term by term -/

/-- A uniformly convergent series against a continuous function. -/
private theorem hasSum_mul_series {h f : ℝ → ℝ} {c w : ℕ → ℝ} {φ : ℕ → ℝ → ℝ}
    (hh : Continuous h) (hφ : ∀ n, Continuous (φ n)) (hw : ∀ n θ, |φ n θ| ≤ w n)
    (hs : Summable fun n => |c n| * w n) (hf : ∀ θ, HasSum (fun n => c n * φ n θ) (f θ)) :
    HasSum (fun n => c n * ∫ θ in (0 : ℝ)..π, h θ * φ n θ) (∫ θ in (0 : ℝ)..π, h θ * f θ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 π) hh.continuousOn
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
    (b := π) (F := fun n θ => c n * (h θ * φ n θ)) (f := fun θ => h θ * f θ)
    (fun n _ => C * (|c n| * w n))
    (fun n => (continuous_const.mul (hh.mul (hφ n))).aestronglyMeasurable)
    (fun n => .of_forall fun θ hθ => ?_) (.of_forall fun _ _ => hs.mul_left C)
    intervalIntegrable_const (.of_forall fun θ _ => ?_)
  · simpa only [intervalIntegral.integral_const_mul] using key
  · rw [uIoc_of_le pi_pos.le] at hθ
    have h1 := hC θ (Ioc_subset_Icc_self hθ)
    rw [norm_mul, norm_mul, norm_eq_abs (c n), norm_eq_abs (φ n θ)]
    calc |c n| * (‖h θ‖ * |φ n θ|) ≤ |c n| * (C * w n) := by
          gcongr
          · exact (norm_nonneg _).trans h1
          · exact hw n θ
      _ = C * (|c n| * w n) := by ring
  · refine ((hf θ).mul_left (h θ)).congr_fun fun n => ?_
    ring

/-! ### Orthogonality -/

private theorem integral_cos_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..π, cos (k * θ) = if k = 0 then π else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk', integral_cos]
    simp [sin_int_mul_pi]

private theorem integrable_cos_int (k : ℤ) :
    IntervalIntegrable (fun θ : ℝ => cos (k * θ)) volume 0 π :=
  (by fun_prop : Continuous fun θ : ℝ => cos (k * θ)).intervalIntegrable _ _

private theorem integral_cos_succ (n : ℕ) : ∫ θ in (0 : ℝ)..π, cos (((n : ℝ) + 1) * θ) = 0 := by
  have h := integral_cos_int ((n : ℤ) + 1)
  rw [ite_eq_right (by omega)] at h
  push_cast at h
  exact h

private theorem integral_cos_mul_cos (m n : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos (((m : ℝ) + 1) * θ) * cos (((n : ℝ) + 1) * θ) =
      if n = m then π / 2 else 0 := by
  have e (θ : ℝ) : cos (((m : ℝ) + 1) * θ) * cos (((n : ℝ) + 1) * θ) =
      (cos (((m - n : ℤ) : ℝ) * θ) + cos (((m + n + 2 : ℤ) : ℝ) * θ)) / 2 := by
    push_cast
    rw [show ((m : ℝ) - n) * θ = (m + 1) * θ - (n + 1) * θ by ring,
      show ((m : ℝ) + n + 2) * θ = (m + 1) * θ + (n + 1) * θ by ring, cos_sub, cos_add]
    ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (integrable_cos_int _)
    (integrable_cos_int _), integral_cos_int, integral_cos_int,
    ite_eq_right (by omega : (m + n + 2 : ℤ) ≠ 0)]
  by_cases h : n = m
  · rw [ite_eq_left h, ite_eq_left (by omega)]; ring
  · rw [ite_eq_right h, ite_eq_right (by omega)]; ring

private theorem integral_sin_mul_sin (m n : ℕ) :
    ∫ θ in (0 : ℝ)..π, sin (((m : ℝ) + 1) * θ) * sin (((n : ℝ) + 1) * θ) =
      if n = m then π / 2 else 0 := by
  have e (θ : ℝ) : sin (((m : ℝ) + 1) * θ) * sin (((n : ℝ) + 1) * θ) =
      (cos (((m - n : ℤ) : ℝ) * θ) - cos (((m + n + 2 : ℤ) : ℝ) * θ)) / 2 := by
    push_cast
    rw [show ((m : ℝ) - n) * θ = (m + 1) * θ - (n + 1) * θ by ring,
      show ((m : ℝ) + n + 2) * θ = (m + 1) * θ + (n + 1) * θ by ring, cos_sub, cos_add]
    ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (integrable_cos_int _)
    (integrable_cos_int _), integral_cos_int, integral_cos_int,
    ite_eq_right (by omega : (m + n + 2 : ℤ) ≠ 0)]
  by_cases h : n = m
  · rw [ite_eq_left h, ite_eq_left (by omega)]; ring
  · rw [ite_eq_right h, ite_eq_right (by omega)]; ring

private theorem integral_sinRatio : ∀ n : ℕ,
    ∫ θ in (0 : ℝ)..π, 1 * sinRatio n θ = if Even n then π else 0
  | 0 => by simp [sinRatio]
  | 1 => by simp [sinRatio]
  | n + 2 => by
    have h := integral_cos_succ (n + 1)
    have h0 := integral_sinRatio n
    simp only [one_mul] at h0 ⊢
    simp only [sinRatio]
    rw [intervalIntegral.integral_add ((contDiff_sinRatio (k := 0) n).continuous.intervalIntegrable
      _ _) ((by fun_prop : Continuous fun θ : ℝ => 2 * cos (((n : ℝ) + 2) * θ)).intervalIntegrable
      _ _), h0, intervalIntegral.integral_const_mul]
    push_cast at h
    rw [show (n : ℝ) + 2 = n + 1 + 1 by ring, h, mul_zero, add_zero]
    simp [Nat.even_add]

private theorem integral_cos_mul_sinRatio : ∀ n : ℕ,
    ∫ θ in (0 : ℝ)..π, cos θ * sinRatio n θ = if Even n then 0 else π
  | 0 => by simp [sinRatio]
  | 1 => by
    have h := integral_cos_mul_cos 0 0
    simp only [Nat.cast_zero, zero_add, one_mul, ite_true] at h
    simp only [sinRatio, mul_left_comm _ (2 : ℝ)]
    rw [intervalIntegral.integral_const_mul, h, ite_eq_right (by decide)]
    ring
  | n + 2 => by
    have h := integral_cos_mul_cos 0 (n + 1)
    rw [ite_eq_right (by omega)] at h
    push_cast at h
    simp only [zero_add, one_mul] at h
    have hc : Continuous fun θ : ℝ => cos θ * sinRatio n θ :=
      continuous_cos.mul (contDiff_sinRatio (k := 0) n).continuous
    simp only [sinRatio, mul_add]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => cos θ * (2 * cos (((n : ℝ) + 2) *
        θ))).intervalIntegrable _ _), integral_cos_mul_sinRatio n]
    simp only [mul_left_comm _ (2 : ℝ)]
    rw [intervalIntegral.integral_const_mul, show (n : ℝ) + 2 = n + 1 + 1 by ring, h, mul_zero,
      add_zero]
    simp [Nat.even_add]

/-- Only one term of an orthogonal expansion survives. -/
private theorem eq_of_hasSum_single {c : ℕ → ℝ} {a S : ℝ} (m : ℕ)
    (h : HasSum (fun n => c n * if n = m then a else 0) S) : S = c m * a := by
  have h1 := hasSum_single (f := fun n => c n * if n = m then a else 0) m
    fun n hn => by simp [hn]
  simpa using h.unique h1

/-! ### Continuity -/

variable {q : ℝ}

private theorem abs_lt_one (hq : 0 < q) (hq1 : q < 1) : |q| < 1 := by rwa [abs_of_pos hq]

private theorem continuous_sideSq (q : ℝ) : Continuous (sideSq q) := by unfold sideSq; fun_prop

private theorem continuous_log_sideSq (hq : |q| < 1) : Continuous fun θ => log (sideSq q θ) :=
  (continuous_sideSq q).log fun θ => (sideSq_pos hq θ).ne'

private theorem continuous_inv_sideSq (hq : |q| < 1) : Continuous fun θ => 1 / sideSq q θ :=
  continuous_const.div (continuous_sideSq q) fun θ => (sideSq_pos hq θ).ne'

private theorem continuous_sinDiff (hq : |q| < 1) :
    Continuous fun θ => sinTwo q θ - log q * sinOne q θ := by
  simp only [← sinQuot_mul_sin hq]
  exact (contDiff_sinQuot hq).continuous.mul continuous_sin

private theorem continuous_cos_succ (n : ℕ) : Continuous fun θ : ℝ => cos (((n : ℝ) + 1) * θ) := by
  fun_prop

private theorem continuous_sin_succ (n : ℕ) : Continuous fun θ : ℝ => sin (((n : ℝ) + 1) * θ) := by
  fun_prop

private theorem summable_pow_succ (hq : |q| < 1) : Summable fun n : ℕ => |q ^ (n + 1)| * 1 := by
  simp only [mul_one, abs_pow]
  exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (abs_nonneg q) hq)

/-- The geometric sine series. -/
theorem hasSum_sin_geometric (hq : |q| < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => q ^ (n + 1) * sin (((n : ℝ) + 1) * θ)) (q * sin θ / sideSq q θ) := by
  have hz : ‖pt q θ‖ < 1 := by rwa [norm_pt]
  have h := Complex.hasSum_im ((hasSum_geometric_of_norm_lt_one hz).mul_left (pt q θ))
  have him (n : ℕ) : (pt q θ ^ n).im = q ^ n * sin (n * θ) := by
    rw [pt_pow, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  have h1 := pt_pow_re q θ 1
  have h2 := him 1
  simp only [pow_one, Nat.cast_one, one_mul] at h1 h2
  have e : (pt q θ * (1 - pt q θ)⁻¹).im = q * sin θ / sideSq q θ := by
    rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, normSq_one_sub_pt]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h1, h2]
    ring
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [← pow_succ', him]
  push_cast; rfl

private theorem summable_log_coef (hq : |q| < 1) :
    Summable fun n : ℕ => |q ^ (n + 1) / ((n : ℝ) + 1)| * 1 := by
  refine (summable_pow_succ hq).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rw [abs_div, abs_of_pos (show (0 : ℝ) < n + 1 by positivity)]
  gcongr
  exact div_le_self (abs_nonneg _) (by linarith [n.cast_nonneg (α := ℝ)])

private theorem hasSum_log_coef (hq : |q| < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => q ^ (n + 1) / ((n : ℝ) + 1) * cos (((n : ℝ) + 1) * θ))
      (-(log (sideSq q θ) / 2)) :=
  (hasSum_log_sideSq hq θ).congr_fun fun _ => (mul_div_right_comm _ _ _).symm

/-- Integration against the inverse of the third side. -/
private theorem hasSum_div_sideSq (hq : |q| < 1) {h : ℝ → ℝ} (hh : Continuous h) :
    HasSum (fun n : ℕ => q ^ (n + 1) * ∫ θ in (0 : ℝ)..π, h θ * cos (((n : ℝ) + 1) * θ))
      (((1 - q ^ 2) * (∫ θ in (0 : ℝ)..π, h θ / sideSq q θ) - ∫ θ in (0 : ℝ)..π, h θ) / 2) := by
  have key := hasSum_mul_series hh continuous_cos_succ (fun _ _ => abs_cos_le_one _)
    (summable_pow_succ hq) (hasSum_cos_geometric hq)
  have e (θ : ℝ) : h θ * ((q * cos θ - q ^ 2) / sideSq q θ) =
      ((1 - q ^ 2) * (h θ / sideSq q θ) - h θ) / 2 := by
    have := (sideSq_pos hq θ).ne'
    field_simp
    unfold sideSq
    ring
  have hi : Continuous fun θ => (1 - q ^ 2) * (h θ / sideSq q θ) :=
    continuous_const.mul (hh.div (continuous_sideSq q) fun θ => (sideSq_pos hq θ).ne')
  simp only [e] at key
  rwa [intervalIntegral.integral_div, intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
    (hh.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at key

/-! ### The six integrals -/

/-- The integral of `1/s`. -/
theorem integral_inv_sideSq (hq : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun θ => 1 / sideSq q θ) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, 1 / sideSq q θ = π / (1 - q ^ 2) := by
  have ha := abs_lt_one hq hq1
  refine ⟨(continuous_inv_sideSq ha).intervalIntegrable _ _, ?_⟩
  have h := hasSum_div_sideSq ha (h := fun _ => 1) continuous_const
  simp only [one_mul, integral_cos_succ, mul_zero] at h
  have h1 := h.unique hasSum_zero
  have h2 : (1 - q ^ 2) ≠ 0 := by nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
  rw [eq_div_iff h2]
  linarith

/-- The Fourier coefficients of `log s`. -/
private theorem integral_log_mul_cos (hq : |q| < 1) (m : ℕ) :
    ∫ θ in (0 : ℝ)..π, log (sideSq q θ) * cos (((m : ℝ) + 1) * θ) =
      -(π * (q ^ (m + 1) / ((m : ℝ) + 1))) := by
  have key := hasSum_mul_series (continuous_cos_succ m) continuous_cos_succ
    (fun _ _ => abs_cos_le_one _) (summable_log_coef hq) (hasSum_log_coef hq)
  simp only [integral_cos_mul_cos] at key
  have h1 := eq_of_hasSum_single m key
  have e (θ : ℝ) : cos (((m : ℝ) + 1) * θ) * -(log (sideSq q θ) / 2) =
      log (sideSq q θ) * cos (((m : ℝ) + 1) * θ) * (-1 / 2) := by ring
  simp only [e, intervalIntegral.integral_mul_const] at h1
  linarith

/-- The integral of `log s`. -/
theorem integral_log_sideSq (hq : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun θ => log (sideSq q θ)) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, log (sideSq q θ) = 0 := by
  have ha := abs_lt_one hq hq1
  refine ⟨(continuous_log_sideSq ha).intervalIntegrable _ _, ?_⟩
  have key := hasSum_mul_series (h := fun _ => 1) continuous_const continuous_cos_succ
    (fun _ _ => abs_cos_le_one _) (summable_log_coef ha) (hasSum_log_coef ha)
  simp only [one_mul, integral_cos_succ, mul_zero] at key
  have h1 := key.unique hasSum_zero
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_div] at h1
  linarith

/-- The integral of `log s/s`. -/
theorem integral_log_sideSq_div (hq : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun θ => log (sideSq q θ) / sideSq q θ) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, log (sideSq q θ) / sideSq q θ =
        2 * π * log (1 - q ^ 2) / (1 - q ^ 2) := by
  have ha := abs_lt_one hq hq1
  refine ⟨((continuous_log_sideSq ha).div (continuous_sideSq q)
    fun θ => (sideSq_pos ha θ).ne').intervalIntegrable _ _, ?_⟩
  have h := hasSum_div_sideSq ha (continuous_log_sideSq ha)
  rw [(integral_log_sideSq hq hq1).2] at h
  have hq2 : |q ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) ha two_ne_zero
  have h1 := h.unique (((hasSum_pow_div_log_of_abs_lt_one hq2).mul_left (-π)).congr_fun fun n => by
    rw [integral_log_mul_cos ha]; ring)
  have h2 : (1 - q ^ 2) ≠ 0 := by nlinarith
  rw [eq_div_iff h2]
  linarith

private theorem hasSum_sinQuot (hq : |q| < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => sinCoef q n * sinRatio n θ) (sinQuot q θ) := by
  refine Summable.hasSum (Summable.of_norm_bounded (summable_sinCoef_bound hq 0) fun n => ?_)
  rw [norm_mul, norm_eq_abs, norm_eq_abs, zero_add, pow_one]
  exact mul_le_mul (abs_sinCoef_le q n) (abs_sinRatio_le n θ) (abs_nonneg _) (by positivity)

private theorem summable_sinCoef (hq : |q| < 1) :
    Summable fun n : ℕ => |sinCoef q n| * ((n : ℝ) + 1) := by
  refine (summable_sinCoef_bound hq 0).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rw [zero_add, pow_one]
  exact mul_le_mul_of_nonneg_right (abs_sinCoef_le q n) (by positivity)

/-- The series of `sinCoef` against powers of a sign. -/
private theorem hasSum_sinCoef (hq : 0 < q) (hq1 : q < 1) (ε : ℝ) :
    HasSum (fun n : ℕ => sinCoef q n + ε * ((-q) ^ (n + 1) / ((n : ℝ) + 1) ^ 2 -
        log q * ((-q) ^ (n + 1) / ((n : ℝ) + 1))))
      (Li₂ q + log q * log (1 - q) + ε * (Li₂ (-q) + log q * log (1 + q))) := by
  have ha := abs_lt_one hq hq1
  have hb : |-q| < 1 := by rwa [abs_neg]
  have h1 := (Polylog.summable_pow_div_pow le_rfl ha.le).hasSum
  have h2 := (Polylog.summable_pow_div_pow le_rfl hb.le).hasSum
  have h3 := hasSum_pow_div_log_of_abs_lt_one ha
  have h4 := hasSum_pow_div_log_of_abs_lt_one hb
  have h := (h1.sub (h3.mul_left (log q))).add ((h2.sub (h4.mul_left (log q))).mul_left ε)
  convert! h using 1
  rw [sub_neg_eq_add]
  unfold Li₂
  ring

/-- The integral of `sinQuot`. -/
theorem integral_sinQuot (hq : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (sinQuot q) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, sinQuot q θ = π * (oddTwo q - log q * oddOne q) := by
  have ha := abs_lt_one hq hq1
  refine ⟨(contDiff_sinQuot ha).continuous.intervalIntegrable _ _, ?_⟩
  have key := hasSum_mul_series (h := fun _ => 1) continuous_const
    (fun n => (contDiff_sinRatio (k := 0) n).continuous) abs_sinRatio_le (summable_sinCoef ha)
    (hasSum_sinQuot ha)
  simp only [integral_sinRatio] at key
  simp only [one_mul] at key
  refine (key.unique (((hasSum_sinCoef hq hq1 (-1)).mul_left (π / 2)).congr_fun fun n => ?_)).trans
    ?_
  · unfold sinCoef
    split_ifs with h
    · rw [h.add_one.neg_pow]; ring
    · rw [(Nat.not_even_iff_odd.1 h).add_one.neg_pow]; ring
  · unfold oddTwo oddOne; ring

/-- The integral of `sinQuot · cos`. -/
theorem integral_sinQuot_mul_cos (hq : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun θ => sinQuot q θ * cos θ) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, sinQuot q θ * cos θ =
        π * (Li₂ (q ^ 2) / 4 + log q * log (1 - q ^ 2) / 2) := by
  have ha := abs_lt_one hq hq1
  refine ⟨((contDiff_sinQuot ha).continuous.mul continuous_cos).intervalIntegrable _ _, ?_⟩
  have key := hasSum_mul_series continuous_cos
    (fun n => (contDiff_sinRatio (k := 0) n).continuous) abs_sinRatio_le (summable_sinCoef ha)
    (hasSum_sinQuot ha)
  simp only [integral_cos_mul_sinRatio] at key
  simp only [mul_comm (cos _)] at key
  refine (key.unique (((hasSum_sinCoef hq hq1 1).mul_left (π / 2)).congr_fun fun n => ?_)).trans ?_
  · unfold sinCoef
    split_ifs with h
    · rw [h.add_one.neg_pow]; ring
    · rw [(Nat.not_even_iff_odd.1 h).add_one.neg_pow]; ring
  · have h1 : Li₂ q + Li₂ (-q) = 2 / 2 ^ 2 * Li₂ (q ^ 2) :=
      Polylog.tsum_pow_div_pow_add_tsum_neg le_rfl ha.le
    have h2 : log (1 - q ^ 2) = log (1 - q) + log (1 + q) := by
      rw [← log_mul (by linarith) (by linarith)]; congr 1; ring
    rw [h2]
    linear_combination π / 2 * h1

private theorem integral_congr_Ioo {f g : ℝ → ℝ} {v : ℝ} (h : ∀ θ ∈ Ioo 0 π, f θ = g θ)
    (hf : IntervalIntegrable f volume 0 π ∧ ∫ θ in (0 : ℝ)..π, f θ = v) :
    IntervalIntegrable g volume 0 π ∧ ∫ θ in (0 : ℝ)..π, g θ = v := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le,
    intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo] at hf ⊢
  exact ⟨hf.1.congr_fun h measurableSet_Ioo,
    by rw [← setIntegral_congr_fun measurableSet_Ioo h, hf.2]⟩

/-- The integral of `S/sin θ`. -/
theorem integral_sinDiff_div_sin (hq : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun θ => (sinTwo q θ - log q * sinOne q θ) / sin θ) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, (sinTwo q θ - log q * sinOne q θ) / sin θ =
        π * (oddTwo q - log q * oddOne q) := by
  refine integral_congr_Ioo (fun θ hθ => ?_) (integral_sinQuot hq hq1)
  rw [← sinQuot_mul_sin (abs_lt_one hq hq1), mul_div_cancel_right₀ _ (sin_pos_of_mem_Ioo hθ).ne']

/-- The integral of `S cos θ/sin θ`. -/
theorem integral_sinDiff_mul_cos_div_sin (hq : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun θ => (sinTwo q θ - log q * sinOne q θ) * cos θ / sin θ) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, (sinTwo q θ - log q * sinOne q θ) * cos θ / sin θ =
        π * (Li₂ (q ^ 2) / 4 + log q * log (1 - q ^ 2) / 2) := by
  refine integral_congr_Ioo (fun θ hθ => ?_) (integral_sinQuot_mul_cos hq hq1)
  rw [← sinQuot_mul_sin (abs_lt_one hq hq1), mul_right_comm,
    mul_div_cancel_right₀ _ (sin_pos_of_mem_Ioo hθ).ne']

/-- The integral of `S sin θ/s`. -/
theorem integral_sin_mul_div_sideSq (hq : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable
        (fun θ => (sinTwo q θ - log q * sinOne q θ) * sin θ / sideSq q θ) volume 0 π ∧
      ∫ θ in (0 : ℝ)..π, (sinTwo q θ - log q * sinOne q θ) * sin θ / sideSq q θ =
        π / (2 * q) * (Li₂ (q ^ 2) + log q * log (1 - q ^ 2)) := by
  have ha := abs_lt_one hq hq1
  have hS := continuous_sinDiff ha
  refine ⟨((hS.mul continuous_sin).div (continuous_sideSq q)
    fun θ => (sideSq_pos ha θ).ne').intervalIntegrable _ _, ?_⟩
  -- the sine coefficients of `S`
  have hsc : Summable fun n : ℕ => |sinCoef q n| * 1 := by
    refine (summable_sinCoef ha).of_nonneg_of_le (fun n => by positivity) fun n => ?_
    gcongr
    linarith [n.cast_nonneg (α := ℝ)]
  have hc (m : ℕ) : ∫ θ in (0 : ℝ)..π, (sinTwo q θ - log q * sinOne q θ) *
      sin (((m : ℝ) + 1) * θ) = sinCoef q m * (π / 2) := by
    have key := hasSum_mul_series (continuous_sin_succ m) continuous_sin_succ
      (fun _ _ => abs_sin_le_one _) hsc (f := fun θ => sinTwo q θ - log q * sinOne q θ) fun θ => by
        rw [← sinQuot_mul_sin ha]
        refine ((hasSum_sinQuot ha θ).mul_right (sin θ)).congr_fun fun n => ?_
        rw [mul_assoc, sinRatio_mul_sin]
    simp only [integral_sin_mul_sin] at key
    simp only [mul_comm _ (sin (((m : ℝ) + 1) * _))]
    exact eq_of_hasSum_single m key
  -- the sine series of `q sin θ/s`
  have hg (θ : ℝ) : HasSum (fun n : ℕ => q ^ (n + 1) * sin (((n : ℝ) + 1) * θ))
      (q * sin θ / sideSq q θ) := hasSum_sin_geometric ha θ
  have key := hasSum_mul_series hS continuous_sin_succ (fun _ _ => abs_sin_le_one _)
    (summable_pow_succ ha) hg
  simp only [hc] at key
  have hq2 : |q ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) ha two_ne_zero
  have h1 := (Polylog.summable_pow_div_pow le_rfl hq2.le).hasSum
  have h2 := hasSum_pow_div_log_of_abs_lt_one hq2
  have h3 := key.unique (((h1.sub (h2.mul_left (log q))).mul_left (π / 2)).congr_fun fun n => by
    unfold sinCoef; ring)
  have e (θ : ℝ) : (sinTwo q θ - log q * sinOne q θ) * (q * sin θ / sideSq q θ) =
      q * ((sinTwo q θ - log q * sinOne q θ) * sin θ / sideSq q θ) := by ring
  simp only [e, intervalIntegral.integral_const_mul] at h3
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  unfold Li₂
  linear_combination 2 * h3

end QED.TotalProof.Lbl

end

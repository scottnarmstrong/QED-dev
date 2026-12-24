/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Decode
public import QED.Polylog.HPLSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Taylor series of words with the quarter letters, and their values at `1`

`hpl4 w x = ∑ₙ coef4 w n xⁿ` on `(0, 1)` for a word with no trailing `0`, and the partial sums
of the coefficients tend to `hpl4 w 1` if moreover the first letter is not `1`
(`QED.Polylog.HPL4.sumCoef4AtOne`). For the first letters `-1`, `qa`, `qb` the coefficients of
the kernel change sign under a shift by one or two, which makes the sums `c n + c (n + q)`
absolutely summable; Abel's limit theorem does the rest.
-/

@[expose] public section

open Real Set Filter Topology Finset
open QED.Polylog.HPL (sum_one_div_sqrt_le summable_mul_pow_of_abs_le_one
  hasDerivAt_tsum_mul_pow summable_one_div_mul_sqrt)

namespace QED.Polylog.HPL4

open Letter4

/-! ### Kernel coefficients -/

theorem abs_kap_le_one (a : Letter4) (n : ℕ) : |(kap a n : ℝ)| ≤ 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  unfold kap
  rcases h with h | h | h | h <;> rw [h] <;> cases a <;> simp [kapR, Char4.valR]

/-- The sign of the kernel coefficients under a shift by two. -/
def kapSign : Letter4 → ℤ
  | qa => -1
  | qb => -1
  | _ => 1

theorem kap_add_two (a : Letter4) (n : ℕ) : kap a (n + 2) = kapSign a * kap a n := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  unfold kap
  rcases h with h | h | h | h <;> rw [Nat.add_mod, h] <;> cases a <;> rfl

theorem kap_negOne_succ (n : ℕ) : kap negOne (n + 1) = -kap negOne n := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  unfold kap
  rcases h with h | h | h | h <;> rw [Nat.add_mod, h] <;> rfl

/-- The Taylor series of a kernel. -/
theorem hasSum_kap {a : Letter4} (ha : a ≠ zero) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n => (kap a n : ℝ) * y ^ n) (a.kernel y) := by
  have hs : Summable fun n => (kap a n : ℝ) * y ^ n :=
    summable_mul_pow_of_abs_le_one (abs_kap_le_one a) (abs_lt.2 ⟨by linarith [hy.1], hy.2⟩)
  have h := hs.sum_add_tsum_nat_add 2
  have h2 : ∑' n, (kap a (n + 2) : ℝ) * y ^ (n + 2) =
      kapSign a * y ^ 2 * ∑' n, (kap a n : ℝ) * y ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [kap_add_two]
    push_cast
    ring
  rw [h2] at h
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, zero_add, mul_one] at h
  convert hs.hasSum using 1
  set S := ∑' n, (kap a n : ℝ) * y ^ n
  have h1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
  have h3 : 1 + y ≠ 0 := by linarith [hy.1]
  have h4 : 1 + y ^ 2 ≠ 0 := by positivity
  cases a with
  | zero => exact absurd rfl ha
  | one =>
    norm_num [kap, kapR, kapSign] at h
    rw [kernel_one, inv_eq_iff_eq_inv, ← one_div, eq_div_iff_mul_eq (by
      rintro h0; rw [h0] at h; linarith [hy.1])]
    exact mul_left_cancel₀ h3 (by linear_combination -h)
  | negOne =>
    norm_num [kap, kapR, kapSign] at h
    rw [kernel_negOne, inv_eq_iff_eq_inv, ← one_div, eq_div_iff_mul_eq (by
      rintro h0; rw [h0] at h; linarith [hy.2])]
    exact mul_left_cancel₀ h1 (by linear_combination -h)
  | qa =>
    norm_num [kap, kapR, kapSign, Char4.valR] at h
    rw [kernel_qa]
    field_simp
    linear_combination h
  | qb =>
    norm_num [kap, kapR, kapSign, Char4.valR] at h
    rw [kernel_qb]
    field_simp
    linear_combination h

/-! ### The coefficients -/

/-- The convolution with the kernel coefficients. -/
noncomputable def kapSum (a : Letter4) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ range n, (kap a (n - 1 - m) : ℝ) * c m

theorem coef4_zero_cons (w : List Letter4) (n : ℕ) : coef4 (zero :: w) n = coef4 w n / n := rfl

theorem coef4_cons {a : Letter4} (ha : a ≠ zero) (w : List Letter4) (n : ℕ) :
    coef4 (a :: w) n = kapSum a (coef4 w) n / n := by
  cases a with
  | zero => exact absurd rfl ha
  | one => rfl
  | negOne => rfl
  | qa => rfl
  | qb => rfl

@[simp] theorem coef4_cons_zero (a : Letter4) (w : List Letter4) : coef4 (a :: w) 0 = 0 := by
  cases a <;> simp [coef4]

theorem abs_kapSum_le (a : Letter4) (c : ℕ → ℝ) (n : ℕ) :
    |kapSum a c n| ≤ ∑ m ∈ range n, |c m| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_kap_le_one a _)

theorem abs_coef4_le_one : ∀ (w : List Letter4) (n : ℕ), |coef4 w n| ≤ 1
  | [], n => by by_cases h : n = 0 <;> simp [coef4, h]
  | a :: w, n => by
    rcases n with _ | n
    · simp
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    by_cases ha : a = zero
    · subst ha
      rw [coef4_zero_cons, abs_div, Nat.abs_cast]
      exact (div_le_self (abs_nonneg _) (by norm_cast; omega)).trans (abs_coef4_le_one w _)
    · rw [coef4_cons ha, abs_div, Nat.abs_cast, div_le_one hn]
      calc |kapSum a (coef4 w) (n + 1)| ≤ ∑ m ∈ range (n + 1), |coef4 w m| := abs_kapSum_le _ _ _
        _ ≤ ∑ m ∈ range (n + 1), (1 : ℝ) := sum_le_sum fun m _ => abs_coef4_le_one w m
        _ = _ := by simp

/-- The convolution of a sequence with decay `C / √(n + 1)`. -/
theorem abs_kapSum_le_sqrt (a : Letter4) {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, |c n| ≤ C / √((n : ℝ) + 1)) (n : ℕ) :
    |kapSum a c n| ≤ C * (2 * √(n : ℝ)) := by
  calc |kapSum a c n| ≤ ∑ m ∈ range n, |c m| := abs_kapSum_le _ _ _
    _ ≤ ∑ m ∈ range n, C * (1 / √((m : ℝ) + 1)) :=
        sum_le_sum fun m _ => by rw [mul_one_div]; exact h m
    _ = C * ∑ m ∈ range n, 1 / √((m : ℝ) + 1) := by rw [mul_sum]
    _ ≤ C * (2 * √(n : ℝ)) := by gcongr; exact sum_one_div_sqrt_le _

/-- The decay `|coef4 w n| ≤ 3 ^ |w| / √(n + 1)`. -/
theorem abs_coef4_le : ∀ (w : List Letter4) (n : ℕ),
    |coef4 w n| ≤ 3 ^ w.length / √((n : ℝ) + 1)
  | [], n => by
    rcases n with _ | n
    · simp [coef4]
    · simp only [coef4, n.succ_ne_zero, ↓reduceIte, abs_zero]
      positivity
  | a :: w, n => by
    rcases n with _ | n
    · simp only [coef4_cons_zero, abs_zero]
      positivity
    have ih := abs_coef4_le w
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hb := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1)
    have h3 : (3 : ℝ) ^ w.length ≤ 3 ^ (a :: w).length :=
      pow_le_pow_right₀ (by norm_num) (by simp)
    by_cases ha : a = zero
    · subst ha
      rw [coef4_zero_cons, abs_div, Nat.abs_cast]
      calc |coef4 w (n + 1)| / ((n + 1 : ℕ) : ℝ) ≤ |coef4 w (n + 1)| :=
            div_le_self (abs_nonneg _) (by norm_cast; omega)
        _ ≤ _ := ih _
        _ ≤ _ := by gcongr
    · rw [coef4_cons ha, abs_div, Nat.abs_cast, List.length_cons, pow_succ]
      set C : ℝ := 3 ^ w.length
      have hC : 0 ≤ C := by positivity
      have hsum := abs_kapSum_le_sqrt a hC ih (n + 1)
      set s := √((n + 1 : ℕ) : ℝ)
      set t := √(((n + 1 : ℕ) : ℝ) + 1)
      have hs : 0 < s := Real.sqrt_pos.2 hn
      have hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hn.le
      have ht2 : t ^ 2 = ((n + 1 : ℕ) : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hts : 2 * t ≤ 3 * s := by
        have h1 : (2 * t) ^ 2 ≤ (3 * s) ^ 2 := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
          nlinarith
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
      rw [div_le_div_iff₀ hn hb]
      calc |kapSum a (coef4 w) (n + 1)| * t ≤ C * (2 * s) * t := by gcongr
        _ = C * s * (2 * t) := by ring
        _ ≤ C * s * (3 * s) := by gcongr
        _ = C * 3 * ((n + 1 : ℕ) : ℝ) := by rw [← hs2]; ring

/-! ### The power series -/

theorem last_ne_of_cons {a : Letter4} {w : List Letter4}
    (hw : (a :: w).getLast? ≠ some zero) : w.getLast? ≠ some zero := by
  cases w with
  | nil => simp
  | cons b w => simpa [List.getLast?_cons_cons] using hw

theorem not_zeros_of_last {w : List Letter4} (hne : w ≠ [])
    (hw : w.getLast? ≠ some zero) : ¬MwordZeros zero w := by
  intro h
  apply hw
  rw [List.getLast?_eq_some_getLast hne, h _ (List.getLast_mem hne)]

/-- The derivative series of a word. -/
theorem hasSum_coef4_deriv (a : Letter4) {w : List Letter4}
    (hw : (a :: w).getLast? ≠ some zero) {y H : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hH : HasSum (fun n => coef4 w n * y ^ n) H) :
    HasSum (fun n => coef4 (a :: w) n * ((n : ℝ) * y ^ (n - 1))) (a.kernel y * H) := by
  have hy0 : y ≠ 0 := hy.1.ne'
  by_cases ha : a = zero
  · subst ha
    obtain ⟨b, w, rfl⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hw
      | cons b w' => exact ⟨b, w', rfl⟩
    rw [kernel_zero]
    convert hH.mul_left y⁻¹ using 1
    funext n
    rcases n with _ | n
    · simp
    · rw [coef4_zero_cons, Nat.add_sub_cancel, pow_succ]
      push_cast
      field_simp
  · have hy1 : |y| < 1 := abs_lt.2 ⟨by linarith [hy.1], hy.2⟩
    have hK := hasSum_kap ha hy
    have hP := hasSum_sum_range_mul_of_summable_norm hH.summable.norm hK.summable.norm
    rw [hH.tsum_eq, hK.tsum_eq] at hP
    rw [mul_comm (a.kernel y), ← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, sum_singleton, coef4_cons_zero, zero_mul, sub_zero]
    convert hP using 1
    funext k
    rw [coef4_cons ha, Nat.add_sub_cancel, kapSum]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_right_comm, div_self hk, one_mul, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have e : k = m + (k - m) := by rw [Finset.mem_range] at hm; omega
    have e' : y ^ k = y ^ m * y ^ (k - m) := by rw [← pow_add, ← e]
    rw [Nat.add_sub_cancel, e']
    ring

/-- `hpl4 w x = ∑ₙ coef4 w n xⁿ` on `(0, 1)` for a word with no trailing `0`. -/
theorem hasSum_coef4_mul_pow (w : List Letter4) (hw : w.getLast? ≠ some zero) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : HasSum (fun n => coef4 w n * x ^ n) (hpl4 w x) := by
  induction w generalizing x with
  | nil =>
    rw [hpl4_nil]
    convert hasSum_ite_eq 0 (1 : ℝ) using 1
    funext n
    by_cases h : n = 0 <;> simp [coef4, h]
  | cons a w ih =>
    have hne := not_zeros_of_last (List.cons_ne_nil a w) hw
    have hc := abs_coef4_le_one (a :: w)
    have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun z => ∑' n, coef4 (a :: w) n * z ^ n)
        (a.kernel y * hpl4 w y) y := by
      intro y hy
      have hd := hasDerivAt_tsum_mul_pow hc (abs_lt.2 ⟨by linarith [hy.1], hy.2⟩)
      rwa [(hasSum_coef4_deriv a hw hy (ih (last_ne_of_cons hw) hy)).tsum_eq] at hd
    have h0 : Tendsto (fun z => ∑' n, coef4 (a :: w) n * z ^ n) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := (hasDerivAt_tsum_mul_pow hc (x := 0) (by simp)).continuousAt
      have h00 : (∑' n, coef4 (a :: w) n * (0 : ℝ) ^ n) = 0 := by
        rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
        simp
      have := hc0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [h00] at this
    rw [eq_hpl4_cons_of_hasDerivAt hne hF h0 x hx]
    exact (summable_mul_pow_of_abs_le_one hc (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)).hasSum

/-! ### Convergence at `1` -/

/-- If `c n + c (n + q)` is summable and `c n → 0`, then the partial sums of `c` converge. -/
theorem exists_tendsto_sum_of_shift {c : ℕ → ℝ} (q : ℕ) (hc : Tendsto c atTop (𝓝 0))
    (hs : Summable fun n => c n + c (n + q)) :
    ∃ L, Tendsto (fun N => ∑ n ∈ range N, c n) atTop (𝓝 L) := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N => ∑ i ∈ range q, c (N + i)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range q) fun i _ =>
      hc.comp (tendsto_add_atTop_nat i)
    simpa using this
  refine ⟨_, (((h1.sub h2).add_const (∑ i ∈ range q, c i)).const_mul (1 / 2)).congr fun N => ?_⟩
  have h3 := sum_range_add c N q
  have h4 := sum_range_add c q N
  rw [add_comm q N, h3] at h4
  have h5 : ∑ n ∈ range N, c (n + q) = ∑ n ∈ range N, c (q + n) :=
    sum_congr rfl fun n _ => by rw [add_comm]
  rw [sum_add_distrib, h5]
  linarith

theorem tendsto_coef4_zero (w : List Letter4) : Tendsto (coef4 w) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (3 : ℝ) ^ w.length * (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => √((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h1.inv_tendsto_atTop.const_mul ((3 : ℝ) ^ w.length)
  refine squeeze_zero_norm (fun n => ?_) h
  rw [Real.norm_eq_abs, ← div_eq_mul_inv]
  exact abs_coef4_le w n

/-- The convolution changes sign under the shift `q`, up to `q` new terms. -/
theorem kapSum_add {a : Letter4} {q : ℕ} (hq : ∀ n, kap a (n + q) = -kap a n) (c : ℕ → ℝ)
    (n : ℕ) : kapSum a c (n + q) =
      -kapSum a c n + ∑ i ∈ range q, (kap a (q - 1 - i) : ℝ) * c (n + i) := by
  unfold kapSum
  rw [sum_range_add, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [show n + q - 1 - m = n - 1 - m + q by omega, hq]
    push_cast
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [show n + q - 1 - (n + i) = q - 1 - i by omega]

theorem exists_tendsto_of_shift {a : Letter4} (ha : a ≠ zero) {q : ℕ} (hq0 : 1 ≤ q)
    (hq : ∀ n, kap a (n + q) = -kap a n) (w : List Letter4) :
    ∃ L, Tendsto (fun N => ∑ n ∈ range N, coef4 (a :: w) n) atTop (𝓝 L) := by
  refine exists_tendsto_sum_of_shift q (tendsto_coef4_zero _) ?_
  set C : ℝ := 3 ^ w.length
  have hC : 0 ≤ C := by positivity
  set d := coef4 w
  have hd : ∀ n : ℕ, |d n| ≤ C / √((n : ℝ) + 1) := abs_coef4_le w
  refine Summable.of_norm_bounded (summable_one_div_mul_sqrt.mul_left (5 * C * q)) fun n => ?_
  rw [Real.norm_eq_abs, coef4_cons ha, coef4_cons ha, kapSum_add hq]
  set P := kapSum a d n
  set E := ∑ i ∈ range q, (kap a (q - 1 - i) : ℝ) * d (n + i)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  set s := √((n : ℝ) + 1)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hE : |E| ≤ q * (C / s) := by
    calc |E| ≤ ∑ i ∈ range q, |(kap a (q - 1 - i) : ℝ) * d (n + i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range q, C / s := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (abs_kap_le_one a _)).trans
          ((hd (n + i)).trans (div_le_div_of_nonneg_left hC hs (Real.sqrt_le_sqrt ?_)))
        push_cast
        linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
      _ = q * (C / s) := by simp
  have hP : |P| ≤ C * (2 * s) :=
    (abs_kapSum_le_sqrt a hC hd n).trans (by
      gcongr
      exact Real.sqrt_le_sqrt (by linarith))
  have hE' : |E / ((n + q : ℕ) : ℝ)| ≤ C * q * (1 / (((n : ℝ) + 1) * s)) := by
    rw [abs_div, Nat.abs_cast]
    push_cast
    calc |E| / ((n : ℝ) + q) ≤ q * (C / s) / ((n : ℝ) + 1) := by gcongr
      _ = _ := by field_simp
  have hP' : |P / (n : ℝ) - P / ((n + q : ℕ) : ℝ)| ≤ 4 * C * q * (1 / (((n : ℝ) + 1) * s)) := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · have : P = 0 := by simp [P, h0, kapSum]
      rw [this]
      simp only [zero_div, sub_zero, abs_zero]
      positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : P / (n : ℝ) - P / ((n + q : ℕ) : ℝ) = P * q / (n * (n + q)) := by
      push_cast
      field_simp
      ring
    rw [e, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < n * (n + q)),
      div_le_iff₀ (by positivity)]
    have h1 : ((n : ℝ) + 1) * s ^ 2 ≤ 2 * (n * (n + q)) := by rw [hs2]; nlinarith
    calc |P| * q ≤ C * (2 * s) * q := by gcongr
      _ = 2 * C * q * (1 / (((n : ℝ) + 1) * s)) * (((n : ℝ) + 1) * s ^ 2) := by field_simp
      _ ≤ 2 * C * q * (1 / (((n : ℝ) + 1) * s)) * (2 * (n * (n + q))) := by gcongr
      _ = _ := by ring
  calc _ = |(P / (n : ℝ) - P / ((n + q : ℕ) : ℝ)) + E / ((n + q : ℕ) : ℝ)| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hP' hE')
    _ = _ := by ring

theorem exists_tendsto_sum_coef4 {a : Letter4} (ha : a ≠ one) {w : List Letter4} :
    ∃ L, Tendsto (fun N => ∑ n ∈ range N, coef4 (a :: w) n) atTop (𝓝 L) := by
  cases a with
  | one => exact absurd rfl ha
  | negOne => exact exists_tendsto_of_shift (by simp) le_rfl kap_negOne_succ w
  | qa =>
    exact exists_tendsto_of_shift (by simp) one_le_two
      (fun n => by rw [kap_add_two]; simp [kapSign]) w
  | qb =>
    exact exists_tendsto_of_shift (by simp) one_le_two
      (fun n => by rw [kap_add_two]; simp [kapSign]) w
  | zero =>
    refine ⟨_, (Summable.of_norm_bounded
      (summable_one_div_mul_sqrt.mul_left (2 * 3 ^ w.length)) fun n => ?_).hasSum.tendsto_sum_nat⟩
    rw [Real.norm_eq_abs]
    rcases n with _ | n
    · simp only [coef4_cons_zero, abs_zero]
      positivity
    rw [coef4_zero_cons, abs_div, Nat.abs_cast]
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hs : 0 < √(((n + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h1 := abs_coef4_le w (n + 1)
    set C : ℝ := 3 ^ w.length
    have hC : 0 ≤ C := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      linarith
    rw [div_le_iff₀ hn]
    set t := √(((n + 1 : ℕ) : ℝ) + 1)
    calc |coef4 w (n + 1)| ≤ C / t := h1
      _ = C / ((((n + 1 : ℕ) : ℝ) + 1) * t) * (((n + 1 : ℕ) : ℝ) + 1) := by field_simp
      _ ≤ C / ((((n + 1 : ℕ) : ℝ) + 1) * t) * (2 * ((n + 1 : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring

/-- **Values at `1` as limits of the partial sums of the Taylor coefficients.** -/
theorem sumCoef4AtOne : SumCoef4AtOne := by
  intro w hw1 hw0
  cases w with
  | nil =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [coef4, hN]
  | cons a w =>
    have ha : a ≠ one := fun h => hw1 (by simp [h])
    obtain ⟨L, hL⟩ := exists_tendsto_sum_coef4 ha (w := w)
    have hH : Tendsto (hpl4 (a :: w)) (𝓝[<] 1) (𝓝 L) :=
      (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hL).congr' (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using
          (hasSum_coef4_mul_pow _ hw0 hx).tsum_eq)
    rwa [tendsto_nhds_unique (tendsto_hpl4_one ha w) hH]

end QED.Polylog.HPL4

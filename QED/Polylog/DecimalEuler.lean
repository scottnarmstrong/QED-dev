/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.DecimalElementary
import Mathlib.Data.Nat.Choose.Sum

/-! # Euler acceleration of the alternating reciprocal-power series

Binomial averages of partial sums enclose the series with an error at most
the first term divided by a power of two. The proof uses nonnegative
successive differences of reciprocal powers.
-/

@[expose] public section

open Finset

namespace QED.Polylog

/-- Forward difference with the sign appropriate for decreasing sequences. -/
def decDiff (f : ℕ → ℝ) (i : ℕ) : ℝ := f i - f (i + 1)

/-- The iterated decreasing difference. -/
def decIter : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | n + 1, f => decIter n (decDiff f)

/-- All differences through a specified order are nonnegative. -/
def DecPositive (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ j ≤ n, ∀ i, 0 ≤ decIter j f i

theorem decIter_add (n : ℕ) (f g : ℕ → ℝ) :
    decIter n (fun i => f i + g i) = fun i => decIter n f i + decIter n g i := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [decIter, show decDiff (fun i => f i + g i) =
      (fun i => decDiff f i + decDiff g i) by funext i; unfold decDiff; ring, ih]
    rfl

theorem decIter_shift (n : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    decIter n (fun i => f (i + a)) = fun i => decIter n f (i + a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [decIter, show decDiff (fun i => f (i + a)) =
      (fun i => decDiff f (i + a)) by funext i; unfold decDiff; rw [show i + a + 1 = i + 1 + a by omega], ih]
    rfl

theorem decIter_diff (n : ℕ) (f : ℕ → ℝ) :
    decDiff (decIter n f) = decIter (n + 1) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (decDiff f)

theorem DecPositive.add {n : ℕ} {f g : ℕ → ℝ}
    (hf : DecPositive n f) (hg : DecPositive n g) :
    DecPositive n (fun i => f i + g i) := by
  intro j hj i
  rw [decIter_add]
  exact add_nonneg (hf j hj i) (hg j hj i)

theorem DecPositive.shift {n : ℕ} {f : ℕ → ℝ} (hf : DecPositive n f) (a : ℕ) :
    DecPositive n (fun i => f (i + a)) := by
  intro j hj i
  rw [decIter_shift]
  exact hf j hj (i + a)

theorem DecPositive.diff {n : ℕ} {f : ℕ → ℝ} (hf : DecPositive (n + 1) f) :
    DecPositive n (decDiff f) := by
  intro j hj i
  exact hf (j + 1) (by omega) i

theorem DecPositive.mul {n : ℕ} {f g : ℕ → ℝ}
    (hf : DecPositive n f) (hg : DecPositive n g) :
    DecPositive n (fun i => f i * g i) := by
  induction n generalizing f g with
  | zero =>
    intro j hj i
    have : j = 0 := by omega
    subst j
    exact mul_nonneg (hf 0 le_rfl i) (hg 0 le_rfl i)
  | succ n ih =>
    intro j hj i
    cases j with
    | zero => exact mul_nonneg (hf 0 (by omega) i) (hg 0 (by omega) i)
    | succ j =>
      have hf' : DecPositive n f := fun k hk => hf k (by omega)
      have hg' : DecPositive n g := fun k hk => hg k (by omega)
      have h := (ih hf.diff hg').add (ih (hf'.shift 1) hg.diff)
      have he : decDiff (fun i => f i * g i) =
          fun i => decDiff f i * g i + f (i + 1) * decDiff g i := by
        funext i
        unfold decDiff
        ring
      rw [decIter, he]
      exact h j (by omega) i

/-- Every reciprocal shifted by a positive real has nonnegative differences. -/
theorem decPositive_inv (n : ℕ) (c : ℝ) (hc : 0 < c) :
    DecPositive n (fun i => 1 / ((i : ℝ) + c)) := by
  induction n generalizing c with
  | zero =>
    intro j hj i
    have : j = 0 := by omega
    subst j
    exact div_nonneg (by norm_num) (by positivity)
  | succ n ih =>
    intro j hj i
    cases j with
    | zero => exact div_nonneg (by norm_num) (by positivity)
    | succ j =>
      have h := (ih c hc).mul (ih (c + 1) (by positivity))
      have he : decDiff (fun i => 1 / ((i : ℝ) + c)) =
          fun i : ℕ => 1 / ((i : ℝ) + c) * (1 / ((i : ℝ) + (c + 1))) := by
        funext i
        unfold decDiff
        push_cast
        have h1 : (i : ℝ) + c ≠ 0 := by positivity
        have h2 : (i : ℝ) + 1 + c ≠ 0 := by positivity
        have h3 : (i : ℝ) + (c + 1) ≠ 0 := by positivity
        field_simp
        ring
      rw [decIter, he]
      exact h j (by omega) i

/-- The reciprocal fifth powers used in the zeta series. -/
noncomputable def fifthTerm (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1) ^ 5

theorem fifthTerm_positive (n : ℕ) : DecPositive n fifthTerm := by
  have h := decPositive_inv n 1 zero_lt_one
  convert ((((h.mul h).mul h).mul h).mul h) using 1
  funext i
  unfold fifthTerm
  rw [← one_div_pow]
  ring

theorem decIter_summable (n : ℕ) (f : ℕ → ℝ) (hf : Summable f) :
    Summable (decIter n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    exact ih (decDiff f) (hf.sub ((summable_nat_add_iff 1).mpr hf))

theorem decIter_antitone (n : ℕ) (f : ℕ → ℝ) (hf : DecPositive (n + 1) f) :
    Antitone (decIter n f) := by
  apply antitone_nat_of_succ_le
  intro i
  have h := hf (n + 1) le_rfl i
  rw [← decIter_diff, decDiff] at h
  linarith

theorem decIter_le (n : ℕ) (f : ℕ → ℝ) (hf : ∀ n, DecPositive n f) (i : ℕ) :
    decIter n f i ≤ f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← decIter_diff, decDiff]
    exact (sub_le_self _ (hf n n le_rfl (i + 1))).trans ih

/-- The alternating series starting at an index, with its initial sign positive. -/
noncomputable def altTail (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j * f (j + i)

theorem altTail_diff (f : ℕ → ℝ) (hf : Summable f) :
    decDiff (altTail f) = altTail (decDiff f) := by
  funext i
  unfold decDiff altTail
  have hs (i : ℕ) : Summable (fun j => (-1 : ℝ) ^ j * f (j + i)) :=
    ((summable_nat_add_iff i).mpr hf).alternating
  rw [← (hs i).tsum_sub (hs (i + 1))]
  apply tsum_congr
  intro j
  rw [mul_sub, Nat.add_assoc]

theorem decIter_altTail (n : ℕ) (f : ℕ → ℝ) (hf : Summable f) :
    decIter n (altTail f) = altTail (decIter n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [decIter, altTail_diff f hf, ih (decDiff f) (by exact hf.sub ((summable_nat_add_iff 1).mpr hf))]
    rfl

theorem altTail_bounds (f : ℕ → ℝ) (hf : Summable f) (ha : Antitone f) :
    0 ≤ altTail f 0 ∧ altTail f 0 ≤ f 0 := by
  have h := hf.tendsto_alternating_series_tsum
  have hl := ha.alternating_series_le_tendsto h 0
  have hh := ha.tendsto_le_alternating_series h 0
  simpa [altTail] using And.intro hl hh

/-- Unnormalised binomial average of a sequence. -/
noncomputable def binomialSum (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), (n.choose i : ℝ) * f i

theorem binomialSum_succ (n : ℕ) (f : ℕ → ℝ) :
    binomialSum (n + 1) f = binomialSum n f + binomialSum n (fun i => f (i + 1)) :=
  sum_choose_succ_mul (fun i _ => f i) n

theorem binomialSum_add (n : ℕ) (f g : ℕ → ℝ) :
    binomialSum n (fun i => f i + g i) = binomialSum n f + binomialSum n g := by
  simp only [binomialSum, mul_add, sum_add_distrib]

theorem binomialSum_sub (n : ℕ) (f g : ℕ → ℝ) :
    binomialSum n (fun i => f i - g i) = binomialSum n f - binomialSum n g := by
  simp only [binomialSum, mul_sub, sum_sub_distrib]

theorem binomialSum_const (n : ℕ) (c : ℝ) :
    binomialSum n (fun _ => c) = 2 ^ n * c := by
  rw [binomialSum, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

theorem binomialSum_alternating (n : ℕ) (f : ℕ → ℝ) :
    binomialSum n (fun i => (-1 : ℝ) ^ i * f i) = decIter n f 0 := by
  induction n generalizing f with
  | zero => simp [binomialSum, decIter]
  | succ n ih =>
    rw [binomialSum_succ]
    have he : (fun i => (-1 : ℝ) ^ (i + 1) * f (i + 1)) =
        fun i => 0 - (-1 : ℝ) ^ i * f (i + 1) := by
      funext i
      rw [pow_succ]
      ring
    rw [he, binomialSum_sub, binomialSum_const, mul_zero, zero_sub, ← sub_eq_add_neg,
      ← binomialSum_sub]
    simp_rw [← mul_sub]
    exact ih (decDiff f)

/-- The alternating partial sums. -/
noncomputable def altPartial (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1 : ℝ) ^ i * f i

theorem altTail_split (f : ℕ → ℝ) (hf : Summable f) (n : ℕ) :
    altPartial f n = altTail f 0 - (-1 : ℝ) ^ n * altTail f n := by
  have h := hf.alternating.sum_add_tsum_nat_add n
  unfold altPartial altTail
  simp only [Nat.add_zero] at *
  have he : (∑' i : ℕ, (-1 : ℝ) ^ (i + n) * f (i + n)) =
      (-1 : ℝ) ^ n * ∑' i : ℕ, (-1 : ℝ) ^ i * f (i + n) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [pow_add]
    ring
  rw [he] at h
  linarith

/-- The binomial average differs from the alternating series by at most its first
term divided by the power of two. -/
theorem binomial_alt_bounds (n : ℕ) (f : ℕ → ℝ) (hf : Summable f)
    (hp : ∀ n, DecPositive n f) :
    binomialSum n (altPartial f) ≤ 2 ^ n * altTail f 0 ∧
      2 ^ n * altTail f 0 ≤ binomialSum n (altPartial f) + f 0 := by
  have he : binomialSum n (altPartial f) =
      2 ^ n * altTail f 0 - altTail (decIter n f) 0 := by
    rw [show altPartial f = (fun i => altTail f 0 - (-1 : ℝ) ^ i * altTail f i) from
      funext (altTail_split f hf)]
    rw [binomialSum_sub, binomialSum_const, binomialSum_alternating, decIter_altTail n f hf]
  have h := altTail_bounds (decIter n f) (decIter_summable n f hf)
    (decIter_antitone n f (hp (n + 1)))
  rw [he]
  constructor <;> linarith [h.1, h.2, decIter_le n f hp 0]

end QED.Polylog

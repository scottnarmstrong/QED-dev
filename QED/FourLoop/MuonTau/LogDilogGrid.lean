module

public import QED.FourLoop.MuonTau.DirectBubble
public import QED.Polylog.DecimalConstants
public import QED.Polylog.Reflection
public import QED.Polylog.ConstBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # High precision logarithms and dilogarithms of the real kernel arguments -/

@[expose] public section

open QED.Numerics QED.Polylog Set Real Finset

namespace QED.FourLoop.MuonTau

/-- Three square-root reductions make the log series argument small for a normalized input. -/
def logRootUnit (I : GridInterval) : GridInterval :=
  8 * gridLogSmall (gridSqrt (gridSqrt (gridSqrt I)))

theorem logRootUnit_mem {I : GridInterval} {x : ℝ} (hx : x ∈ I) (hx0 : 0 < x) :
    Real.log x ∈ logRootUnit I := by
  have h1 := gridSqrt_mem hx hx0.le
  have h2 := gridSqrt_mem h1 (Real.sqrt_nonneg _)
  have h3 := gridSqrt_mem h2 (Real.sqrt_nonneg _)
  have h := Interval.mem_mul (Interval.mem_ofNat (S := gridScale) 8)
    (gridLogSmall_mem h3 (by positivity))
  have he : Real.log (Real.sqrt (Real.sqrt (Real.sqrt x))) = Real.log x / 8 := by
    rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt hx0.le]
    ring
  rw [he, show 8 * (Real.log x / 8) = Real.log x by ring] at h
  exact h

/-- Logarithm with binary normalization and square-root reduction of the normalized mantissa. -/
def gridLogHigh (I : GridInterval) : GridInterval :=
  let k := Nat.log2 (I.lo.toNat / gridScale)
  logRootUnit (I / gridPow 2 k) + (k : GridInterval) * logRootUnit 2

theorem gridLogHigh_mem {I : GridInterval} {x : ℝ} (hx : x ∈ I) (hx0 : 0 < x) :
    Real.log x ∈ gridLogHigh I := by
  unfold gridLogHigh
  let k := Nat.log2 (I.lo.toNat / gridScale)
  have hp : (2 : ℝ) ^ k ∈ gridPow 2 k := gridPow_mem (Interval.mem_ofNat 2) k
  have h := Interval.mem_add (logRootUnit_mem (Interval.mem_div hx hp) (by positivity))
    (Interval.mem_mul (Interval.mem_natCast (S := gridScale) k) (logRootUnit_mem (Interval.mem_ofNat 2) (by norm_num)))
  rw [Real.log_div hx0.ne' (by positivity), Real.log_pow] at h
  convert h using 1
  ring

/-- The logarithm for small positive inputs uses the logarithm of the reciprocal. -/
def gridLogFull (I : GridInterval) : GridInterval :=
  if I.leRat 1 then -gridLogHigh I⁻¹ else gridLogHigh I

theorem gridLogFull_mem {I : GridInterval} {x : ℝ} (hx : x ∈ I) (hx0 : 0 < x) :
    Real.log x ∈ gridLogFull I := by
  unfold gridLogFull
  split_ifs
  · have h := Interval.mem_neg (gridLogHigh_mem (Interval.mem_inv hx) (inv_pos.mpr hx0))
    rwa [Real.log_inv, neg_neg] at h
  · exact gridLogHigh_mem hx hx0

/-- The certified high-precision pi enclosure, rounded to the grid scale. -/
def gridPi : GridInterval := Interval.span (Interval.ofRat piD108.lo) (Interval.ofRat piD108.hi)

theorem gridPi_mem : Real.pi ∈ gridPi := by
  have h := pi_contains_d108
  change (piD108.lo : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piD108.hi : ℝ) at h
  exact Interval.mem_span_of_monotoneOn (g := fun x : ℝ => x) (fun _ _ _ _ hxy => hxy) h
    (Interval.mem_ofRat _) (Interval.mem_ofRat _)

/-- The dilogarithm series evaluated by Horner's rule, beginning at coefficient `k+1`. -/
def dilogPolynomial (t : GridInterval) (k : ℕ) : ℕ → GridInterval
  | 0 => 0
  | n + 1 => t * (Interval.ofFrac 1 ((k + 1) ^ 2) + dilogPolynomial t (k + 1) n)

theorem dilogPolynomial_mem {t : GridInterval} {x : ℝ} (hx : x ∈ t) (k n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (i + 1) / ((k : ℝ) + i + 1) ^ 2) ∈ dilogPolynomial t k n := by
  induction n generalizing k with
  | zero => simpa [dilogPolynomial] using (Interval.mem_zero (S := gridScale))
  | succ n ih =>
    have h := Interval.mem_mul hx (Interval.mem_add (Interval.mem_ofFrac (S := gridScale) 1 ((k+1)^2)) (ih (k+1)))
    have he : (∑ i ∈ range (n + 1), x ^ (i + 1) / ((k : ℝ) + i + 1) ^ 2) =
        x * (1 / ((k : ℝ) + 1) ^ 2 + ∑ i ∈ range n, x ^ (i + 1) / ((k : ℝ) + 1 + i + 1) ^ 2) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
      have hs : (∑ i ∈ range n, x ^ (i + 1 + 1) / ((k : ℝ) + (↑(i + 1) : ℝ) + 1) ^ 2) =
          ∑ i ∈ range n, x * (x ^ (i + 1) / ((k : ℝ) + 1 + i + 1) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ]
        push_cast
        ring
      rw [hs]
      simp only [Nat.cast_zero, zero_add, add_zero, pow_one]
      ring
    rw [he]
    simpa only [dilogPolynomial, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Int.cast_one] using h

/-- The small positive argument dilogarithm uses a geometric tail enclosure. -/
def gridDilogSmall (I : GridInterval) : GridInterval :=
  if I.geRat 0 && I.leRat (3 / 4) then
    dilogPolynomial I 0 240 + symmetricError (gridPow I 241 / (1 - I))
  else ⟨0, 0, false⟩

theorem gridDilogSmall_mem {I : GridInterval} {x : ℝ} (hx : x ∈ I) : Li 2 x ∈ gridDilogSmall I := by
  unfold gridDilogSmall
  split_ifs with h
  · rw [Bool.and_eq_true] at h
    have hx0 : 0 ≤ x := by simpa using Interval.le_of_geRat h.1 hx
    have hx1 : x < 1 := lt_of_le_of_lt (by simpa using Interval.le_of_leRat h.2 hx) (by norm_num)
    have hLi := Li_mem_partial 2 240 hx0 hx1
    have hp := dilogPolynomial_mem hx 0 240
    simp only [Nat.cast_zero, zero_add] at hp
    have he : x ^ 241 / ((240 + 1 : ℝ) ^ 2 * (1 - x)) ≤ x ^ 241 / (1 - x) := by
      gcongr
      linarith
    have hr : |Li 2 x - (∑ i ∈ range 240, x ^ (i + 1) / ((i : ℝ) + 1) ^ 2)| ≤ x ^ 241 / (1 - x) := by
      norm_num at hLi he ⊢
      apply abs_le.mpr
      constructor <;> linarith [hLi.1, hLi.2, show 0 ≤ x ^ 241 / (1 - x) by positivity]
    have hE := Interval.mem_div (gridPow_mem hx 241) (Interval.mem_sub Interval.mem_one hx)
    have h := Interval.mem_add hp (symmetricError_mem hE hr)
    convert h using 1
    ring
  · exact Interval.mem_of_ok_false rfl _

/-- The dilogarithm on `(0,1)`, with reflection for large arguments. -/
def gridDilog (I : GridInterval) : GridInterval :=
  if I.leRat (1/2) then gridDilogSmall I else
    gridPi.sq / 6 - gridLogFull I * gridLogFull (1-I) - gridDilogSmall (1-I)

theorem gridDilog_mem {I : GridInterval} {x : ℝ} (hx : x ∈ I) (hx0 : 0 < x) (hx1 : x < 1) :
    Li 2 x ∈ gridDilog I := by
  unfold gridDilog
  split_ifs
  · exact gridDilogSmall_mem hx
  · have hh := Interval.mem_sub Interval.mem_one hx
    have h := Interval.mem_sub (Interval.mem_sub (Interval.mem_div (Interval.mem_sq gridPi_mem) (Interval.mem_ofNat 6))
      (Interval.mem_mul (gridLogFull_mem hx hx0) (gridLogFull_mem hh (by linarith)))) (gridDilogSmall_mem hh)
    have he := Li₂_add_Li₂_one_sub hx0.le hx1.le
    change Li 2 x + Li 2 (1 - x) = Real.pi ^ 2 / 6 - Real.log x * Real.log (1 - x) at he
    rw [show Li 2 x = Real.pi ^ 2 / 6 - Real.log x * Real.log (1 - x) - Li 2 (1 - x) by linarith]
    exact h

/-- The negative-argument dilogarithm follows from the even-power series identity. -/
def gridDilogNeg (I : GridInterval) : GridInterval := gridDilog I.sq / 2 - gridDilog I

theorem gridDilogNeg_mem {I : GridInterval} {x : ℝ} (hx : x ∈ I) (hx0 : 0 < x) (hx1 : x < 1) :
    Li 2 (-x) ∈ gridDilogNeg I := by
  have h := Interval.mem_sub (Interval.mem_div (gridDilog_mem (Interval.mem_sq hx) (by positivity)
    (by nlinarith)) (Interval.mem_ofNat 2)) (gridDilog_mem hx hx0 hx1)
  have he := Li₂_add_Li₂_neg (show |x| ≤ 1 by rw [abs_of_pos hx0]; exact hx1.le)
  change Li 2 x + Li 2 (-x) = Li 2 (x ^ 2) / 2 at he
  rw [show Li 2 (-x) = Li 2 (x ^ 2) / 2 - Li 2 x by linarith]
  exact h

end QED.FourLoop.MuonTau
end

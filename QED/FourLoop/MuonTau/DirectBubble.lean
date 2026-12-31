module

public import QED.FourLoop.MuonTau.ExpGrid
public import QED.Chain.HeavyLeptonParam
public import QED.Frozen.ThreeLoop.PiHatTwo
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Direct interval evaluation of the one-loop vacuum polarization -/

@[expose] public section

open QED.Numerics Real Finset

namespace QED.FourLoop.MuonTau

/-- Powers in short blocks, so the kernel need not unfold a long chain of interval products. -/
def gridPow (I : GridInterval) (n : ℕ) : GridInterval :=
  (I.npow 16).npow (n / 16) * I.npow (n % 16)

theorem gridPow_mem {I : GridInterval} {x : ℝ} (h : x ∈ I) (n : ℕ) : x ^ n ∈ gridPow I n := by
  have he : (x ^ 16) ^ (n / 16) * x ^ (n % 16) = x ^ n := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [← he]
  exact Interval.mem_mul (Interval.mem_npow (Interval.mem_npow h 16) (n / 16)) (Interval.mem_npow h _)

/-- Exponential at an integer multiple of the outer step. -/
def gridExp (j : ℤ) : GridInterval :=
  if j < 0 then (gridPow expStep11 j.natAbs)⁻¹ else gridPow expStep11 j.natAbs

theorem gridExp_mem (j : ℤ) : Real.exp ((j : ℝ) / 11) ∈ gridExp j := by
  unfold gridExp
  split_ifs with hj
  · have he : (j : ℝ) / 11 = -((j.natAbs : ℝ) * (1 / 11)) := by
      have h : j = -(j.natAbs : ℤ) := by omega
      exact_mod_cast (show (j : ℝ) / 11 = -((j.natAbs : ℝ) * (1 / 11)) by
        rw [show (j : ℝ) = -(j.natAbs : ℝ) by exact_mod_cast h]; ring)
    rw [he, Real.exp_neg, Real.exp_nat_mul]
    exact Interval.mem_inv (gridPow_mem expStep11_mem _)
  · have he : (j : ℝ) / 11 = (j.natAbs : ℝ) * (1 / 11) := by
      have h : j = (j.natAbs : ℤ) := by omega
      rw [show (j : ℝ) = (j.natAbs : ℝ) by
        simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℝ)) h]
      ring
    rw [he, Real.exp_nat_mul]
    exact gridPow_mem expStep11_mem _

/-- Square root of a nonnegative real argument, rounded by integer square roots. -/
def gridSqrt (I : GridInterval) : GridInterval :=
  ⟨Int.ofNat (Nat.sqrt (I.lo.toNat * gridScale)),
    Int.ofNat (Nat.sqrt (I.hi.toNat * gridScale) + 1), I.ok⟩

theorem gridSqrt_mem {I : GridInterval} {x : ℝ} (hx : x ∈ I) (hx0 : 0 ≤ x) :
    Real.sqrt x ∈ gridSqrt I := by
  intro hok
  have hS : 0 < (gridScale : ℝ) := Interval.scale_pos
  have hh := hx hok
  have hlo : (I.lo.toNat : ℝ) / gridScale ≤ x := by
    rcases le_total 0 I.lo with h | h
    · have e : (I.lo.toNat : ℝ) = (I.lo : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℝ)) (Int.toNat_of_nonneg h)
      rw [e]
      exact hh.1
    · rw [Int.toNat_eq_zero.mpr h, Nat.cast_zero, zero_div]
      exact hx0
  have hhi0 : 0 ≤ I.hi := by
    have h := (le_div_iff₀ hS).1 (hx0.trans hh.2)
    exact_mod_cast (show 0 ≤ (I.hi : ℝ) by simpa using h)
  have hhi : x ≤ (I.hi.toNat : ℝ) / gridScale := by
    have e : (I.hi.toNat : ℝ) = (I.hi : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℝ)) (Int.toNat_of_nonneg hhi0)
    rw [e]
    exact hh.2
  have h1 : (Nat.sqrt (I.lo.toNat * gridScale) : ℝ) ^ 2 ≤ (I.lo.toNat : ℝ) * gridScale := by
    exact_mod_cast Nat.sqrt_le' (I.lo.toNat * gridScale)
  have h2 : (I.hi.toNat : ℝ) * gridScale ≤ ((Nat.sqrt (I.hi.toNat * gridScale) + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' (I.hi.toNat * gridScale)).le
  change ((Nat.sqrt (I.lo.toNat * gridScale) : ℕ) : ℝ) / gridScale ≤ Real.sqrt x ∧
    Real.sqrt x ≤ ((Nat.sqrt (I.hi.toNat * gridScale) + 1 : ℕ) : ℝ) / gridScale
  constructor
  · refine (Real.le_sqrt (by positivity) hx0).2 ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ (I.lo.toNat : ℝ) * gridScale := h1
      _ ≤ (x * (gridScale : ℝ)) * gridScale := mul_le_mul_of_nonneg_right ((div_le_iff₀ hS).1 hlo) hS.le
      _ = _ := by ring
  · refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc
      x * (gridScale : ℝ) ^ 2 = (x * (gridScale : ℝ)) * gridScale := by ring
      _ ≤ (I.hi.toNat : ℝ) * gridScale := mul_le_mul_of_nonneg_right ((le_div_iff₀ hS).1 hhi) hS.le
      _ ≤ _ := h2

/-- The tail of a logarithm series, starting at the indicated coefficient, evaluated by Horner's rule. -/
def logPolynomial (t : GridInterval) (k : ℕ) : ℕ → GridInterval
  | 0 => 0
  | n + 1 => t * (Interval.ofFrac 1 (k + 1) + logPolynomial t (k + 1) n)

theorem logPolynomial_mem {t : GridInterval} {x : ℝ} (hx : x ∈ t) (k n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ (i + 1) / ((k : ℝ) + i + 1)) ∈ logPolynomial t k n := by
  induction n generalizing k with
  | zero => simpa [logPolynomial] using (Interval.mem_zero (S := gridScale))
  | succ n ih =>
    have h := Interval.mem_mul hx (Interval.mem_add (Interval.mem_ofFrac (S := gridScale) 1 (k+1)) (ih (k+1)))
    have he : (∑ i ∈ range (n + 1), x ^ (i + 1) / ((k : ℝ) + i + 1)) =
        x * (1 / ((k : ℝ) + 1) + ∑ i ∈ range n, x ^ (i + 1) / ((k : ℝ) + 1 + i + 1)) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
      have hs : (∑ i ∈ range n, x ^ (i + 1 + 1) / ((k : ℝ) + (↑(i + 1) : ℝ) + 1)) =
          ∑ i ∈ range n, x * (x ^ (i + 1) / ((k : ℝ) + 1 + i + 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ]
        push_cast
        ring
      rw [hs]
      simp only [Nat.cast_zero, zero_add, add_zero, pow_one]
      ring
    rw [he]
    simpa only [logPolynomial, Nat.cast_add, Nat.cast_one, Int.cast_one] using h

/-- A symmetric interval with radius the upper bound of a nonnegative error interval. -/
def symmetricError (I : GridInterval) : GridInterval := ⟨-I.hi, I.hi, I.ok⟩

theorem symmetricError_mem {I : GridInterval} {e x : ℝ} (he : e ∈ I) (hx : |x| ≤ e) :
    x ∈ symmetricError I := by
  intro hok
  have hu := (he hok).2
  change ((-I.hi : ℤ) : ℝ) / gridScale ≤ x ∧ x ≤ (I.hi : ℝ) / gridScale
  rw [Int.cast_neg, neg_div]
  have h := abs_le.mp hx
  exact ⟨by linarith [h.1], h.2.trans hu⟩

/-- Logarithm of a positive argument when `1 - 1/x` is enclosed in `[0,3/4]`. -/
def gridLogSmall (I : GridInterval) : GridInterval :=
  let t := 1 - I⁻¹
  if t.geRat 0 && t.leRat (3/4) then
    logPolynomial t 0 160 + symmetricError (gridPow t 161 / (1 - t))
  else ⟨0, 0, false⟩

theorem gridLogSmall_mem {I : GridInterval} {x : ℝ} (hx : x ∈ I) (_hx0 : 0 < x) :
    Real.log x ∈ gridLogSmall I := by
  unfold gridLogSmall
  dsimp only
  split_ifs with h
  · rw [Bool.and_eq_true] at h
    let v := 1 - x⁻¹
    have hv : v ∈ 1 - I⁻¹ := Interval.mem_sub Interval.mem_one (Interval.mem_inv hx)
    have hv0 : 0 ≤ v := by simpa using Interval.le_of_geRat h.1 hv
    have hv1 : v < 1 := lt_of_le_of_lt (by simpa using Interval.le_of_leRat h.2 hv) (by norm_num)
    have hlog := Real.abs_log_sub_add_sum_range_le (x := v) (by rwa [abs_of_nonneg hv0]) 160
    rw [abs_of_nonneg hv0, show 1 - v = x⁻¹ by unfold v; ring, Real.log_inv] at hlog
    have ht := logPolynomial_mem hv 0 160
    simp only [Nat.cast_zero, zero_add] at ht
    have herr := Interval.mem_div (gridPow_mem hv 161) (Interval.mem_sub Interval.mem_one hv)
    have hrem : |Real.log x - (∑ i ∈ range 160, v ^ (i + 1) / ((i : ℝ) + 1))| ≤ v ^ 161 / (1 - v) := by
      rw [show 1 - v = x⁻¹ by unfold v; ring]
      simpa [← sub_eq_add_neg, abs_sub_comm] using hlog
    have h := Interval.mem_add ht (symmetricError_mem herr hrem)
    convert h using 1
    ring
  · exact Interval.mem_of_ok_false rfl _

/-- Logarithm with a nonnegative binary normalization exponent. -/
def gridLog (I : GridInterval) : GridInterval :=
  let k := Nat.log2 (I.lo.toNat / gridScale)
  gridLogSmall (I / gridPow 2 k) + (k : GridInterval) * gridLogSmall 2

theorem gridLog_mem {I : GridInterval} {x : ℝ} (hx : x ∈ I) (hx0 : 0 < x) :
    Real.log x ∈ gridLog I := by
  unfold gridLog
  let k := Nat.log2 (I.lo.toNat / gridScale)
  have hp : (2 : ℝ) ^ k ∈ gridPow 2 k := gridPow_mem (Interval.mem_ofNat 2) k
  have h := Interval.mem_add (gridLogSmall_mem (Interval.mem_div hx hp) (by positivity))
     (Interval.mem_mul (Interval.mem_natCast (S := gridScale) k)
       (gridLogSmall_mem (Interval.mem_ofNat 2) (by norm_num)))
  rw [Real.log_div hx0.ne' (by positivity), Real.log_pow] at h
  convert h using 1
  ring

/-- The closed one-loop formula evaluated with outward-rounded interval operations. -/
def directBubble (U : GridInterval) : GridInterval :=
  let B := gridSqrt (1 + 4 / U)
  let p := (B - 1) / 2
  (-(5 / 3 : GridInterval) + 4 / U + (1 - 2 / U) * B * gridLog (1 + p⁻¹)) / 3

theorem directBubble_mem {U : GridInterval} {u : ℝ} (hu : u ∈ U) (hu0 : 0 < u) :
    QED.ThreeLoop.piHatTwo u ∈ directBubble U := by
  let B := Real.sqrt (1 + 4 / u)
  let p := (B - 1) / 2
  have hB2 : B ^ 2 = 1 + 4 / u := Real.sq_sqrt (by positivity)
  have hB : 1 < B := by
    dsimp [B]
    apply (Real.lt_sqrt (by norm_num)).2
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) hu0]
  have hp : 0 < p := by dsimp [p]; linarith
  have hmul : p * (1 + p) = 1 / u := by
    dsimp [p]
    linear_combination (1 / 4) * hB2
  have hu' : 1 / (p * (1 + p)) = u := by rw [hmul]; field_simp
  change QED.Chain.piHat u ∈ _
  rw [← hu', QED.Chain.HeavyLepton.piHat_inv_mul_one_add hp, QED.Chain.HeavyLepton.piHatP]
  rw [mul_assoc 4 p, mul_assoc 2 p, hmul]
  have hlog : Real.log (1 + p) - Real.log p = Real.log (1 + p⁻¹) := by
    rw [← Real.log_div (by positivity) hp.ne']
    congr 1
    field_simp
    ring
  rw [hlog]
  have hBp : 2 * p + 1 = B := by dsimp [p]; ring
  rw [hBp]
  have hBmem : B ∈ gridSqrt (1 + 4 / U) := gridSqrt_mem (by interval_mem) (by positivity)
  have hpmem : p ∈ (gridSqrt (1 + 4 / U) - 1) / 2 := by unfold p; interval_mem
  have hLog : Real.log (1 + p⁻¹) ∈ gridLog (1 + ((gridSqrt (1 + 4 / U) - 1) / 2)⁻¹) :=
    gridLog_mem (by interval_mem) (by positivity)
  have hres : (-(5 / 3 : ℝ) + 4 / u + (1 - 2 / u) * B * Real.log (1 + p⁻¹)) / 3 ∈
      directBubble U := by
    have h5 : (5 : ℝ) ∈ (5 : GridInterval) := Interval.mem_ofNat 5
    have h3 : (3 : ℝ) ∈ (3 : GridInterval) := Interval.mem_ofNat 3
    have h2 : (2 : ℝ) ∈ (2 : GridInterval) := Interval.mem_ofNat 2
    have h4 : (4 : ℝ) ∈ (4 : GridInterval) := Interval.mem_ofNat 4
    exact Interval.mem_div (Interval.mem_add
      (Interval.mem_add (Interval.mem_neg (Interval.mem_div h5 h3)) (Interval.mem_div h4 hu))
      (Interval.mem_mul (Interval.mem_mul (Interval.mem_sub Interval.mem_one (Interval.mem_div h2 hu)) hBmem) hLog)) h3
  convert hres using 1
  ring

end QED.FourLoop.MuonTau
end

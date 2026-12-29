/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Main
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp

/-!
# An identity of rational functions from one congruence of integers

`Pol2` are the polynomials in `x` and `y` with integer coefficients. The numerators `N l` have the
denominators `∏ i, F i ^ k l i`. If `∑ l, c l N l / ∏ i, F i ^ k l i` vanishes at the point
`x = 2 ^ w`, `y = 2 ^ (w s)` modulo `2 ^ K - 1`, where the inverses of the values of `F i` are
known, and if the coefficients and degrees are small enough, then the sum is zero as a rational
function.

* `Bd f B s t`: the coefficients of `f` are at most `B`, the degrees below `s` and `t`;
* `Fac u q a b`: multiplication by `u` enlarges these numbers by at most `q` (factor), `a`, `b`;
* `eq_zero_of_dvd`: a polynomial with small coefficients is zero if its value at the point is
  zero modulo `2 ^ K - 1`;
* `sum_eq_zero`: the identity between polynomials, after multiplication by the denominators;
* `sum_div_eq_zero`: the identity between values in a field, where no `F i` vanishes.
-/

@[expose] public section

namespace QED.Algebra.RatCert

open Finset Polynomial
open QED.Algebra.RowCert (Pol2 co ev Poly co_add co_zero ev_px ev_py px py co_intCast_mul co_px_mul
  co_py_mul)

/-! ### Bounds -/

/-- The coefficients are at most `B` in absolute value; the degree in `x` is below `s`, the degree
in `y` is below `t`. -/
structure Bd (f : Pol2) (B s t : ℕ) : Prop where
  abs : ∀ i j, |co f i j| ≤ B
  degx : ∀ i j, s ≤ i → co f i j = 0
  degy : ∀ i j, t ≤ j → co f i j = 0

/-- The zero polynomial satisfies every bound. -/
theorem Bd.zero (B s t : ℕ) : Bd 0 B s t :=
  ⟨fun i j => by simp [co_zero], fun i j _ => co_zero i j, fun i j _ => co_zero i j⟩

/-- A sum of polynomials with the coefficient bounds `B` and `B'` and the same degree bounds has the
coefficient bound `B + B'`. -/
theorem Bd.add {f g : Pol2} {B B' s t : ℕ} (h : Bd f B s t) (h' : Bd g B' s t) :
    Bd (f + g) (B + B') s t where
  abs i j := by
    rw [co_add, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h.abs i j) (h'.abs i j))
  degx i j hi := by rw [co_add, h.degx i j hi, h'.degx i j hi, add_zero]
  degy i j hj := by rw [co_add, h.degy i j hj, h'.degy i j hj, add_zero]

/-- Each of the three bounds can be enlarged. -/
theorem Bd.mono {f : Pol2} {B B' s s' t t' : ℕ} (h : Bd f B s t) (hB : B ≤ B') (hs : s ≤ s')
    (ht : t ≤ t') : Bd f B' s' t' :=
  ⟨fun i j => (h.abs i j).trans (by exact_mod_cast hB), fun i j hi => h.degx i j (hs.trans hi),
    fun i j hj => h.degy i j (ht.trans hj)⟩

/-- A finite sum of polynomials with the same degree bounds has as coefficient bound the sum of the
bounds of its terms. -/
theorem Bd.sum {τ : Type*} (S : Finset τ) {f : τ → Pol2} {B : τ → ℕ} {s t : ℕ}
    (h : ∀ l ∈ S, Bd (f l) (B l) s t) : Bd (∑ l ∈ S, f l) (∑ l ∈ S, B l) s t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Bd.zero 0 s t
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a S)).add (ih fun l hl => h l (mem_insert_of_mem hl))

/-- Multiplication by `u` enlarges the coefficients by a factor of at most `q`, the degree in `x`
by at most `a`, and the degree in `y` by at most `b`. -/
def Fac (u : Pol2) (q a b : ℕ) : Prop :=
  ∀ ⦃f : Pol2⦄ ⦃B s t : ℕ⦄, Bd f B s t → Bd (u * f) (q * B) (s + a) (t + b)

namespace Fac

variable {u v : Pol2} {q q' a a' b b' : ℕ}

/-- Each of the three numbers of a factor can be enlarged. -/
theorem mono (h : Fac u q a b) (hq : q ≤ q') (ha : a ≤ a') (hb : b ≤ b') : Fac u q' a' b' :=
  fun _ _ _ _ hf => (h hf).mono (Nat.mul_le_mul_right _ hq) (by omega) (by omega)

/-- Multiplication by `1` enlarges nothing. -/
theorem one : Fac 1 1 0 0 := fun f B s t hf => by simpa using hf

/-- The polynomial `0` has the factor `0`, with any degrees. -/
theorem zero (a b : ℕ) : Fac 0 0 a b := fun f B s t _ => by simpa using Bd.zero (0 * B) _ _

/-- For a product of polynomials the factors multiply and the degrees add. -/
theorem mul (h : Fac u q a b) (h' : Fac v q' a' b') : Fac (u * v) (q * q') (a + a') (b + b') :=
  fun f B s t hf => by
    rw [mul_assoc, mul_assoc]
    exact (h (h' hf)).mono le_rfl (by omega) (by omega)

/-- For a sum of polynomials with the same degrees the factors add. -/
theorem add (h : Fac u q a b) (h' : Fac v q' a b) : Fac (u + v) (q + q') a b :=
  fun f B s t hf => by
    rw [add_mul, add_mul]
    exact (h hf).add (h' hf)

/-- The power `u ^ n` has the `n`-th power of the factor of `u` and `n` times its degrees. -/
theorem pow (h : Fac u q a b) (n : ℕ) : Fac (u ^ n) (q ^ n) (n * a) (n * b) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ', pow_succ', Nat.succ_mul, Nat.succ_mul, Nat.add_comm _ a, Nat.add_comm _ b]
    exact h.mul ih

/-- For a finite product of polynomials the factors multiply and the degrees add. -/
theorem prod {ι : Type*} (S : Finset ι) {u : ι → Pol2} {q a b : ι → ℕ}
    (h : ∀ i ∈ S, Fac (u i) (q i) (a i) (b i)) :
    Fac (∏ i ∈ S, u i) (∏ i ∈ S, q i) (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one
  | insert c S hc ih =>
    rw [prod_insert hc, prod_insert hc, sum_insert hc, sum_insert hc]
    exact (h c (mem_insert_self c S)).mul (ih fun l hl => h l (mem_insert_of_mem hl))

/-- An integer constant `n` has the factor `|n|` and the degrees `0`. -/
theorem intCast (n : ℤ) : Fac (n : Pol2) n.natAbs 0 0 := fun f B s t hf => by
  refine ⟨fun i j => ?_, fun i j hi => ?_, fun i j hj => ?_⟩
  · rw [co_intCast_mul, abs_mul, Nat.cast_mul, Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (hf.abs i j) (abs_nonneg n)
  · rw [co_intCast_mul, hf.degx i j hi, mul_zero]
  · rw [co_intCast_mul, hf.degy i j hj, mul_zero]

/-- Multiplication by `x` keeps the coefficient bound and raises the degree in `x` by `1`. -/
theorem px : Fac RowCert.px 1 1 0 := fun f B s t hf => by
  refine ⟨fun i j => ?_, fun i j hi => ?_, fun i j hj => ?_⟩ <;> rw [co_px_mul] <;> split_ifs
  · simp
  · simpa using hf.abs (i - 1) j
  · rfl
  · exact hf.degx _ j (by omega)
  · rfl
  · exact hf.degy _ j hj

/-- Multiplication by `y` keeps the coefficient bound and raises the degree in `y` by `1`. -/
theorem py : Fac RowCert.py 1 0 1 := fun f B s t hf => by
  refine ⟨fun i j => ?_, fun i j hi => ?_, fun i j hj => ?_⟩ <;> rw [co_py_mul] <;> split_ifs
  · simp
  · simpa using hf.abs i (j - 1)
  · rfl
  · exact hf.degx i _ hi
  · rfl
  · exact hf.degy i _ (by omega)

end Fac

/-! ### Polynomials as lists of terms -/

/-- The polynomial of a list of terms. -/
noncomputable def polOf (p : Poly) : Pol2 :=
  (p.map fun u => ((u.2.2 : ℤ) : Pol2) * (px ^ u.1 * py ^ u.2.1)).sum

/-- The value of `polOf p` at a point is the value of the list of terms `p` there. -/
theorem ev_polOf {K : Type*} [CommRing K] (x y : K) (p : Poly) :
    ev x y (polOf p) = Poly.eval x y p := by
  rw [polOf, map_list_sum, Poly.eval, List.map_map]
  exact congrArg _ (List.map_congr_left fun u _ => by simp)

/-- The sum of the absolute values of the coefficients. -/
def nrm (p : Poly) : ℕ := (p.map fun u => u.2.2.natAbs).sum

/-- The polynomial of a list of terms with degrees at most `a` in `x` and `b` in `y` has the factor
`nrm p` and these degrees. -/
theorem Fac.polOf {a b : ℕ} : ∀ p : Poly, (∀ u ∈ p, u.1 ≤ a ∧ u.2.1 ≤ b) →
    Fac (polOf p) (nrm p) a b
  | [], _ => by simpa [RatCert.polOf, nrm] using Fac.zero a b
  | u :: p, h => by
    have h1 := h u List.mem_cons_self
    have h2 := ((Fac.intCast u.2.2).mul ((Fac.px.pow u.1).mul (Fac.py.pow u.2.1))).mono
      (q' := u.2.2.natAbs) (a' := a) (b' := b) (by simp) (by omega) (by omega)
    simpa [RatCert.polOf, nrm] using h2.add
      (Fac.polOf p fun v hv => h v (List.mem_cons_of_mem _ hv))

/-! ### Digits -/

/-- A number with small digits for the base `b` is small, and is zero only if all digits are. -/
theorem digits {b : ℤ} (hb : 0 < b) (a : ℕ → ℤ) : ∀ n : ℕ, (∀ i < n, 2 * |a i| ≤ b - 1) →
    2 * |∑ i ∈ range n, a i * b ^ i| ≤ b ^ n - 1 ∧
      (∑ i ∈ range n, a i * b ^ i = 0 → ∀ i < n, a i = 0)
  | 0, _ => by simp
  | n + 1, h => by
    obtain ⟨h1, h2⟩ := digits hb a n fun i hi => h i (by omega)
    have hp : (0 : ℤ) < b ^ n := pow_pos hb n
    have h3 : |a n * b ^ n| = |a n| * b ^ n := by rw [abs_mul, abs_of_pos hp]
    have h4 := h n (Nat.lt_succ_self n)
    rw [sum_range_succ]
    refine ⟨?_, fun h0 i hi => ?_⟩
    · have h5 := abs_add_le (∑ i ∈ range n, a i * b ^ i) (a n * b ^ n)
      have h6 := mul_le_mul_of_nonneg_right h4 hp.le
      rw [pow_succ]
      nlinarith
    · have h5 : a n = 0 := by
        by_contra h6
        have h7 : ∑ i ∈ range n, a i * b ^ i = -(a n * b ^ n) := by linarith
        rw [h7, abs_neg, h3] at h1
        have h8 : 1 ≤ |a n| := Int.one_le_abs h6
        nlinarith
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 (by rw [h5] at h0; simpa using h0) i hi
      · exact h5

/-- The value at a point as a double sum. -/
theorem ev_eq_sum {K : Type*} [CommRing K] (x y : K) {f : Pol2} {B s t : ℕ} (h : Bd f B s t) :
    ev x y f = ∑ j ∈ range t, (∑ i ∈ range s, (co f i j : K) * x ^ i) * y ^ j := by
  have h1 : f = ∑ j ∈ range t, monomial j (∑ i ∈ range s, monomial i (co f i j)) := by
    ext j i
    rw [finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial]
    by_cases hj : j < t
    · rw [sum_eq_single j (fun k _ hk => by simp [hk]) (fun hk => absurd (mem_range.2 hj) hk),
        ite_eq_left rfl, finsetSum_coeff]
      simp only [coeff_monomial]
      by_cases hi : i < s
      · rw [sum_eq_single i (fun k _ hk => by simp [hk]) (fun hk => absurd (mem_range.2 hi) hk),
          ite_eq_left rfl]
        rfl
      · rw [sum_eq_zero fun k hk => ite_eq_right fun e : k = i => hi (e ▸ mem_range.1 hk)]
        exact h.degx i j (not_lt.1 hi)
    · rw [sum_eq_zero fun k hk => ?_]
      · exact h.degy i j (not_lt.1 hj)
      · rw [ite_eq_right fun e : k = j => hj (e ▸ mem_range.1 hk), coeff_zero]
  conv_lhs => rw [h1]
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [RowCert.ev_monomial, eval₂_finsetSum]
  simp [eval₂_monomial]

/-- The modulus. -/
def modulus (K : ℕ) : ℤ := 2 ^ K - 1

/-- **A polynomial with small coefficients is zero if its value at the point is zero** modulo
`2 ^ K - 1`. -/
theorem eq_zero_of_dvd {f : Pol2} {B w s t K : ℕ} (h : Bd f B s t) (hB : 2 * B < 2 ^ w)
    (hK : w * s * t ≤ K) (h0 : modulus K ∣ ev ((2 : ℤ) ^ w) (2 ^ (w * s)) f) : f = 0 := by
  have hB' : 2 * (B : ℤ) ≤ 2 ^ w - 1 := by
    have : 2 * (B : ℤ) < 2 ^ w := by exact_mod_cast hB
    omega
  have h1 (j : ℕ) := digits (b := 2 ^ w) (by positivity) (fun i => co f i j) s
    fun i _ => by have := h.abs i j; omega
  have h2 := digits (b := 2 ^ (w * s)) (by positivity)
    (fun j => ∑ i ∈ range s, co f i j * (2 ^ w) ^ i) t fun j _ => by
      rw [pow_mul]; exact (h1 j).1
  have h3 := ev_eq_sum ((2 : ℤ) ^ w) (2 ^ (w * s)) h
  simp only [Int.cast_id] at h3
  rw [← h3, ← pow_mul] at h2
  have h4 : ev ((2 : ℤ) ^ w) (2 ^ (w * s)) f = 0 := by
    have h5 : (2 : ℤ) ^ (w * s * t) ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK
    have h6 : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    by_contra h7
    have h8 := Int.le_of_dvd (abs_pos.2 h7) ((dvd_abs _ _).2 h0)
    have h9 := abs_pos.2 h7
    have h10 := h2.1
    rw [modulus] at h8
    omega
  have h7 := h2.2 h4
  refine Polynomial.ext fun j => Polynomial.ext fun i => ?_
  change co f i j = _
  rw [coeff_zero, coeff_zero]
  by_cases hj : j < t
  · by_cases hi : i < s
    · exact (h1 j).2 (h7 j hj) i hi
    · exact h.degx i j (not_lt.1 hi)
  · exact h.degy i j (not_lt.1 hj)

/-! ### The theorem -/

/-- The conditions on the numbers of one table: factors `F i` with inverses `I i` modulo
`2 ^ K - 1` and largest powers `m i`, numerators below the bound `h` with degrees below `sN`, `tN`,
coefficients with degrees at most `a`, `b`, and at most the sum `C` of the norms in one relation. -/
structure Fits {ι : Type*} [Fintype ι] (F : ι → Pol2) (I : ι → ℤ) (m q ax ay : ι → ℕ)
    (w s t K h sN tN C a b : ℕ) : Prop where
  fac : ∀ i, Fac (F i) (q i) (ax i) (ay i)
  one_le : ∀ i, 1 ≤ q i
  inv : ∀ i, modulus K ∣ ev ((2 : ℤ) ^ w) (2 ^ (w * s)) (F i) * I i - 1
  size : 2 * (C * (∏ i, q i ^ m i) * h) < 2 ^ w
  degx : a + sN + ∑ i, m i * ax i ≤ s
  degy : b + tN + ∑ i, m i * ay i ≤ t
  box : w * s * t ≤ K
  one_lt : 1 < K

variable {ι τ : Type*} [Fintype ι] {F : ι → Pol2} {I : ι → ℤ} {m q ax ay : ι → ℕ}
  {w s t K h sN tN C a b : ℕ}

/-- No factor is the zero polynomial. -/
theorem Fits.ne_zero (H : Fits F I m q ax ay w s t K h sN tN C a b) (i : ι) : F i ≠ 0 := by
  intro h0
  have h1 := H.inv i
  rw [h0, map_zero, zero_mul, zero_sub, dvd_neg] at h1
  have h2 := Int.le_of_dvd one_pos h1
  have h3 : (2 : ℤ) ^ 2 ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) H.one_lt
  rw [modulus] at h2
  omega

/-- **The identity of polynomials.** -/
theorem Fits.sum_eq_zero (H : Fits F I m q ax ay w s t K h sN tN C a b) (S : Finset τ)
    {c N : τ → Pol2} {k : τ → ι → ℕ} {n : τ → ℕ} (hk : ∀ l ∈ S, ∀ i, k l i ≤ m i)
    (hc : ∀ l ∈ S, Fac (c l) (n l) a b) (hn : ∑ l ∈ S, n l ≤ C) (hN : ∀ l ∈ S, Bd (N l) h sN tN)
    (h0 : modulus K ∣ ∑ l ∈ S, ev ((2 : ℤ) ^ w) (2 ^ (w * s)) (c l) *
      (ev ((2 : ℤ) ^ w) (2 ^ (w * s)) (N l) * ∏ i, I i ^ k l i)) :
    ∑ l ∈ S, c l * ((∏ i, F i ^ (m i - k l i)) * N l) = 0 := by
  set v := ev ((2 : ℤ) ^ w) (2 ^ (w * s)) with hv
  refine eq_zero_of_dvd (B := (∑ l ∈ S, n l) * ((∏ i, q i ^ m i) * h)) (w := w) (s := s) (t := t)
    (K := K) ?_ ?_ H.box ?_
  · rw [sum_mul]
    refine Bd.sum S fun l hl => ?_
    have h1 : Fac (∏ i, F i ^ (m i - k l i)) (∏ i, q i ^ m i) (∑ i, m i * ax i)
        (∑ i, m i * ay i) := by
      refine (Fac.prod univ fun i _ => (H.fac i).pow (m i - k l i)).mono ?_ ?_ ?_
      · exact prod_le_prod fun i _ => Nat.pow_le_pow_right (H.one_le i) (Nat.sub_le _ _)
      · exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      · exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 := H.degx
    have h3 := H.degy
    exact (hc l hl (h1 (hN l hl))).mono le_rfl (by omega) (by omega)
  · refine lt_of_le_of_lt ?_ H.size
    rw [mul_assoc C]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)
  · -- modulo `2 ^ K - 1` the inverses may be used
    have hF (i) : v (F i) * I i ≡ 1 [ZMOD modulus K] := (Int.modEq_iff_dvd.2 (by
      have := H.inv i
      rw [← dvd_neg]
      simpa using this))
    have h1 (l) (hl : l ∈ S) : v (c l * ((∏ i, F i ^ (m i - k l i)) * N l)) ≡
        (∏ i, v (F i) ^ m i) * (v (c l) * (v (N l) * ∏ i, I i ^ k l i)) [ZMOD modulus K] := by
      have h2 : ∏ i, v (F i) ^ m i * I i ^ k l i ≡ ∏ i, v (F i) ^ (m i - k l i)
          [ZMOD modulus K] := by
        refine Int.ModEq.prod fun i _ => ?_
        have h3 : v (F i) ^ m i * I i ^ k l i =
            v (F i) ^ (m i - k l i) * (v (F i) * I i) ^ k l i := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hk l hl i)]
        rw [h3]
        simpa using ((hF i).pow (k l i)).mul_left (v (F i) ^ (m i - k l i))
      rw [map_mul, map_mul, map_prod]
      simp only [map_pow]
      rw [prod_mul_distrib] at h2
      have h4 := (h2.symm.mul_left (v (c l))).mul_right (v (N l))
      refine Int.ModEq.trans (show _ = _ from congrArg (· % modulus K) (by ring))
        (h4.trans (show _ = _ from congrArg (· % modulus K) (by ring)))
    rw [map_sum]
    have h2 := Int.ModEq.sum fun l hl => h1 l hl
    rw [← mul_sum] at h2
    exact Int.modEq_zero_iff_dvd.1 (h2.trans (Int.modEq_zero_iff_dvd.2 (h0.mul_left _)))

/-- **The identity of values**: at each point where no factor vanishes. -/
theorem Fits.sum_div_eq_zero (H : Fits F I m q ax ay w s t K h sN tN C a b) (S : Finset τ)
    {c N : τ → Pol2} {k : τ → ι → ℕ} {n : τ → ℕ} (hk : ∀ l ∈ S, ∀ i, k l i ≤ m i)
    (hc : ∀ l ∈ S, Fac (c l) (n l) a b) (hn : ∑ l ∈ S, n l ≤ C) (hN : ∀ l ∈ S, Bd (N l) h sN tN)
    (h0 : modulus K ∣ ∑ l ∈ S, ev ((2 : ℤ) ^ w) (2 ^ (w * s)) (c l) *
      (ev ((2 : ℤ) ^ w) (2 ^ (w * s)) (N l) * ∏ i, I i ^ k l i))
    {R : Type*} [Field R] {x y : R} (hF : ∀ i, ev x y (F i) ≠ 0) :
    ∑ l ∈ S, ev x y (c l) * (ev x y (N l) / ∏ i, ev x y (F i) ^ k l i) = 0 := by
  have h1 := congrArg (ev x y) (H.sum_eq_zero S hk hc hn hN h0)
  rw [map_sum, map_zero] at h1
  have h2 : ∏ i, ev x y (F i) ^ m i ≠ 0 := prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hF i)
  refine (mul_eq_zero.1 ?_).resolve_left h2
  rw [mul_sum, ← h1]
  refine sum_congr rfl fun l hl => ?_
  have h3 : ∏ i, ev x y (F i) ^ k l i ≠ 0 := prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hF i)
  have h4 : ∏ i, ev x y (F i) ^ m i =
      (∏ i, ev x y (F i) ^ (m i - k l i)) * ∏ i, ev x y (F i) ^ k l i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [← pow_add, Nat.sub_add_cancel (hk l hl i)]
  rw [h4, map_mul, map_mul, map_prod]
  simp only [map_pow]
  field_simp

end QED.Algebra.RatCert

end

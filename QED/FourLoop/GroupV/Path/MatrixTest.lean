/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FactorTables
public import QED.Algebra.RatCert.LimitRow
public import QED.Algebra.RatCert.NumberLanes
import all QED.Algebra.RatCert.StoredBlock

/-!
# A system between stored rows, tested at one point

The rows `R j`, `j < N`, and `R (N + i)` have polynomials in `z` as entries, the numerators of the
limits of the products with the change of columns. The row `Q i` has the coefficients `M i j`, and
one more entry, the factor `c i`. The test of this file gives

`c i * R (N + i) k = ∑ j, M i j * R j k`

for a group of columns `k = a, …, a + g - 1`. All these columns stand in one polynomial, the column
`a + k` times `z ^ (s k)`, and `s` is larger than the degrees of the products. Both sides are
compared at `z = 2 ^ v`. The absolute values of the coefficients of the difference have a sum below
`2 ^ v`, therefore the equality of the two numbers is the equality of the polynomials.

* `eq_of_eval_two_pow`: a polynomial with small coefficients is zero if its value at `2 ^ v` is.
* `firstEntry`, `groupSum_eq`: the entries of a group of columns stand together and are found by
  bisection, because the columns of a row increase.
* `checkShape`, `checkCoefficientShape`: the bounds, once for all groups.
* `checkSystem`, `system_of_checks`: the test and what it gives.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Polynomial

private theorem bitField_div (u o n : ℕ) : bitField u o n = u / 2 ^ o % 2 ^ n :=
  congrArg (· % 2 ^ n) (Nat.shiftRight_eq_div_pow u o)

/-- `nz` digits of `w` bits, spread to digits of `v` bits. -/
theorem spread_eq_sum {w v L nz x : ℕ} (hwv : w ≤ v) (hL : nz ≤ 2 ^ L) :
    spread w v L (bitField x 0 (w * nz)) =
      ∑ b ∈ Finset.range nz, bitField x (w * b) w * 2 ^ (v * b) := by
  have h0 : bitField x 0 (w * nz) = x % 2 ^ (w * nz) := by
    rw [bitField_div, pow_zero, Nat.div_one]
  have h1 : x % 2 ^ (w * nz) < 2 ^ (w * nz) := Nat.mod_lt _ (by positivity)
  rw [h0, spread_eq hwv (h1.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left w hL))),
    packDigits, ← Finset.sum_subset (Finset.range_mono hL)]
  · refine Finset.sum_congr rfl fun b hb => ?_
    congr 1
    have hb := Finset.mem_range.1 hb
    have h2 : w * nz = w * b + w * (nz - b) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hb.le]
    rw [readDigit, bitField_div, h2, pow_add, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_mul_of_pos_right w (by omega)))
  · intro b _ hb
    rw [readDigit_zero h1 (by simpa using hb), zero_mul]

/-- The value of the entry `p` at `2 ^ v`, up to the offset `limitOffset`. -/
noncomputable def LimitRow.packed (r : LimitRow) (v L p : ℕ) : ℕ :=
  evalFirst (r.width p) fun w => spread w v L (bitField r.x (r.start p) (Nat.mul w (r.places p)))

/-- The offset of an entry at `2 ^ v`. -/
noncomputable def limitOffset (w nz v : ℕ) : ℕ :=
  Nat.mul (twoPow (Nat.pred w)) (Nat.div (Nat.pred (twoPow (Nat.mul v nz))) (Nat.pred (twoPow v)))

/-- The offset of the entry `p` at `2 ^ v`. -/
noncomputable def LimitRow.offset (r : LimitRow) (v p : ℕ) : ℕ :=
  limitOffset (r.width p) (r.places p) v

/-- The value of an entry at `2 ^ v` is the packed number minus the offset. -/
theorem LimitRow.eval_entry (r : LimitRow) {v L : ℕ} (p : ℕ) (hv : 0 < v) (hwv : r.width p ≤ v)
    (hL : r.places p ≤ 2 ^ L) : (r.entry p).eval (2 ^ v : ℤ) =
      (r.packed v L p : ℤ) - r.offset v p := by
  have h0 : r.packed v L p = spread (r.width p) v L
      (bitField r.x (r.start p) (r.width p * r.places p)) := by
    rw [LimitRow.packed]
    cases r.width p <;> rfl
  have h1 : r.packed v L p = ∑ b ∈ Finset.range (r.places p),
      bitField r.x (r.start p + r.width p * b) (r.width p) * 2 ^ (v * b) := by
    have h2 := spread_eq_sum (x := bitField r.x (r.start p) (r.width p * r.places p)) hwv hL
    rw [bitField_bitField _ _ _ _ _ (by omega), add_zero] at h2
    rw [h0, h2]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [bitField_bitField]
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (Finset.mem_range.1 hb)
  have h4 : r.offset v p =
      2 ^ (r.width p - 1) * ∑ b ∈ Finset.range (r.places p), (2 ^ v) ^ b := by
    rw [Nat.geomSum_eq (Nat.pow_le_pow_right two_pos hv), ← pow_mul]
    rfl
  rw [LimitRow.entry, eval_finsetSum, h1, h4, Finset.mul_sum]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, sub_mul, pow_mul]

end QED.Algebra.RatCert.Replay

namespace QED.FourLoop.GroupV.Path

open Polynomial QED.FourLoop.Passage.Leg QED.Algebra.RatCert.Replay

/-- The absolute values of the coefficients of `p` have at most the sum `b`: they are bounded by the
coefficients of a polynomial with the value at most `b` at one. -/
def Size (p : ℤ[X]) (b : ℕ) : Prop :=
  ∃ P : ℕ[X], (∀ i, (p.coeff i).natAbs ≤ P.coeff i) ∧ P.eval 1 ≤ b

/-- A larger bound is a bound. -/
theorem Size.mono {p : ℤ[X]} {a b : ℕ} (h : Size p a) (hab : a ≤ b) : Size p b :=
  let ⟨P, h1, h2⟩ := h
  ⟨P, h1, h2.trans hab⟩

/-- The size of a constant. -/
theorem size_C (c : ℤ) : Size (C c) c.natAbs :=
  ⟨C c.natAbs, fun i => by rw [coeff_C, coeff_C]; split_ifs <;> simp, by simp⟩

/-- The size of the variable is one. -/
theorem size_X : Size X 1 :=
  ⟨X, fun i => by rw [coeff_X, coeff_X]; split_ifs <;> simp, by simp⟩

/-- The size of a sum. -/
theorem Size.add {p q : ℤ[X]} {a b : ℕ} (hp : Size p a) (hq : Size q b) : Size (p + q) (a + b) := by
  obtain ⟨P, h1, h2⟩ := hp
  obtain ⟨Q, h3, h4⟩ := hq
  refine ⟨P + Q, fun i => ?_, by rw [eval_add]; exact Nat.add_le_add h2 h4⟩
  rw [coeff_add, coeff_add]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h1 i) (h3 i))

/-- The size of the negative. -/
theorem Size.neg {p : ℤ[X]} {a : ℕ} (hp : Size p a) : Size (-p) a :=
  let ⟨P, h1, h2⟩ := hp
  ⟨P, fun i => by rw [coeff_neg, Int.natAbs_neg]; exact h1 i, h2⟩

/-- The size of a product. -/
theorem Size.mul {p q : ℤ[X]} {a b : ℕ} (hp : Size p a) (hq : Size q b) : Size (p * q) (a * b) := by
  obtain ⟨P, h1, h2⟩ := hp
  obtain ⟨Q, h3, h4⟩ := hq
  refine ⟨P * Q, fun i => ?_, by rw [eval_mul]; exact Nat.mul_le_mul h2 h4⟩
  rw [coeff_mul, coeff_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (h1 _) (h3 _)

/-- The size of `1 - z` is two. -/
theorem size_X_sub : Size (1 - X) 2 := by
  have h := (size_C 1).add size_X.neg
  rwa [← sub_eq_add_neg, C_1] at h

/-- The size of a power. -/
theorem Size.pow {p : ℤ[X]} {a : ℕ} (hp : Size p a) : ∀ n, Size (p ^ n) (a ^ n)
  | 0 => by simpa using size_C 1
  | n + 1 => by rw [pow_succ, pow_succ]; exact (hp.pow n).mul hp

/-- Two polynomials with small coefficients are equal if they have the same value at a power of
two. -/
theorem eq_of_eval_two_pow {p q : ℤ[X]} {a b w : ℕ} (hp : Size p a) (hq : Size q b)
    (hw : a + b < 2 ^ w) (h : p.eval (2 ^ w : ℤ) = q.eval (2 ^ w : ℤ)) : p = q := by
  obtain ⟨P, h1, h2⟩ := hp.add hq.neg
  rw [← sub_eq_add_neg] at h1
  by_contra h3
  have h4 : ∃ k, (p - q).coeff k ≠ 0 := by
    by_contra h4
    push Not at h4
    exact h3 (sub_eq_zero.1 (Polynomial.ext fun k => by rw [h4 k, coeff_zero]))
  classical
  obtain ⟨s, hs⟩ := X_pow_dvd_iff.2 fun d hd => not_not.1 (Nat.find_min h4 hd)
  have h5 := Nat.find_spec h4
  set k := Nat.find h4
  have h6 : (p - q).coeff k = s.coeff 0 := by rw [hs, coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self]
  have h7 : s.eval (2 ^ w : ℤ) = 0 := by
    have h8 : (p - q).eval (2 ^ w : ℤ) = 0 := by rw [eval_sub, h, sub_self]
    rw [hs, eval_mul, eval_pow, eval_X] at h8
    exact (mul_eq_zero.1 h8).resolve_left (by positivity)
  have h8 : (2 ^ w : ℤ) ∣ s.coeff 0 := by
    have h9 := s.sub_dvd_eval_sub (2 ^ w : ℤ) 0
    rw [h7, sub_zero, zero_sub, ← coeff_zero_eq_eval_zero] at h9
    exact (dvd_neg.1 h9)
  have h9 : 2 ^ w ≤ (s.coeff 0).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 (h6 ▸ h5)) (by exact_mod_cast Int.natAbs_dvd_natAbs.2 h8)
  have h10 : P.coeff k ≤ P.eval 1 := by
    rw [eval_eq_sum, Polynomial.sum]
    by_cases hk : k ∈ P.support
    · simpa using Finset.single_le_sum (f := fun i => P.coeff i * 1 ^ i) (fun _ _ => Nat.zero_le _)
        hk
    · simp [notMem_support_iff.1 hk]
  have := h1 k
  rw [h6] at this
  omega

/-- The size of a finite sum. -/
theorem Size.sum {ι : Type*} (s : Finset ι) {p : ι → ℤ[X]} {b : ι → ℕ}
    (h : ∀ i ∈ s, Size (p i) (b i)) :
    Size (∑ i ∈ s, p i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using size_C 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Polynomials `p k` of degree less than `s`, one after the other. -/
noncomputable def lanes {N : ℕ} (s : ℕ) (p : Fin N → ℤ[X]) : ℤ[X] := ∑ k : Fin N, p k * X ^ (s * k)

/-- The polynomials can be read off. -/
theorem lanes_inj {N s : ℕ} {p q : Fin N → ℤ[X]} (hp : ∀ k, (p k).degree < s)
    (hq : ∀ k, (q k).degree < s) (h : lanes s p = lanes s q) : p = q := by
  have h1 (r : Fin N → ℤ[X]) (hr : ∀ k, (r k).degree < s) (k : Fin N) (a : ℕ) (ha : a < s) :
      (lanes s r).coeff (s * k + a) = (r k).coeff a := by
    rw [lanes, finsetSum_coeff, Finset.sum_eq_single k]
    · rw [coeff_mul_X_pow', ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · intro b _ hb
      rw [coeff_mul_X_pow']
      split_ifs with h2
      · refine coeff_eq_zero_of_degree_lt ((hr b).trans_le (Nat.cast_le.2 ?_))
        have h3 : (b : ℕ) < k := by
          refine lt_of_le_of_ne ?_ fun h3 => hb (Fin.ext h3)
          by_contra h4
          have h5 := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (Nat.lt_of_not_le h4))
          rw [Nat.mul_succ] at h5
          omega
        have h5 := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h3)
        rw [Nat.mul_succ] at h5
        omega
      · rfl
    · simp
  funext k
  ext a
  by_cases ha : a < s
  · rw [← h1 p hp k a ha, h, h1 q hq k a ha]
  · have h2 : (s : WithBot ℕ) ≤ a := Nat.cast_le.2 (Nat.le_of_not_lt ha)
    rw [coeff_eq_zero_of_degree_lt ((hp k).trans_le h2),
      coeff_eq_zero_of_degree_lt ((hq k).trans_le h2)]

/-- The sum of `|c| 2 ^ i` over the coefficients `c` of the powers `i`. -/
def flipSize (l : List ℤ) : ℕ := List.rec 0 (fun c _ s => Nat.add (Int.natAbs c) (Nat.mul 2 s)) l

/-- The coefficients in the variable `1 - z` are small. -/
theorem size_flip : ∀ l : List ℤ, Size ((polL l).comp (1 - X)) (flipSize l)
  | [] => by simpa [flipSize] using size_C 0
  | c :: l => by
    rw [polL_cons, add_comp, C_comp, mul_comp, X_comp]
    exact (size_C c).add (size_X_sub.mul (size_flip l))

/-- A common factor of the lanes. -/
theorem lanes_mul {N s : ℕ} (c : ℤ[X]) (p : Fin N → ℤ[X]) :
    lanes s (fun k => c * p k) = c * lanes s p := by
  rw [lanes, lanes, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- The lanes of a sum. -/
theorem lanes_sum {ι : Type*} (t : Finset ι) {N s : ℕ} (p : ι → Fin N → ℤ[X]) :
    lanes s (fun k => ∑ j ∈ t, p j k) = ∑ j ∈ t, lanes s (p j) := by
  simp only [lanes, Finset.sum_mul]
  exact Finset.sum_comm

/-- **A combination of rows from one equality of numbers.** The rows are packed with `s` powers of
`z` for each column, and compared at `z = 2 ^ w`. -/
theorem system_of_eval {ι : Type*} {t : Finset ι} {N s w b₀ c₀ : ℕ} {c : ℤ[X]} {P₀ : Fin N → ℤ[X]}
    {M : ι → ℤ[X]} {P : ι → Fin N → ℤ[X]} {b m : ι → ℕ} (hc : Size c c₀)
    (h₀ : Size (lanes s P₀) b₀) (hM : ∀ j ∈ t, Size (M j) (m j))
    (hP : ∀ j ∈ t, Size (lanes s (P j)) (b j))
    (hd₀ : ∀ k, (c * P₀ k).degree < s) (hd : ∀ j ∈ t, ∀ k, (M j * P j k).degree < s)
    (hw : c₀ * b₀ + ∑ j ∈ t, m j * b j < 2 ^ w)
    (h : c.eval (2 ^ w) * (lanes s P₀).eval (2 ^ w) =
      ∑ j ∈ t, (M j).eval (2 ^ w) * (lanes s (P j)).eval (2 ^ w)) (k : Fin N) :
    c * P₀ k = ∑ j ∈ t, M j * P j k := by
  have h1 : lanes s (fun k => c * P₀ k) = lanes s fun k => ∑ j ∈ t, M j * P j k := by
    rw [lanes_sum, lanes_mul]
    simp only [lanes_mul]
    refine eq_of_eval_two_pow (hc.mul h₀) (Size.sum _ fun j hj => (hM j hj).mul (hP j hj)) hw ?_
    rw [eval_mul, h, eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => (eval_mul).symm
  refine congrFun (lanes_inj hd₀ (fun k => ?_) h1) k
  exact (degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe s)).2 fun j hj => hd j hj k)

/-- A bound for the sum of the absolute values of the coefficients of an entry. -/
noncomputable def limitEntrySize (r : LimitRow) (p : ℕ) : ℕ :=
  Nat.mul (r.places p) (Nat.pow 2 (Nat.pred (r.width p)))

/-- The coefficients of an entry are small. -/
theorem size_limitEntry (r : LimitRow) (p : ℕ) (hw : 0 < r.width p) :
    Size (r.entry p) (limitEntrySize r p) := by
  have h := Size.sum (Finset.range (r.places p)) (p := fun b =>
    Polynomial.C ((bitField r.x (r.start p + r.width p * b) (r.width p) : ℤ) -
      2 ^ (r.width p - 1)) * X ^ b) (b := fun _ => 2 ^ (r.width p - 1)) fun b _ => by
      have h1 : bitField r.x (r.start p + r.width p * b) (r.width p) < 2 ^ r.width p :=
        Nat.mod_lt _ (Nat.two_pow_pos _)
      have h2 : 2 ^ r.width p = 2 * 2 ^ (r.width p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hw]
      have h3 := (size_C ((bitField r.x (r.start p + r.width p * b) (r.width p) : ℤ) -
        2 ^ (r.width p - 1))).mul (size_X.pow b)
      rw [one_pow, mul_one] at h3
      refine h3.mono ?_
      zify at h1 h2
      zify
      rw [abs_le]
      constructor <;> omega
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  exact h

/-- The degree of an entry is less than the number of its digits. -/
theorem degree_entry (r : LimitRow) (p : ℕ) : (r.entry p).degree < r.places p := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun b hb => ?_)
  exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 (Finset.mem_range.1 hb))

/-- The degree of a numerator is less than a bound for the numbers of digits. -/
theorem degree_numerator (r : LimitRow) {Z : ℕ} (hZ : ∀ p < r.n, r.places p ≤ Z) (k : ℕ) :
    (r.numerator k).degree < Z := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun p hp => ?_)
  split_ifs
  · exact (degree_entry r p).trans_le (Nat.cast_le.2 (hZ p (Finset.mem_range.1 hp)))
  · exact WithBot.bot_lt_coe _

/-- The entry `p` belongs to the `g` columns from `a` on. -/
noncomputable def inGroup (a g k : ℕ) : Bool := Nat.ble a k && Nat.blt k (Nat.add a g)

/-- The columns `a, …, a + g - 1` of a row as one polynomial. -/
noncomputable def rowLanes (r : LimitRow) (a g s : ℕ) : ℤ[X] :=
  lanes s fun k : Fin g => r.numerator (a + k)

/-- The lanes of a row as a sum over its entries. -/
theorem rowLanes_eq (r : LimitRow) (a g s : ℕ) : rowLanes r a g s = ∑ p ∈ Finset.range r.n,
    if inGroup a g (r.column p) then r.entry p * X ^ (s * (r.column p - a)) else 0 := by
  simp only [rowLanes, lanes, LimitRow.numerator, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with h
  · simp only [inGroup, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq] at h
    rw [Finset.sum_eq_single (⟨r.column p - a, by omega⟩ : Fin g)]
    · simp [Nat.add_sub_cancel' h.1]
    · intro k _ hk
      rw [ite_eq_right, zero_mul]
      exact fun h1 => hk (Fin.ext (by simp only; omega))
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right, zero_mul]
    intro h1
    apply h
    simp only [inGroup, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq]
    omega

/-- The size of the lanes of a row. -/
theorem size_rowLanes (r : LimitRow) (a g s : ℕ) (hw : ∀ p < r.n, 0 < r.width p) :
    Size (rowLanes r a g s) (∑ p ∈ Finset.range r.n, limitEntrySize r p) := by
  rw [rowLanes_eq]
  refine Size.sum _ fun p hp => ?_
  split_ifs
  · simpa using (size_limitEntry r p (hw p (Finset.mem_range.1 hp))).mul
      (size_X.pow (s * (r.column p - a)))
  · simpa using (size_C 0).mono (Nat.zero_le (limitEntrySize r p))

/-! ### The numbers of a test -/

/-- The sum of `f p` for `p < n`. -/
noncomputable def sumBelow (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun p s => Nat.add s (f p)) n

/-- `sumBelow` is the finite sum. -/
theorem sumBelow_eq (f : ℕ → ℕ) : ∀ n, sumBelow n f = ∑ p ∈ Finset.range n, f p
  | 0 => rfl
  | n + 1 => by rw [Finset.sum_range_succ, ← sumBelow_eq f n]; rfl

/-- The choice by a truth value, as `if`. -/
theorem cif_eq {α : Type} (b : Bool) (x y : α) : (cif b then x else y) = if b then x else y := by
  cases b <;> rfl

/-- The first entry of `r` in a column from `a` on, by bisection with `D` steps. -/
noncomputable def firstEntry (r : LimitRow) (a D : ℕ) : ℕ :=
  Nat.rec (fun p => p) (fun b ih p => evalFirst (Nat.add p (Nat.pow 2 b)) fun p' =>
    cif Nat.ble p' r.n && Nat.blt (r.column (Nat.pred p')) a then ih p' else ih p) D 0

/-- The entry found by the bisection: the one before it is in a column below `a`, it is not. -/
theorem firstEntry_eq {r : LimitRow} (a D : ℕ) (hD : r.n < 2 ^ D) :
    firstEntry r a D ≤ r.n ∧ (firstEntry r a D = 0 ∨ r.column (firstEntry r a D - 1) < a) ∧
      (firstEntry r a D = r.n ∨ a ≤ r.column (firstEntry r a D)) := by
  let go (D : ℕ) : ℕ → ℕ := Nat.rec (fun p => p) (fun b ih p =>
    evalFirst (Nat.add p (Nat.pow 2 b)) fun p' =>
      cif Nat.ble p' r.n && Nat.blt (r.column (Nat.pred p')) a then ih p' else ih p) D
  have key : ∀ D p, p ≤ r.n → (p = 0 ∨ r.column (p - 1) < a) →
      (r.n < p + 2 ^ D ∨ a ≤ r.column (p + 2 ^ D - 1)) → go D p ≤ r.n ∧
        (go D p = 0 ∨ r.column (go D p - 1) < a) ∧ (go D p = r.n ∨ a ≤ r.column (go D p)) := by
    intro D
    induction D with
    | zero =>
      intro p h1 h2 h3
      refine ⟨h1, h2, ?_⟩
      change p = r.n ∨ a ≤ r.column p
      simp only [pow_zero, Nat.add_sub_cancel] at h3
      omega
    | succ b ih =>
      intro p h1 h2 h3
      have h4 : go (b + 1) p = evalFirst (Nat.add p (Nat.pow 2 b)) fun p' =>
        cif Nat.ble p' r.n && Nat.blt (r.column (Nat.pred p')) a then go b p' else go b p := rfl
      rw [evalFirst_eq, cif_eq] at h4
      have h5 : Nat.add p (Nat.pow 2 b) = p + 2 ^ b := rfl
      rw [h5] at h4
      have h6 : p + 2 ^ (b + 1) = p + 2 ^ b + 2 ^ b := by ring
      split_ifs at h4 with h7
      · rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h7
        rw [h4]
        exact ih _ h7.1 (.inr h7.2) (h6 ▸ h3)
      · rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.pred_eq_sub_one] at h7
        rw [h4]
        exact ih _ h1 h2 (by omega)
  exact key D 0 (Nat.zero_le _) (.inl rfl) (.inl (by omega))

/-- The columns of a row are increasing. -/
def Increasing (r : LimitRow) : Prop := ∀ p, p + 1 < r.n → r.column p < r.column (p + 1)

/-- Later entries are in later columns. -/
theorem Increasing.lt {r : LimitRow} (h : Increasing r) {p q : ℕ} (hpq : p < q) (hq : q < r.n) :
    r.column p < r.column q := by
  induction q, hpq using Nat.le_induction with
  | base => exact h p hq
  | succ q _ ih => exact (ih (by omega)).trans (h q hq)

/-- The entries in the columns from `a` on are those from `firstEntry` on. -/
theorem le_column_iff {r : LimitRow} (h : Increasing r) (a : ℕ) {D q : ℕ} (hD : r.n < 2 ^ D)
    (hq : q < r.n) : a ≤ r.column q ↔ firstEntry r a D ≤ q := by
  obtain ⟨h1, h2, h3⟩ := firstEntry_eq a D hD
  constructor
  · intro h4
    by_contra h5
    rcases Nat.lt_or_ge q (firstEntry r a D - 1) with h6 | h6
    · have := h.lt h6 (by omega)
      omega
    · have h7 : q = firstEntry r a D - 1 := by omega
      rw [← h7] at h2
      omega
  · intro h4
    rcases h4.lt_or_eq with h5 | h5
    · have := h.lt h5 hq
      omega
    · rw [← h5] at hq ⊢
      omega

/-- The sum of `f k p` over the entries `p` of the row in the columns `k = a, …, a + g - 1`. -/
noncomputable def groupSum (r : LimitRow) (a g D : ℕ) (f : ℕ → ℕ) : ℕ :=
  evalFirst (firstEntry r a D) fun i => evalFirst (firstEntry r (Nat.add a g) D) fun j =>
    sumBelow (Nat.sub j i) fun t => evalFirst (Nat.add i t) f

/-- `groupSum` is the sum over all entries in the group of columns. -/
theorem groupSum_eq {r : LimitRow} (h : Increasing r) (a g : ℕ) {D : ℕ} (hD : r.n < 2 ^ D)
    (f : ℕ → ℕ) : groupSum r a g D f =
      ∑ p ∈ Finset.range r.n, if inGroup a g (r.column p) then f p else 0 := by
  have h1 := (firstEntry_eq (r := r) (a + g) D hD).1
  have h2 : (Finset.range r.n).filter (fun p => inGroup a g (r.column p) = true) =
      Finset.Ico (firstEntry r a D) (firstEntry r (a + g) D) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, inGroup, Bool.and_eq_true,
      Nat.ble_eq, Nat.blt_eq, Nat.add_eq]
    constructor
    · rintro ⟨h3, h4, h5⟩
      rw [le_column_iff h a hD h3] at h4
      rw [← not_le, le_column_iff h (a + g) hD h3] at h5
      omega
    · rintro ⟨h4, h5⟩
      have h3 : p < r.n := by omega
      rw [← le_column_iff h a hD h3] at h4
      rw [← not_le, ← le_column_iff h (a + g) hD h3] at h5
      omega
  rw [← Finset.sum_filter, h2, Finset.sum_Ico_eq_sum_range, groupSum, evalFirst_eq, evalFirst_eq,
    sumBelow_eq]
  exact Finset.sum_congr rfl fun t _ => evalFirst_eq _ _

/-- The entries of a group of columns at `2 ^ v`, with their offsets. -/
noncomputable def lanesPacked (r : LimitRow) (v L D s a g : ℕ) : ℕ :=
  LimitRow.rec (fun n h x K E => groupSum ⟨n, h, x, K, E⟩ a g D fun p =>
    Nat.shiftLeft (LimitRow.packed ⟨n, h, x, K, E⟩ v L p)
      (Nat.mul (Nat.mul v s) (Nat.sub (LimitRow.column ⟨n, h, x, K, E⟩ p) a))) r

/-- The offsets of the entries of a group of columns at `2 ^ v`. -/
noncomputable def lanesOffset (r : LimitRow) (v D s a g : ℕ) : ℕ :=
  LimitRow.rec (fun n h x K E => groupSum ⟨n, h, x, K, E⟩ a g D fun p =>
    Nat.shiftLeft (LimitRow.offset ⟨n, h, x, K, E⟩ v p)
      (Nat.mul (Nat.mul v s) (Nat.sub (LimitRow.column ⟨n, h, x, K, E⟩ p) a))) r

/-- The value of the lanes of a row at `2 ^ v`. -/
theorem eval_rowLanes (r : LimitRow) {v L D s a g : ℕ} (hv : 0 < v) (hr : Increasing r)
    (hD : r.n < 2 ^ D) (hwv : ∀ p < r.n, r.width p ≤ v) (hL : ∀ p < r.n, r.places p ≤ 2 ^ L) :
    (rowLanes r a g s).eval (2 ^ v : ℤ) =
      (lanesPacked r v L D s a g : ℤ) - lanesOffset r v D s a g := by
  have h1 : lanesPacked r v L D s a g = _ := groupSum_eq hr a g hD _
  have h2 : lanesOffset r v D s a g = _ := groupSum_eq hr a g hD _
  rw [rowLanes_eq, eval_finsetSum, h1, h2]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp := Finset.mem_range.1 hp
  split_ifs
  · rw [eval_mul, r.eval_entry p hv (hwv p hp) (hL p hp), eval_pow, eval_X, sub_mul, ← pow_mul,
      ← mul_assoc]
    change _ = ((_ <<< _ : ℕ) : ℤ) - ((_ <<< _ : ℕ) : ℤ)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    push_cast
    rfl
  · simp

/-- The difference of two numbers, computed before it is used. -/
noncomputable def withDifference {α : Type} (a b : ℕ) (f : ℤ → α) : α :=
  evalFirst a fun a => evalFirst b fun b => cif Nat.ble b a then
    evalFirst (Nat.sub a b) fun x => f (Int.ofNat x) else
    evalFirst (Nat.pred (Nat.sub b a)) fun x => f (Int.negSucc x)

/-- `withDifference` gives the difference of the two numbers. -/
theorem withDifference_eq {α : Type} (a b : ℕ) (f : ℤ → α) :
    withDifference a b f = f ((a : ℤ) - b) := by
  simp only [withDifference, evalFirst_eq, cif_eq, Nat.ble_eq, Nat.sub_eq, Nat.pred_eq_sub_one]
  split_ifs with h
  · congr 1
    exact Int.ofNat_sub h
  · congr 1
    rw [Int.negSucc_eq]
    omega

/-- Add `(u - o) * x` to a sum with a positive part `p` and a negative part `n`. -/
noncomputable def addTerm {α : Type} (u o : ℕ) (x : ℤ) (p n : ℕ) (f : ℕ → ℕ → α) : α :=
  evalFirst u fun u => cif Nat.ble o u then
    Int.rec (fun x => f (Nat.add p (Nat.mul (Nat.sub u o) x)) n)
      (fun x => f p (Nat.add n (Nat.mul (Nat.sub u o) (Nat.succ x)))) x else
    Int.rec (fun x => f p (Nat.add n (Nat.mul (Nat.sub o u) x)))
      (fun x => f (Nat.add p (Nat.mul (Nat.sub o u) (Nat.succ x))) n) x

/-- The difference of the two parts grows by `(u - o) * x`. -/
theorem addTerm_eq {α : Type} (u o : ℕ) (x : ℤ) (p n : ℕ) (f : ℕ → ℕ → α) : ∃ p' n' : ℕ,
    addTerm u o x p n f = f p' n' ∧ (p' : ℤ) - n' = p - n + ((u : ℤ) - o) * x := by
  simp only [addTerm, evalFirst_eq, cif_eq, Nat.ble_eq, Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    cases x with
    | ofNat x => exact ⟨_, _, rfl, by push_cast [Int.ofNat_eq_natCast]; ring⟩
    | negSucc x => exact ⟨_, _, rfl, by push_cast [Int.negSucc_eq]; ring⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    rw [Nat.add_sub_cancel_left]
    cases x with
    | ofNat x => exact ⟨_, _, rfl, by push_cast [Int.ofNat_eq_natCast]; ring⟩
    | negSucc x => exact ⟨_, _, rfl, by push_cast [Int.negSucc_eq]; ring⟩

/-- The bit `j` of a number. -/
noncomputable def hasBit (m j : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m j) 2) 1

/-- `f` for the row `q`, with its fields computed once. -/
noncomputable def withRow {α : Type} (q : LimitRow) (f : LimitRow → α) : α :=
  LimitRow.rec (fun n h x K E => f ⟨n, h, x, K, E⟩) q

/-- `withRow` does not change the value. -/
theorem withRow_eq {α : Type} (q : LimitRow) (f : LimitRow → α) : withRow q f = f q := rfl

/-- The tree with the entries `f (a * j + b)`, of the depth `D`, given to `k` with all numbers
computed. Entries from `N` on are zero. -/
noncomputable def withTree {α : Type} (N : ℕ) (p o : ℕ → ℕ) (D : ℕ) :
    ℕ → ℕ → (LookupTree ℤ → α) → α :=
  Nat.rec (fun _ _ k => k .nil) (fun _ ih a b k =>
    evalFirst (Nat.mul 2 a) fun a' => evalFirst (Nat.add a b) fun b₁ =>
    evalFirst (Nat.add a' b) fun b₂ =>
    withDifference (cif Nat.blt b N then p b else 0) (cif Nat.blt b N then o b else 0) fun x =>
      ih a' b₁ fun l => ih a' b₂ fun r => k (.node x l r)) D

/-- The tree that `withTree` gives to `k`, with its entries. -/
theorem withTree_eq {α : Type} (N : ℕ) (p o : ℕ → ℕ) : ∀ D a b, ∃ T : LookupTree ℤ,
    (∀ k : LookupTree ℤ → α, withTree N p o D a b k = k T) ∧
      ∀ j, j + 1 < 2 ^ D → a * j + b < N → T.get 0 j = (p (a * j + b) : ℤ) - o (a * j + b)
  | 0, _, _ => ⟨.nil, fun _ => rfl, fun j hj => by simp at hj⟩
  | D + 1, a, b => by
    obtain ⟨l, hl, hl'⟩ := withTree_eq N p o D (2 * a) (a + b)
    obtain ⟨r, hr, hr'⟩ := withTree_eq N p o D (2 * a) (2 * a + b)
    refine ⟨.node (((cif Nat.blt b N then p b else 0 : ℕ) : ℤ) -
      (cif Nat.blt b N then o b else 0 : ℕ)) l r, fun k => ?_, fun j hj hN => ?_⟩
    · have h : withTree N p o (D + 1) a b k = evalFirst (Nat.mul 2 a) fun a' =>
        evalFirst (Nat.add a b) fun b₁ => evalFirst (Nat.add a' b) fun b₂ =>
        withDifference (cif Nat.blt b N then p b else 0) (cif Nat.blt b N then o b else 0) fun x =>
          withTree N p o D a' b₁ fun l => withTree N p o D a' b₂ fun r => k (.node x l r) := rfl
      simp only [evalFirst_eq, withDifference_eq] at h
      rw [h]
      exact (hl _).trans (hr _)
    · rw [pow_succ] at hj
      change (cif Nat.beq j 0 then _ else cif Nat.beq (Nat.mod (Nat.pred j) 2) 0 then
        l.get 0 (Nat.div (Nat.pred j) 2) else r.get 0 (Nat.div (Nat.pred j) 2)) = _
      simp only [cif_eq, Nat.beq_eq, Nat.blt_eq]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [mul_zero, zero_add] at hN ⊢
        simp [hN]
      · rw [ite_eq_right (by omega)]
        have h1 : j.pred.mod 2 = j.pred % 2 := rfl
        have h2 : j.pred.div 2 = j.pred / 2 := rfl
        rw [h1, h2, Nat.pred_eq_sub_one]
        split_ifs with h3
        · obtain ⟨u, rfl⟩ : ∃ u, j = 2 * u + 1 := ⟨(j - 1) / 2, by omega⟩
          have h4 : 2 * a * u + (a + b) = a * (2 * u + 1) + b := by ring
          rw [show (2 * u + 1 - 1) / 2 = u by omega, hl' u (by omega) (h4 ▸ hN), h4]
        · obtain ⟨u, rfl⟩ : ∃ u, j = 2 * u + 2 := ⟨(j - 1) / 2, by omega⟩
          have h4 : 2 * a * u + (2 * a + b) = a * (2 * u + 2) + b := by ring
          rw [show (2 * u + 2 - 1) / 2 = u by omega, hr' u (by omega) (h4 ▸ hN), h4]

/-- Add the first `n` entries of `q`, each times the number of its row in `T`. Rows without a bit in
`m` are left out. -/
noncomputable def addEntries {α : Type} (q : LimitRow) (v L m : ℕ) (T : LookupTree ℤ)
    (f : ℕ → ℕ → α) (n : ℕ) : ℕ → ℕ → α :=
  Nat.rec f (fun p ih s t => evalFirst (q.column p) fun j =>
    cif hasBit m j then addTerm (q.packed v L p) (q.offset v p) (T.get 0 j) s t ih else ih s t) n

/-- The difference of the two parts grows by the sum over the entries. -/
theorem addEntries_eq {α : Type} (q : LimitRow) (v L m : ℕ) (T : LookupTree ℤ)
    (f : ℕ → ℕ → α) : ∀ n, (∀ p < n, hasBit m (q.column p) = false → T.get 0 (q.column p) = 0) →
    ∀ s t, ∃ s' t' : ℕ, addEntries q v L m T f n s t = f s' t' ∧ (s' : ℤ) - t' = s - t +
      ∑ p ∈ Finset.range n, ((q.packed v L p : ℤ) - q.offset v p) * T.get 0 (q.column p)
  | 0, _, s, t => ⟨s, t, rfl, by simp⟩
  | n + 1, hm, s, t => by
    have h0 : addEntries q v L m T f (n + 1) s t = evalFirst (q.column n) fun j =>
      cif hasBit m j then addTerm (q.packed v L n) (q.offset v n) (T.get 0 j) s t (addEntries q v L
          m T f n)
        else addEntries q v L m T f n s t := rfl
    have ih := addEntries_eq q v L m T f n fun p hp => hm p (by omega)
    rw [evalFirst_eq, cif_eq] at h0
    split_ifs at h0 with h5
    · obtain ⟨s₁, t₁, h1, h2⟩ := addTerm_eq (q.packed v L n) (q.offset v n) (T.get 0 (q.column n))
        s t
        (addEntries q v L m T f n)
      obtain ⟨s₂, t₂, h3, h4⟩ := ih s₁ t₁
      refine ⟨s₂, t₂, h0.trans (h1.trans h3), ?_⟩
      rw [h4, h2, Finset.sum_range_succ]
      ring
    · obtain ⟨s₂, t₂, h3, h4⟩ := ih s t
      refine ⟨s₂, t₂, h0.trans h3, ?_⟩
      rw [h4, Finset.sum_range_succ, hm n (by omega) (Bool.eq_false_iff.2 h5), mul_zero, add_zero]

/-- The test `f i` for all `i < n`. -/
noncomputable def allBelow (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i s => cif f i then s else false) n

/-- What an accepted `allBelow` says. -/
theorem allBelow_eq {f : ℕ → Bool} : ∀ {n : ℕ}, allBelow n f = true → ∀ i < n, f i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h1 : (cif f n then allBelow n f else false) = true := h
    rw [cif_eq] at h1
    split_ifs at h1 with h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
    · exact allBelow_eq h1 i h3
    · exact h2

/-- The shape of the first `n` entries of a row: the width of the digits is at least one and at most
`v`, and there are at most `2 ^ L` and at most `Z` digits. -/
noncomputable def checkEntries (v L Z : ℕ) (r : LimitRow) (n : ℕ) : Bool := allBelow n fun p =>
  evalFirst (r.width p) fun w => evalFirst (r.places p) fun l =>
    Nat.blt 0 w && (Nat.ble w v && (Nat.ble l (Nat.pow 2 L) && Nat.ble l Z))

/-- What an accepted `checkEntries` says. -/
theorem checkEntries_eq {v L Z n : ℕ} {r : LimitRow} (h : checkEntries v L Z r n = true) (p : ℕ)
    (hp : p < n) : 0 < r.width p ∧ r.width p ≤ v ∧ r.places p ≤ 2 ^ L ∧ r.places p ≤ Z := by
  have h1 := allBelow_eq h p hp
  simp only [evalFirst_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h1
  exact h1

/-- The shape of the entries of a row, less than `2 ^ D` with increasing columns, and its size is at
most `2 ^ B`. -/
noncomputable def checkShape (v L D Z B : ℕ) (r : LimitRow) : Bool :=
  withRow r fun r => checkEntries v L Z r r.n &&
    (Nat.ble (sumBelow r.n (limitEntrySize r)) (Nat.pow 2 B) && (Nat.blt r.n (Nat.pow 2 D) &&
      allBelow (Nat.pred r.n) fun p => Nat.blt (r.column p) (r.column (Nat.succ p))))

/-- What an accepted `checkShape` says. -/
theorem checkShape_eq {v L D Z B : ℕ} {r : LimitRow} (h : checkShape v L D Z B r = true) :
    (∀ p < r.n, 0 < r.width p ∧ r.width p ≤ v ∧ r.places p ≤ 2 ^ L ∧ r.places p ≤ Z) ∧
      ∑ p ∈ Finset.range r.n, limitEntrySize r p ≤ 2 ^ B ∧ r.n < 2 ^ D ∧ Increasing r := by
  simp only [checkShape, withRow_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, sumBelow_eq] at h
  refine ⟨checkEntries_eq h.1, h.2.1, h.2.2.1, fun p hp => ?_⟩
  simpa using allBelow_eq h.2.2.2 p (by rw [Nat.pred_eq_sub_one]; omega)

/-- The shape of a row of coefficients: its first `n` entries belong to rows below `N`, and the
entry `n` is the factor of the slope. The entries have at most `Y` digits. -/
noncomputable def checkCoefficientShape (N v L Y B : ℕ) (q : LimitRow) : Bool :=
  withRow q fun q => checkEntries v L Y q (Nat.succ q.n) &&
    (Nat.blt (Nat.mul (sumBelow (Nat.succ q.n) (limitEntrySize q)) (Nat.pow 2 B)) (Nat.pow 2 v) &&
      allBelow q.n fun p => Nat.blt (q.column p) N)

/-- What an accepted `checkCoefficientShape` says. -/
theorem checkCoefficientShape_eq {N v L Y B : ℕ} {q : LimitRow}
    (h : checkCoefficientShape N v L Y B q = true) :
    (∀ p ≤ q.n, 0 < q.width p ∧ q.width p ≤ v ∧ q.places p ≤ 2 ^ L ∧ q.places p ≤ Y) ∧
      (∑ p ∈ Finset.range (q.n + 1), limitEntrySize q p) * 2 ^ B < 2 ^ v ∧
        ∀ p < q.n, q.column p < N := by
  simp only [checkCoefficientShape, withRow_eq, Bool.and_eq_true, Nat.blt_eq, sumBelow_eq] at h
  exact ⟨fun p hp => checkEntries_eq h.1 p (Nat.lt_succ_of_le hp), h.2.1, fun p hp => by
    simpa using allBelow_eq h.2.2 p hp⟩

/-- **The test of one slope** for the columns `a, …, a + g - 1`: the row `r` times the entry `q.n`
of the row `q` of coefficients is the combination of the rows in the tree `T`. The rows without a
bit in `m` are zero in these columns. -/
noncomputable def checkSlope (v L D s a g m : ℕ) (T : LookupTree ℤ) (r q : LimitRow) : Bool :=
  withRow q fun q => withDifference (lanesPacked r v L D s a g) (lanesOffset r v D s a g) fun y =>
    addTerm (q.offset v q.n) (q.packed v L q.n) y 0 0 fun s t =>
      addEntries q v L m T (fun s t => Nat.beq s t) q.n s t

/-- **An accepted slope.** -/
theorem system_of_check {N v L D s Y Z B a g m : ℕ} (hv : 0 < v) (hs : Y + Z ≤ s) {T : LookupTree ℤ}
    {R : ℕ → LimitRow} {r q : LimitRow} (hR : ∀ j < N, checkShape v L D Z B (R j) = true)
    (hr : checkShape v L D Z B r = true) (hq : checkCoefficientShape N v L Y B q = true)
    (hT : ∀ j < N, T.get 0 j = (lanesPacked (R j) v L D s a g : ℤ) - lanesOffset (R j) v D s a g)
    (hm : ∀ j < N, hasBit m j = false → T.get 0 j = 0)
    (h : checkSlope v L D s a g m T r q = true) (k : ℕ) (hk : a ≤ k) (hk' : k < a + g) :
    q.entry q.n * r.numerator k =
      ∑ p ∈ Finset.range q.n, q.entry p * (R (q.column p)).numerator k := by
  obtain ⟨q1, q2, q3⟩ := checkCoefficientShape_eq hq
  have hc (p) (hp : p ∈ Finset.range q.n) : q.column p < N := q3 p (Finset.mem_range.1 hp)
  have hle (p) (hp : p ∈ Finset.range q.n) : p ≤ q.n := (Finset.mem_range.1 hp).le
  obtain ⟨r1, r2, r3, r4⟩ := checkShape_eq hr
  have hdeg {e r' : LimitRow} (p k : ℕ) (he : e.places p ≤ Y) (hr' : ∀ p < r'.n, r'.places p ≤ Z) :
      (e.entry p * r'.numerator k).degree < s := by
    rcases eq_or_ne (r'.numerator k) 0 with h0 | h0
    · rw [h0, mul_zero]; exact WithBot.bot_lt_coe s
    rcases eq_or_ne (e.entry p) 0 with h1 | h1
    · rw [h1, zero_mul]; exact WithBot.bot_lt_coe s
    have h2 := degree_entry e p
    have h3 := degree_numerator r' hr' k
    rw [degree_eq_natDegree h1, Nat.cast_lt] at h2
    rw [degree_eq_natDegree h0, Nat.cast_lt] at h3
    rw [degree_mul, degree_eq_natDegree h1, degree_eq_natDegree h0, ← Nat.cast_add, Nat.cast_lt]
    omega
  have key := system_of_eval (t := Finset.range q.n) (N := g) (s := s) (w := v)
    (c := q.entry q.n) (P₀ := fun k => r.numerator (a + k)) (M := q.entry)
    (P := fun p k => (R (q.column p)).numerator (a + k)) (b := fun _ => 2 ^ B)
    (m := limitEntrySize q) (size_limitEntry q _ (q1 _ le_rfl).1)
    ((size_rowLanes r a g s fun p hp => (r1 p hp).1).mono r2)
    (fun p hp => size_limitEntry q p (q1 p (hle p hp)).1)
    (fun p hp => have h1 := checkShape_eq (hR _ (hc p hp))
      (size_rowLanes _ a g s fun p hp => (h1.1 p hp).1).mono h1.2.1)
    (fun k => hdeg _ _ (q1 _ le_rfl).2.2.2 fun p hp => (r1 p hp).2.2.2)
    (fun p hp k => hdeg _ _ (q1 p (hle p hp)).2.2.2 fun p' hp' =>
      ((checkShape_eq (hR _ (hc p hp))).1 p' hp').2.2.2)
    ?_ ?_ ⟨k - a, by omega⟩
  · simpa only [Nat.add_sub_cancel' hk] using key
  · refine lt_of_eq_of_lt ?_ q2
    rw [Finset.sum_range_succ, ← Finset.sum_mul]
    ring
  · change _ * (rowLanes r a g s).eval _ = ∑ p ∈ _, _ * (rowLanes (R (q.column p)) a g s).eval _
    rw [checkSlope, withRow_eq, withDifference_eq] at h
    obtain ⟨s₁, t₁, h1, h2⟩ := addTerm_eq (q.offset v q.n) (q.packed v L q.n)
      ((lanesPacked r v L D s a g : ℤ) - lanesOffset r v D s a g) 0 0 fun s t =>
        addEntries q v L m T (fun s t => Nat.beq s t) q.n s t
    obtain ⟨s₂, t₂, h3, h4⟩ := addEntries_eq q v L m T
      (fun s t => Nat.beq s t) q.n (fun p hp => hm _ (hc p (Finset.mem_range.2 hp))) s₁ t₁
    rw [h1, h3] at h
    rw [Nat.eq_of_beq_eq_true h, sub_self, h2] at h4
    rw [q.eval_entry _ hv (q1 _ le_rfl).2.1 (q1 _ le_rfl).2.2.1,
      eval_rowLanes r hv r4 r3 (fun p hp => (r1 p hp).2.1) fun p hp => (r1 p hp).2.2.1]
    have h5 : ∑ p ∈ Finset.range q.n, (q.entry p).eval (2 ^ v : ℤ) *
        (rowLanes (R (q.column p)) a g s).eval (2 ^ v) = ∑ p ∈ Finset.range q.n,
          ((q.packed v L p : ℤ) - q.offset v p) * T.get 0 (q.column p) :=
      Finset.sum_congr rfl fun p hp => by
        obtain ⟨h6, _, h8, h9⟩ := checkShape_eq (hR _ (hc p hp))
        have h7 := q1 p (hle p hp)
        rw [q.eval_entry p hv h7.2.1 h7.2.2.1, eval_rowLanes _ hv h9 h8 (fun p hp => (h6 p hp).2.1)
          fun p hp => (h6 p hp).2.2.1, hT _ (hc p hp)]
    rw [h5]
    linear_combination h4

/-- The combination of the first `n` entries of a row is a sum over all columns. -/
theorem sum_numerator_mul {N : ℕ} (q : LimitRow) (hq : ∀ p < q.n, q.column p < N) (f : ℕ → ℤ[X]) :
    ∑ j : Fin N, q.numerator j * f j = ∑ p ∈ Finset.range q.n, q.entry p * f (q.column p) := by
  simp only [LimitRow.numerator, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single (⟨q.column p, hq p (Finset.mem_range.1 hp)⟩ : Fin N)]
  · simp
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext h.symm)), zero_mul]
  · simp

/-- **The test of the slopes** `i₀, …, i₀ + c - 1` for the columns `a, …, a + g - 1`. The rows that
are not zero in these columns have a bit in `m`. -/
noncomputable def checkSystem (N v L s D i₀ c a g m : ℕ) (R Q : ℕ → LimitRow) : Bool :=
  withTree N (fun j => lanesPacked (R j) v L D s a g) (fun j => lanesOffset (R j) v D s a g) D 1 0
    fun T => (allBelow N fun j => cif hasBit m j then true else Int.beq' (T.get 0 j) 0) &&
      allBelow c fun i => checkSlope v L D s a g m T (R (Nat.add N (Nat.add i₀ i))) (Q (Nat.add i₀
          i))

/-- **The field `system`** for a group of slopes and a group of columns. -/
theorem system_of_checks {N n v L s Y Z B D i₀ c a g m : ℕ} (hv : 0 < v) (hs : Y + Z ≤ s) (hD : N <
    2 ^ D)
    {R Q : ℕ → LimitRow} (hR : allBelow (N + n) (fun j => checkShape v L D Z B (R j)) = true)
    (hQ : allBelow n (fun i => checkCoefficientShape N v L Y B (Q i)) = true)
    (h : checkSystem N v L s D i₀ c a g m R Q = true) (i : ℕ) (hi : i < n) (hi₀ : i₀ ≤ i)
    (hi' : i < i₀ + c) (k : ℕ) (hk : a ≤ k) (hk' : k < a + g) : (Q i).entry (Q i).n * (R (N +
        i)).numerator k =
      ∑ j : Fin N, (Q i).numerator j * (R j).numerator k := by
  have hR := allBelow_eq hR
  have hQ := allBelow_eq hQ i hi
  obtain ⟨T, h1, h2⟩ := withTree_eq (α := Bool) N (fun j => lanesPacked (R j) v L D s a g)
    (fun j => lanesOffset (R j) v D s a g) D 1 0
  rw [checkSystem, h1, Bool.and_eq_true] at h
  have hm := allBelow_eq h.1
  have h := allBelow_eq h.2 (i - i₀) (by omega)
  rw [Nat.add_eq, Nat.add_eq, Nat.add_sub_cancel' hi₀] at h
  rw [system_of_check hv hs (fun j hj => hR j (by omega)) (hR (N + i) (by omega)) hQ
    (fun j hj => by simpa using h2 j (by omega) (by omega))
    (fun j hj h5 => by simpa [cif_eq, h5, Int.beq'_eq] using hm j hj) h k hk hk']
  refine (sum_numerator_mul (Q i) (fun p hp => ?_) fun j => (R j).numerator k).symm
  exact (checkCoefficientShape_eq hQ).2.2 p hp

end QED.FourLoop.GroupV.Path

end

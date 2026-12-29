/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import QED.Algebra.RowCert.Main
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A determinant that is not zero, by elimination modulo `2 ^ 31 - 1` on packed rows

A row is one natural number with digits of `80` bits, one for each column. The point is `x = 2 ^ a`,
`y = 2 ^ b`, so the coefficient of a term is a shift. `fold` reduces all digits at once, because
`2 ^ 31 = 1` modulo the prime.

* `det_ne_zero_of_steps`: the matrix is regular if each row, plus a combination of earlier reduced
  rows, has zeros in the earlier columns and no zero on the diagonal;
* `Packed`: a number stands for a row of residues.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Elim

open Finset Matrix

/-! ### The matrix -/

/-- **The matrix is regular** if the rows `U k = C k + ∑ t < k, L k t • U t` are upper triangular
with a diagonal without zeros. -/
theorem det_ne_zero_of_steps {R : Type*} [Field R] {n : ℕ} (C U L : Matrix (Fin n) (Fin n) R)
    (hL : ∀ k t, k ≤ t → L k t = 0) (hU : ∀ k j, U k j = C k j + ∑ t, L k t * U t j)
    (h0 : ∀ k j, j < k → U k j = 0) (hd : ∀ k, U k k ≠ 0) : C.det ≠ 0 := by
  have h1 : C = (1 - L) * U := by
    ext k j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, hU k j]
    ring
  have h2 : (1 - L).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · exact prod_eq_one fun i _ => by simp [hL i i le_rfl]
    · intro i j hij
      have hij' : i < j := hij
      simp [hL i j hij'.le, hij'.ne]
  have h3 : U.det = ∏ i, U i i := Matrix.det_of_isUpperTriangular fun i j hij => h0 i j hij
  rw [h1, Matrix.det_mul, h2, one_mul, h3]
  exact prod_ne_zero_iff.2 fun i _ => hd i

/-! ### Packed rows -/

/-- The prime `2 ^ 31 - 1`. -/
def P : ℕ := 2147483647

/-- The number `P = 2 ^ 31 - 1` is a prime. -/
theorem prime_P : P.Prime := by
  have h : (mersenne 31).Prime := lucas_lehmer_sufficiency 31 (by norm_num) (by norm_num)
  have h1 : P = mersenne 31 := by norm_num [P, mersenne]
  rwa [h1]

instance : Fact P.Prime := ⟨prime_P⟩

/-- The digit `j`. -/
def dig (a j : ℕ) : ℕ := a / 2 ^ (80 * j) % 2 ^ 80

/-- The number `a` stands for the row `v` with `n` digits, each at most `B`. -/
structure Packed (n B a : ℕ) (v : ℕ → ZMod P) : Prop where
  ex : ∃ r : ℕ → ℕ, a = ∑ j ∈ range n, r j * 2 ^ (80 * j) ∧ (∀ j, r j ≤ B) ∧
    ∀ j < n, (r j : ZMod P) = v j

/-- The number `0` stands for the zero row, with digits at most `0`. -/
theorem Packed.zero (n : ℕ) : Packed n 0 0 fun _ => 0 := ⟨fun _ => 0, by simp, by simp, by simp⟩

/-- The sum of two packed numbers stands for the sum of the two rows, and the bounds of the digits
add. -/
theorem Packed.add {n B B' a a' : ℕ} {v v' : ℕ → ZMod P} (h : Packed n B a v)
    (h' : Packed n B' a' v') : Packed n (B + B') (a + a') fun j => v j + v' j := by
  obtain ⟨r, h1, h2, h3⟩ := h
  obtain ⟨r', h1', h2', h3'⟩ := h'
  refine ⟨fun j => r j + r' j, ?_, fun j => add_le_add (h2 j) (h2' j), fun j hj => ?_⟩
  · rw [h1, h1', ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  · rw [Nat.cast_add, h3 j hj, h3' j hj]

/-- The number `c * a` stands for `c` times the row of `a`, with `c` times the bound. -/
theorem Packed.mul {n B a : ℕ} {v : ℕ → ZMod P} (h : Packed n B a v) (c : ℕ) :
    Packed n (c * B) (c * a) fun j => c * v j := by
  obtain ⟨r, h1, h2, h3⟩ := h
  refine ⟨fun j => c * r j, ?_, fun j => Nat.mul_le_mul_left c (h2 j), fun j hj => ?_⟩
  · rw [h1, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · rw [Nat.cast_mul, h3 j hj]

/-- The bound of the digits can be enlarged. -/
theorem Packed.mono {n B B' a : ℕ} {v : ℕ → ZMod P} (h : Packed n B a v) (hB : B ≤ B') :
    Packed n B' a v := by
  obtain ⟨r, h1, h2, h3⟩ := h
  exact ⟨r, h1, fun j => (h2 j).trans hB, h3⟩

/-- For `k < n`, the number `c * 2 ^ (80 * k)` stands for the row with `c` in the column `k` and `0`
elsewhere. -/
theorem Packed.single {n c k : ℕ} (hk : k < n) : Packed n c (c * 2 ^ (80 * k))
    fun j => if j = k then (c : ZMod P) else 0 := by
  refine ⟨fun j => if j = k then c else 0, ?_, fun j => by dsimp only; split_ifs <;> simp,
    fun j _ => by dsimp only; split_ifs <;> simp⟩
  rw [sum_eq_single k (fun j _ h => by simp [h]) fun h => absurd (mem_range.2 hk) h]
  simp

/-- The digits of a packed number. -/
theorem sum_digits (n : ℕ) (r : ℕ → ℕ) (hr : ∀ j, r j < 2 ^ 80) :
    ∑ j ∈ range n, r j * 2 ^ (80 * j) < 2 ^ (80 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    have h := hr n
    have h1 : 0 < 2 ^ (80 * n) := by positivity
    nlinarith [Nat.mul_le_mul_right (2 ^ (80 * n)) (Nat.succ_le_of_lt h)]

/-- The number `∑ j < n, x * 2 ^ (80 j)`. -/
def ones (x n : ℕ) : ℕ := x * ((2 ^ (80 * n) - 1) / (2 ^ 80 - 1))

/-- The number `ones x n` is the sum of `x * 2 ^ (80 * j)` over `j < n`. -/
theorem ones_eq (x n : ℕ) : ones x n = ∑ j ∈ range n, x * 2 ^ (80 * j) := by
  rw [ones, ← mul_sum]
  congr 1
  simp only [pow_mul]
  rw [← Nat.geomSum_eq (by norm_num)]

/-- A bitwise operation with a pattern acts on each digit. -/
theorem land_sum (n x : ℕ) (hx : x < 2 ^ 80) (r : ℕ → ℕ) (hr : ∀ j, r j < 2 ^ 80) :
    (∑ j ∈ range n, r j * 2 ^ (80 * j)) &&& (∑ j ∈ range n, x * 2 ^ (80 * j)) =
      ∑ j ∈ range n, (r j &&& x) * 2 ^ (80 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ← ih]
    have h1 := sum_digits n r hr
    have h2 := sum_digits n (fun _ => x) fun _ => hx
    have h3 := sum_digits n (fun j => r j &&& x) fun j => lt_of_le_of_lt Nat.and_le_left (hr j)
    rw [← ih] at h3
    generalize (∑ j ∈ range n, r j * 2 ^ (80 * j)) = A at *
    generalize (∑ j ∈ range n, x * 2 ^ (80 * j)) = B at *
    rw [Nat.add_comm A, Nat.add_comm B, Nat.add_comm (A &&& B), Nat.mul_comm _ (2 ^ (80 * n)),
      Nat.mul_comm _ (2 ^ (80 * n)), Nat.mul_comm _ (2 ^ (80 * n)), Nat.two_pow_add_eq_or_of_lt h1,
      Nat.two_pow_add_eq_or_of_lt h2, Nat.two_pow_add_eq_or_of_lt h3]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_mul]
    by_cases hi : 80 * n ≤ i
    · have hp : 2 ^ (80 * n) ≤ 2 ^ i := Nat.pow_le_pow_right two_pos hi
      rw [Nat.testBit_lt_two_pow (h1.trans_le hp), Nat.testBit_lt_two_pow (h2.trans_le hp)]
      simp [hi]
    · simp [hi]

/-- For `k < n`, the digit `k` of the number with the digits `r`, each below `2 ^ 80`, is `r k`. -/
theorem dig_sum {n : ℕ} {r : ℕ → ℕ} (hr : ∀ j, r j < 2 ^ 80) {k : ℕ} (hk : k < n) :
    dig (∑ j ∈ range n, r j * 2 ^ (80 * j)) k = r k := by
  have h1 : ∑ j ∈ range n, r j * 2 ^ (80 * j) = ∑ j ∈ range k, r j * 2 ^ (80 * j) +
      2 ^ (80 * k) * (r k + 2 ^ 80 * ∑ j ∈ range (n - k - 1), r (k + (j + 1)) * 2 ^ (80 * j)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
    have h : ∑ j ∈ range m, r (k + (j + 1)) * 2 ^ (80 * (k + (j + 1))) =
        2 ^ (80 * k) * (2 ^ 80 * ∑ j ∈ range m, r (k + (j + 1)) * 2 ^ (80 * j)) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_range_add, sum_range_succ', show k + (m + 1) - k - 1 = m by omega, h, Nat.add_zero]
    ring
  have h2 := sum_digits k r hr
  rw [dig, h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h2, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hr k)]

/-- The remainder modulo `2 ^ (80 * k)` of a number with digits below `2 ^ 80` consists of its first
`k` digits. -/
theorem mod_sum {n : ℕ} {r : ℕ → ℕ} (hr : ∀ j, r j < 2 ^ 80) {k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ range n, r j * 2 ^ (80 * j)) % 2 ^ (80 * k) = ∑ j ∈ range k, r j * 2 ^ (80 * j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have h : ∑ j ∈ range m, r (k + j) * 2 ^ (80 * (k + j)) =
      2 ^ (80 * k) * ∑ j ∈ range m, r (k + j) * 2 ^ (80 * j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_range_add, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sum_digits k r hr)]

/-! ### Reduction of all digits -/

/-- One reduction of all digits; `m` is the pattern with `31` ones in each digit, `h` the pattern
with the other `49` ones. -/
def fold (m h a : ℕ) : ℕ := Nat.add (Nat.land a m) (Nat.shiftRight (Nat.land a h) 31)

/-- The pattern with `31` ones. -/
def lowPat (n : ℕ) : ℕ := ones 2147483647 n

/-- The pattern with the upper `49` ones. -/
def highPat (n : ℕ) : ℕ := ones 1208925819614627027222528 n

/-- The number `2 ^ 31` is `1` modulo the prime. -/
theorem two_pow_31 : ((2 ^ 31 : ℕ) : ZMod P) = 1 := by
  have h : 2 ^ 31 = P + 1 := by norm_num [P]
  rw [h, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- For `B < 2 ^ 80`, one reduction by `fold` keeps the row modulo the prime and makes the digits at
most `2 ^ 31 - 1 + B / 2 ^ 31`. -/
theorem Packed.fold {n B a : ℕ} {v : ℕ → ZMod P} (h : Packed n B a v) (hB : B < 2 ^ 80) :
    Packed n (2 ^ 31 - 1 + B / 2 ^ 31) (Elim.fold (lowPat n) (highPat n) a) v := by
  obtain ⟨r, h1, h2, h3⟩ := h
  have hr (j) : r j < 2 ^ 80 := (h2 j).trans_lt hB
  have e1 (x : ℕ) : x &&& 2147483647 = x % 2 ^ 31 := Nat.and_two_pow_sub_one_eq_mod x 31
  have e2 (x : ℕ) (hx : x < 2 ^ 80) : x &&& 1208925819614627027222528 = x / 2 ^ 31 * 2 ^ 31 := by
    have h5 : (1208925819614627027222528 : ℕ) = 2 ^ 31 * (2 ^ 49 - 1) := by norm_num
    rw [h5]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
      Nat.testBit_two_pow_sub_one]
    by_cases hi : 31 ≤ i
    · by_cases hj : i < 80
      · simp [hi, show i - 31 < 49 by omega]
      · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hj)))]
        simp [hi, Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hj)))]
    · simp [hi]
  have h4 : Nat.land a (highPat n) = 2 ^ 31 * ∑ j ∈ range n, r j / 2 ^ 31 * 2 ^ (80 * j) := by
    change a &&& _ = _
    rw [h1, highPat, ones_eq, land_sum n _ (by norm_num) r hr, mul_sum]
    exact sum_congr rfl fun j _ => by rw [e2 _ (hr j)]; ring
  refine ⟨fun j => r j % 2 ^ 31 + r j / 2 ^ 31, ?_, fun j => ?_, fun j hj => ?_⟩
  · change (a &&& _) + (Nat.land a _) >>> 31 = _
    rw [h4, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by norm_num), h1, lowPat, ones_eq,
      land_sum n _ (by norm_num) r hr, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [e1]; ring
  · have h5 := Nat.mod_lt (r j) (show 0 < 2 ^ 31 by norm_num)
    have h6 := Nat.div_le_div_right (c := 2 ^ 31) (h2 j)
    exact Nat.add_le_add (Nat.le_sub_one_of_lt h5) h6
  · rw [← h3 j hj]
    conv_rhs => rw [← Nat.div_add_mod (r j) (2 ^ 31)]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, two_pow_31, one_mul, add_comm]

/-- After two reductions the digits are below `2 ^ 32`. -/
theorem Packed.fold₂ {n B a : ℕ} {v : ℕ → ZMod P} (h : Packed n B a v) (hB : B < 2 ^ 80) :
    Packed n 4294967293
      (Elim.fold (lowPat n) (highPat n) (Elim.fold (lowPat n) (highPat n) a)) v := by
  have h1 : B / 2 ^ 31 < 2 ^ 49 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hB)
  have h2 := h.fold hB
  refine (h2.fold (by omega)).mono ?_
  have h3 : (2 ^ 31 - 1 + B / 2 ^ 31) / 2 ^ 31 ≤ 2 ^ 19 := by omega
  omega

/-! ### Zeros -/

/-- The digits before `k` are `0` or `P`; `o` is the pattern `1`. -/
def lowZero (o a k : ℕ) : Bool :=
  (fun l => Nat.beq l (Nat.mul 2147483647 (Nat.land l o))) (Nat.mod a (Nat.pow 2 (Nat.mul 80 k)))

/-- If `lowZero` accepts the first `k` digits of a packed number, then the row vanishes in the first
`k` columns. -/
theorem Packed.low {n a k : ℕ} {v : ℕ → ZMod P} (h : Packed n 4294967293 a v) (hk : k ≤ n)
    (h0 : lowZero (ones 1 n) a k = true) {j : ℕ} (hj : j < k) : v j = 0 := by
  obtain ⟨r, h1, h2, h3⟩ := h
  have hr (j) : r j < 2 ^ 80 := (h2 j).trans_lt (by norm_num)
  have h4 := Nat.eq_of_beq_eq_true h0
  change a % 2 ^ (80 * k) = 2147483647 * (a % 2 ^ (80 * k) &&& _) at h4
  let r' (j : ℕ) : ℕ := if j < k then r j else 0
  have hr' (j) : r' j < 2 ^ 80 := by dsimp only [r']; split_ifs; exacts [hr j, by norm_num]
  have h5 : ∑ j ∈ range k, r j * 2 ^ (80 * j) = ∑ j ∈ range n, r' j * 2 ^ (80 * j) := by
    refine (sum_subset_zero_on_sdiff (range_subset_range.2 hk) (fun j hj => ?_) fun j hj => ?_)
    · have : ¬ j < k := fun h => (mem_sdiff.1 hj).2 (mem_range.2 h)
      simp [r', this]
    · simp [r', mem_range.1 hj]
  rw [h1, mod_sum hr hk, h5, ones_eq, land_sum n 1 (by norm_num) r' hr', mul_sum] at h4
  have h6 : dig _ j = dig _ j := congrArg (fun a => dig a j) h4
  have h7 : ∑ i ∈ range n, 2147483647 * ((r' i &&& 1) * 2 ^ (80 * i)) =
      ∑ i ∈ range n, (2147483647 * (r' i &&& 1)) * 2 ^ (80 * i) :=
    sum_congr rfl fun i _ => by ring
  rw [h7, dig_sum hr' (hj.trans_le hk), dig_sum (fun i => ?_) (hj.trans_le hk)] at h6
  · rw [← h3 j (hj.trans_le hk), show r j = r' j by simp [r', hj], h6, Nat.cast_mul]
    rw [show ((2147483647 : ℕ) : ZMod P) = 0 from ZMod.natCast_self P, zero_mul]
  · have : r' i &&& 1 ≤ 1 := Nat.and_le_right
    have h8 : (2 : ℕ) ^ 80 = 1208925819614629174706176 := by norm_num
    omega

/-- The digit `k` is not zero modulo `P`. -/
def diagOk (a k : ℕ) : Bool :=
  (fun d => Bool.and (Nat.ble 1 d) (Bool.and (Nat.ble d 4294967293)
    (Bool.not (Nat.beq d 2147483647))))
    (Nat.mod (Nat.shiftRight a (Nat.mul 80 k)) 1208925819614629174706176)

/-- If `diagOk` accepts the digit `k` of a packed number, then the row does not vanish in the column
`k`. -/
theorem Packed.diag {n a k : ℕ} {v : ℕ → ZMod P} (h : Packed n 4294967293 a v) (hk : k < n)
    (h0 : diagOk a k = true) : v k ≠ 0 := by
  obtain ⟨r, h1, h2, h3⟩ := h
  have hr (j) : r j < 2 ^ 80 := (h2 j).trans_lt (by norm_num)
  have h4 : Nat.mod (Nat.shiftRight a (Nat.mul 80 k)) 1208925819614629174706176 = r k := by
    have := dig_sum hr hk
    rw [← h1, dig, ← Nat.shiftRight_eq_div_pow] at this
    exact this
  rw [diagOk, h4] at h0
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
  obtain ⟨h5, h6, h7⟩ := h0
  have h5 := Nat.le_of_ble_eq_true h5
  have h6 := Nat.le_of_ble_eq_true h6
  rw [← h3 k hk]
  intro h8
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h8
  rw [P] at hm
  have : m = 1 := by omega
  subst this
  rw [show r k = 2147483647 by omega] at h7
  exact absurd h7 (by decide)

/-! ### The test -/

open QED.Algebra.CompactCert (force force_eq rec_eq)
open QED.Algebra.RowCert (Poly)

/-- A relation: local numbers of labels with their coefficients. -/
abbrev Rel := List (ℕ × Poly)

/-- The value of a polynomial at the point `(2 ^ a, 2 ^ b)` modulo the prime: positive terms are
added to `p`, the absolute values of negative terms to `q`. -/
noncomputable def cof (a b : ℕ) (f : Poly) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun p q => Nat.mod (Nat.add p (Nat.mul 2147483646 q)) 2147483647) (fun u _ ih p q =>
    Int.rec (motive := fun _ => ℕ)
      (fun x => ih (Nat.add p
        (Nat.shiftLeft x (Nat.mod (Nat.add (Nat.mul a u.1) (Nat.mul b u.2.1)) 31))) q)
      (fun x => ih p (Nat.add q (Nat.shiftLeft (Nat.succ x)
        (Nat.mod (Nat.add (Nat.mul a u.1) (Nat.mul b u.2.1)) 31)))) u.2.2) f

/-- The packed row of a relation; only the labels with numbers below `n` enter. The label `j` has
the digit `j + 1`; `s` is the number of terms. -/
noncomputable def relSt (a b n : ℕ) (K : ℕ → ℕ → Bool) (r : Rel) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) K (fun u _ ih A s =>
    cif Nat.ble n u.1 then ih A s else force (cof a b u.2 0 0) fun c =>
      force (Nat.add A (Nat.shiftLeft c (Nat.mul 80 (Nat.succ u.1)))) fun A =>
        force (Nat.succ s) fun s => ih A s) r

/-- A store of numbers. -/
inductive Store where
  | nil
  | node (v : ℕ) (l r : Store)

/-- The number with the index `i`, or `0`. -/
noncomputable def Store.get (T : Store) : ℕ → ℕ :=
  Store.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun v _ _ gl gr i => cif Nat.beq i 0 then v
    else force (Nat.div (Nat.pred i) 2) fun j => cif Nat.beq (Nat.mod (Nat.pred i) 2) 0 then gl j
      else gr j) T

/-- Stores `v` with the index `i`, if the place exists, and goes on with `K`. -/
noncomputable def Store.ins (T : Store) (v : ℕ) : ℕ → (Store → Bool) → Bool :=
  Store.rec (motive := fun _ => ℕ → (Store → Bool) → Bool)
    (fun i K => cif Nat.beq i 0 then K (.node v .nil .nil) else K .nil)
    (fun w l r il ir i K => cif Nat.beq i 0 then K (.node v l r)
      else force (Nat.div (Nat.pred i) 2) fun j => cif Nat.beq (Nat.mod (Nat.pred i) 2) 0
        then il j fun l => K (.node w l r) else ir j fun r => K (.node w l r)) T

/-- Adds multiples of stored rows. An operation is the number `t + 2 ^ 16 c`: the row `t` times `c`.
The sum of the multipliers is `s`. -/
noncomputable def opsSt (T : Store) (K : ℕ → ℕ → Bool) (l : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) K (fun x _ ih A s =>
    force (Nat.shiftRight x 16) fun c => force (T.get (Nat.mod x 65536)) fun u =>
      force (Nat.add A (Nat.mul c u)) fun A => force (Nat.add s c) fun s => ih A s) l

/-- The digits of the sum are below `2 ^ 80`; `s` belongs to the relation, `t` to the operations. -/
def small (s t : ℕ) : Bool := Nat.ble (Nat.add (Nat.mul s 2147483648) (Nat.mul t 4294967296))
  1208925819614629174706175

/-- First `a`, then `b`. It has a name of its own, so that a comparison of terms does not evaluate
`a`. -/
noncomputable def both (a b : Bool) : Bool := cif a then b else false

/-- `both a b` is true exactly if `a` and `b` are true. -/
theorem both_eq_true {a b : Bool} : both a b = true ↔ a = true ∧ b = true := by
  cases a <;> simp [both]

/-- The end of a step: size of the digits, reduction, zeros before the digit `k`, digit `k` not
zero; then the row is stored and `next` goes on. -/
noncomputable def finish (m h o k : ℕ) (T : Store) (next : Store → Bool) (s A t : ℕ) : Bool :=
  both (small s t) (force (fold m h (fold m h A)) fun u =>
    both (lowZero o (Nat.shiftRight u 80) k) (both (diagOk u (Nat.succ k)) (T.ins u k next)))

/-- **The elimination**: `m`, `h`, `o` are the patterns of `fold` and `lowZero`. A step is a
relation and a list of operations. The step `k` must give a row with zeros at the unknowns before
`k` and a digit that is not zero at `k`. The digit `0` belongs to no unknown: it begins as `k + 1`,
so that the numbers of different steps differ in their lowest digit, which keeps the kernel's tables
fast. -/
noncomputable def run (a b n m h o : ℕ) (l : List (Rel × List ℕ)) : ℕ → Store → Bool :=
  List.rec (motive := fun _ => ℕ → Store → Bool) (fun k _ => Nat.beq k n) (fun x _ ih k T =>
    relSt a b n (fun A s => opsSt T
      (finish m h o k T (fun T => force (Nat.succ k) fun k => ih k T) s)
      x.2 A 0) x.1 (Nat.mod (Nat.succ k) 2147483648) 1) l

/-- **The test for one block** of `n` relations with `n` unknowns, with the numbers `0`, …, `n - 1`.
-/
noncomputable def test (a b n : ℕ) (l : List (Rel × List ℕ)) : Bool :=
  force (lowPat (Nat.succ n)) fun m => force (highPat (Nat.succ n)) fun h =>
    force (ones 1 n) fun o =>
    Bool.and (Nat.ble n 65536) (run a b n m h o l 0 .nil)

/-! ### Soundness -/

/-- The coefficient of the label `j` in a relation, at the point `(x, y)`. -/
def coeff {R : Type*} [CommRing R] (x y : R) (r : Rel) (j : ℕ) : R :=
  (r.map fun u => if u.1 = j then Poly.eval x y u.2 else 0).sum

/-- The point. -/
def pt (a : ℕ) : ZMod P := 2 ^ a

/-- Modulo the prime, `2 ^ e` depends only on the remainder of `e` modulo `31`. -/
theorem two_pow_mod (e : ℕ) : ((2 ^ (e % 31) : ℕ) : ZMod P) = 2 ^ e := by
  have h : (2 : ZMod P) ^ 31 = 1 := by
    have := two_pow_31
    rwa [Nat.cast_pow] at this
  conv_rhs => rw [← Nat.div_add_mod e 31, pow_add, pow_mul, h, one_pow, one_mul]
  rw [Nat.cast_pow]
  rfl

/-- The number `2147483646` is `-1` modulo the prime. -/
theorem cast_neg : ((2147483646 : ℕ) : ZMod P) = -1 := by
  have h8 : (2147483646 + 1 : ℕ) = P := by norm_num [P]
  have h7 : ((2147483646 + 1 : ℕ) : ZMod P) = 0 := by rw [h8]; exact ZMod.natCast_self P
  rw [Nat.cast_add, Nat.cast_one] at h7
  exact eq_neg_of_add_eq_zero_left h7

/-- Modulo the prime, the shift of `x` by `(a * i + b * j) % 31` places is `x` times
`pt a ^ i * pt b ^ j`. -/
theorem cast_term (a b i j x : ℕ) : ((Nat.shiftLeft x
    (Nat.mod (Nat.add (Nat.mul a i) (Nat.mul b j)) 31) : ℕ) : ZMod P) =
      x * (pt a ^ i * pt b ^ j) := by
  change ((x <<< ((a * i + b * j) % 31) : ℕ) : ZMod P) = _
  rw [Nat.shiftLeft_eq, Nat.cast_mul, two_pow_mod, pt, pt, pow_add, pow_mul, pow_mul]

/-- For the empty list of terms, `cof` is the remainder of `p + 2147483646 * q`. -/
theorem cof_nil (a b p q : ℕ) : cof a b [] p q = (p + 2147483646 * q) % 2147483647 := rfl

/-- For a term with the coefficient `x ≥ 0`, `cof` adds its value to `p`. -/
theorem cof_pos (a b i j x : ℕ) (f : Poly) (p q : ℕ) : cof a b ((i, j, .ofNat x) :: f) p q =
    cof a b f (p + Nat.shiftLeft x (Nat.mod (Nat.add (Nat.mul a i) (Nat.mul b j)) 31)) q := rfl

/-- For a term with a negative coefficient, `cof` adds the absolute value of the term to `q`. -/
theorem cof_neg (a b i j x : ℕ) (f : Poly) (p q : ℕ) : cof a b ((i, j, .negSucc x) :: f) p q =
    cof a b f p
      (q + Nat.shiftLeft (x + 1) (Nat.mod (Nat.add (Nat.mul a i) (Nat.mul b j)) 31)) := rfl

/-- The value of `cof` is less than the prime. -/
theorem cof_lt (a b : ℕ) : ∀ (f : Poly) (p q : ℕ), cof a b f p q < 2147483647
  | [], p, q => by rw [cof_nil]; exact Nat.mod_lt _ (by norm_num)
  | (i, j, .ofNat x) :: f, p, q => by rw [cof_pos]; exact cof_lt a b f _ _
  | (i, j, .negSucc x) :: f, p, q => by rw [cof_neg]; exact cof_lt a b f _ _

/-- Modulo the prime, `cof a b f p q` is `p - q` plus the value of `f` at the point
`(pt a, pt b)`. -/
theorem cof_cast (a b : ℕ) : ∀ (f : Poly) (p q : ℕ),
    ((cof a b f p q : ℕ) : ZMod P) = p - q + Poly.eval (pt a) (pt b) f
  | [], p, q => by
    have h : ((((p + 2147483646 * q) % P : ℕ)) : ZMod P) = ((p + 2147483646 * q : ℕ) : ZMod P) :=
      ZMod.natCast_mod _ _
    rw [cof_nil]
    refine h.trans ?_
    rw [Nat.cast_add, Nat.cast_mul, cast_neg]
    simp [Poly.eval]
    ring
  | (i, j, .ofNat x) :: f, p, q => by
    rw [cof_pos, cof_cast a b f, Nat.cast_add, cast_term]
    simp only [Poly.eval, List.map_cons, List.sum_cons, Int.ofNat_eq_natCast, Int.cast_natCast]
    ring
  | (i, j, .negSucc x) :: f, p, q => by
    rw [cof_neg, cof_cast a b f, Nat.cast_add, cast_term]
    simp only [Poly.eval, List.map_cons, List.sum_cons, Int.cast_negSucc]
    ring

/-- If `relSt` accepts a packed row, then `K` accepts a packed row which in the column of each
unknown is the first one plus the coefficient of the relation `r`. -/
theorem relSt_sound {a b n : ℕ} {K : ℕ → ℕ → Bool} : ∀ (r : Rel) (A s : ℕ) (v : ℕ → ZMod P),
    Packed (n + 1) (s * 2147483648) A v → relSt a b n K r A s = true → ∃ A' s' w, K A' s' = true ∧
      Packed (n + 1) (s' * 2147483648) A' w ∧
        ∀ k < n, w (k + 1) = v (k + 1) + coeff (pt a) (pt b) r k
  | [], A, s, v, h, hK => ⟨A, s, v, hK, h, fun k _ => by simp [coeff]⟩
  | u :: r, A, s, v, h, hK => by
    have h1 : (cif Nat.ble n u.1 then relSt a b n K r A s
      else force (cof a b u.2 0 0) fun c =>
        force (Nat.add A (Nat.shiftLeft c (Nat.mul 80 (Nat.succ u.1))))
        fun A => force (Nat.succ s) fun s => relSt a b n K r A s) = true := hK
    rw [rec_eq] at h1
    split_ifs at h1 with h2
    · have h2 := Nat.le_of_ble_eq_true h2
      obtain ⟨A', s', w, k1, k2, k3⟩ := relSt_sound r A s v h h1
      refine ⟨A', s', w, k1, k2, fun k hk => ?_⟩
      rw [k3 k hk]
      simp [coeff, show ¬ u.1 = k by omega]
    · have h2 : u.1 < n := not_le.1 fun h => h2 (Nat.ble_eq_true_of_le h)
      simp only [force_eq] at h1
      have h3 := cof_lt a b u.2 0 0
      have h4 := cof_cast a b u.2 0 0
      generalize cof a b u.2 0 0 = c at h1 h3 h4
      have h5 := (h.add (Packed.single (c := c) (k := u.1 + 1) (by omega))).mono
        (B' := (s + 1) * 2147483648) (by omega)
      have e1 : Nat.shiftLeft c (Nat.mul 80 (Nat.succ u.1)) = c * 2 ^ (80 * (u.1 + 1)) :=
        Nat.shiftLeft_eq _ _
      rw [← e1] at h5
      obtain ⟨A', s', w, k1, k2, k3⟩ := relSt_sound r _ _ _ h5 h1
      refine ⟨A', s', w, k1, k2, fun k hk => ?_⟩
      rw [k3 k hk]
      simp only [coeff, List.map_cons, List.sum_cons, Nat.add_right_cancel_iff, eq_comm (a := k),
        h4,
        Nat.cast_zero, sub_zero, zero_add]
      ring

/-- Without the digit `0`. -/
theorem Packed.tail {n B a : ℕ} {v : ℕ → ZMod P} (h : Packed (n + 1) B a v) (hB : B < 2 ^ 80) :
    Packed n B (Nat.shiftRight a 80) fun j => v (j + 1) := by
  obtain ⟨r, h1, h2, h3⟩ := h
  refine ⟨fun j => r (j + 1), ?_, fun j => h2 _, fun j hj => h3 _ (by omega)⟩
  change a >>> 80 = _
  have h4 : ∑ j ∈ range n, r (j + 1) * 2 ^ (80 * (j + 1)) =
      2 ^ 80 * ∑ j ∈ range n, r (j + 1) * 2 ^ (80 * j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [Nat.shiftRight_eq_div_pow, h1, sum_range_succ', h4, Nat.mul_zero, pow_zero, mul_one,
    Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ((h2 0).trans_lt hB), Nat.add_zero]

/-- What is known of the store: each number is `0` or stands for the row with its index, which is
below `k`. -/
def Good (n k : ℕ) (g : ℕ → ℕ) (U : ℕ → ℕ → ZMod P) : Prop :=
  ∀ t, g t = 0 ∨ t < k ∧ Packed n 4294967293 (g t) (U t)

/-- The empty store has the number `0` at every index. -/
theorem Store.get_nil (i : ℕ) : Store.nil.get i = 0 := rfl

/-- At a node, the index `0` gives the number of the node, an odd index continues in the left tree
and a positive even index in the right one. -/
theorem Store.get_node (v : ℕ) (l r : Store) (i : ℕ) : (Store.node v l r).get i =
    if i = 0 then v else if (i - 1) % 2 = 0 then l.get ((i - 1) / 2) else r.get ((i - 1) / 2) := by
  change (cif Nat.beq i 0 then v else force (Nat.div (Nat.pred i) 2) fun j =>
    cif Nat.beq (Nat.mod (Nat.pred i) 2) 0 then l.get j else r.get j) = _
  rw [rec_eq, force_eq, rec_eq]
  simp only [Nat.beq_eq]
  rfl

/-- If `ins` accepts, then `K` accepts a store in which each entry is the old one, or `0`, or is `v`
at the index `i`. -/
theorem Store.ins_sound (v : ℕ) : ∀ (T : Store) (i : ℕ) (K : Store → Bool), T.ins v i K = true →
    ∃ T', K T' = true ∧ ∀ t, T'.get t = T.get t ∨ T'.get t = 0 ∨ t = i ∧ T'.get t = v
  | .nil, i, K, h => by
    have h1 : (cif Nat.beq i 0 then K (.node v .nil .nil) else K .nil) = true := h
    rw [rec_eq] at h1
    split_ifs at h1 with h2
    · refine ⟨_, h1, fun t => ?_⟩
      have h2 := Nat.eq_of_beq_eq_true h2
      rw [Store.get_node]
      split_ifs with h3
      · exact Or.inr (Or.inr ⟨h3.trans h2.symm, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact ⟨_, h1, fun t => Or.inl rfl⟩
  | .node w l r, i, K, h => by
    have h1 : (cif Nat.beq i 0 then K (.node v l r) else force (Nat.div (Nat.pred i) 2) fun j =>
      cif Nat.beq (Nat.mod (Nat.pred i) 2) 0 then l.ins v j fun l => K (.node w l r)
        else r.ins v j fun r => K (.node w l r)) = true := h
    rw [rec_eq, force_eq, rec_eq] at h1
    split_ifs at h1 with h2 h3
    · refine ⟨_, h1, fun t => ?_⟩
      have h2 := Nat.eq_of_beq_eq_true h2
      rw [Store.get_node, Store.get_node]
      split_ifs with h3
      · exact Or.inr (Or.inr ⟨h3.trans h2.symm, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inl rfl
    all_goals
      have h2 : i ≠ 0 := fun h => h2 (by rw [h]; rfl)
      have h1 := h1
    · have h3 : (i - 1) % 2 = 0 := Nat.eq_of_beq_eq_true h3
      obtain ⟨l', k1, k2⟩ := Store.ins_sound v l _ _ h1
      refine ⟨_, k1, fun t => ?_⟩
      rw [Store.get_node, Store.get_node]
      split_ifs with h4 h5
      · exact Or.inl rfl
      · rcases k2 ((t - 1) / 2) with h | h | ⟨h, h'⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have h : (t - 1) / 2 = (i - 1) / 2 := h
          exact Or.inr (Or.inr ⟨by omega, h'⟩)
      · exact Or.inl rfl
    · have h3 : (i - 1) % 2 ≠ 0 := fun h => h3 (Nat.beq_eq_true_eq _ _ |>.mpr h)
      obtain ⟨r', k1, k2⟩ := Store.ins_sound v r _ _ h1
      refine ⟨_, k1, fun t => ?_⟩
      rw [Store.get_node, Store.get_node]
      split_ifs with h4 h5
      · exact Or.inl rfl
      · exact Or.inl rfl
      · rcases k2 ((t - 1) / 2) with h | h | ⟨h, h'⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have h : (t - 1) / 2 = (i - 1) / 2 := h
          exact Or.inr (Or.inr ⟨by omega, h'⟩)

/-- The test `small s t` gives `s * 2 ^ 31 + t * 2 ^ 32 < 2 ^ 80`. -/
theorem small_spec {s t : ℕ} (h : small s t = true) :
    s * 2147483648 + t * 4294967296 < 2 ^ 80 :=
  lt_of_le_of_lt (Nat.le_of_ble_eq_true h) (by norm_num)

/-- If `opsSt` accepts a packed row, then `K` accepts a packed row which is the first one plus a
combination of the stored rows. -/
theorem opsSt_sound {n k : ℕ} {T : Store} {U : ℕ → ℕ → ZMod P} (hT : Good n k T.get U)
    {K : ℕ → ℕ → Bool} : ∀ (l : List ℕ) (A s B : ℕ) (v : ℕ → ZMod P),
    Packed n (B + s * 4294967296) A v → opsSt T K l A s = true → ∃ A' s' v',
      K A' s' = true ∧ Packed n (B + s' * 4294967296) A' v' ∧ ∃ c : ℕ → ZMod P,
        ∀ j, v' j = v j + ∑ t ∈ range k, c t * U t j
  | [], A, s, B, v, h, hK => ⟨A, s, v, hK, h, 0, by simp⟩
  | x :: l, A, s, B, v, h, hK => by
    have h1 : force (Nat.shiftRight x 16) (fun c => force (T.get (Nat.mod x 65536)) fun u =>
      force (Nat.add A (Nat.mul c u)) fun A => force (Nat.add s c) fun s => opsSt T K l A s) =
        true :=
      hK
    simp only [force_eq] at h1
    generalize Nat.shiftRight x 16 = c at h1
    generalize Nat.mod x 65536 = t at h1
    rcases hT t with h2 | ⟨h2, h3⟩
    · rw [h2] at h1
      obtain ⟨A', s', v', k1, k2, c', k3⟩ := opsSt_sound hT l _ (s + c) B v
        (h.mono (by nlinarith)) h1
      exact ⟨A', s', v', k1, k2, c', k3⟩
    · have h4 := (h.add (h3.mul c)).mono (B' := B + (s + c) * 4294967296) (by nlinarith)
      obtain ⟨A', s', v', k1, k2, c', k3⟩ := opsSt_sound hT l _ (s + c) B _ h4 h1
      refine ⟨A', s', v', k1, k2, fun i => c' i + if i = t then (c : ZMod P) else 0, fun j => ?_⟩
      rw [k3 j]
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range,
        ite_eq_left h2]
      ring

/-- The rows after the elimination. -/
def Reduced (a b n : ℕ) (l : List (Rel × List ℕ)) (k : ℕ) (U : ℕ → ℕ → ZMod P) : Prop :=
  ∀ i (hi : i < l.length), (∃ c : ℕ → ZMod P, ∀ j < n, U (k + i) j =
      coeff (pt a) (pt b) l[i].1 j + ∑ t ∈ range (k + i), c t * U t j) ∧
    (∀ j < k + i, U (k + i) j = 0) ∧ U (k + i) (k + i) ≠ 0

/-- If `finish` accepts, then the digits are small, the reduced row passes the tests of the columns
before `k` and of the column `k`, and storing it succeeds. -/
theorem step_sound {m h o k s t A : ℕ} {T : Store} {K : Store → Bool}
    (H : finish m h o k T K s A t = true) :
    small s t = true ∧ lowZero o (Nat.shiftRight (fold m h (fold m h A)) 80) k = true ∧
      diagOk (fold m h (fold m h A)) (Nat.succ k) = true ∧
      T.ins (fold m h (fold m h A)) k K = true := by
  rw [finish, both_eq_true, force_eq, both_eq_true, both_eq_true] at H
  exact H

/-- The statement of `opsSt_sound` for operations that start with the sum of multipliers `0`. -/
theorem opsSt_sound₀ {n k : ℕ} {T : Store} {U : ℕ → ℕ → ZMod P} (hT : Good n k T.get U)
    {K : ℕ → ℕ → Bool} {l : List ℕ} {A B : ℕ} {v : ℕ → ZMod P} (h : Packed n B A v)
    (hK : opsSt T K l A 0 = true) : ∃ A' s' v', K A' s' = true ∧
      Packed n (B + s' * 4294967296) A' v' ∧ ∃ c : ℕ → ZMod P,
        ∀ j, v' j = v j + ∑ t ∈ range k, c t * U t j :=
  opsSt_sound hT l A 0 B v (h.mono (Nat.le_add_right _ _)) hK

/-- One step of the elimination: relation, operations, reduction, zero test, storing. -/
theorem one_step {a b n k g : ℕ} {T : Store} {U : ℕ → ℕ → ZMod P} (hT : Good (n + 1) k T.get U)
    (hg : g ≤ 2147483648) {next : Store → Bool} {r : Rel} {ops : List ℕ}
    (h : relSt a b n (fun A s => opsSt T
      (finish (lowPat (n + 1)) (highPat (n + 1)) (ones 1 n) k T next s)
      ops A 0) r g 1 = true) :
    ∃ (v : ℕ → ZMod P) (T' : Store) (c : ℕ → ZMod P), next T' = true ∧
      (∀ j < n, v (j + 1) = coeff (pt a) (pt b) r j + ∑ t ∈ range k, c t * U t (j + 1)) ∧
      (k ≤ n → ∀ j < k, v (j + 1) = 0) ∧ (k < n → v (k + 1) ≠ 0) ∧
      Good (n + 1) (k + 1) T'.get (Function.update U k v) := by
  have h0 := ((Packed.single (n := n + 1) (c := g) (k := 0) (by omega))).mono (B' := 1 * 2147483648)
    (by omega)
  rw [Nat.mul_zero, pow_zero, mul_one] at h0
  obtain ⟨p, s, w, k1, k2, k3⟩ := relSt_sound (a := a) (b := b) r g 1 _ h0 h
  obtain ⟨A, s', v, l1, l2, c, l3⟩ := opsSt_sound₀ hT k2 k1
  obtain ⟨h2, h3, h4, l1⟩ := step_sound l1
  have l4 := l2.fold₂ (small_spec h2)
  generalize fold (lowPat (n + 1)) (highPat (n + 1))
    (fold (lowPat (n + 1)) (highPat (n + 1)) A) = u at h3 h4 l1 l4
  obtain ⟨T', m1, m2⟩ := Store.ins_sound u T k _ l1
  refine ⟨v, T', c, m1, fun j hj => ?_, fun hk j hj => (l4.tail (by norm_num)).low hk h3 hj,
    fun hk => l4.diag (Nat.succ_lt_succ hk) h4, fun t => ?_⟩
  · rw [l3, k3 j hj]
    simp
  · have h5 : T.get t = 0 ∨ t < k + 1 ∧
        Packed (n + 1) 4294967293 (T.get t) (Function.update U k v t) := by
      rcases hT t with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by rwa [Function.update_of_ne h.ne]⟩
    rcases m2 t with m3 | m3 | ⟨rfl, m3⟩
    · rwa [m3]
    · exact Or.inl m3
    · exact Or.inr ⟨by omega, by rwa [m3, Function.update_self]⟩

/-- If `run` accepts the steps from the number `k` on, then they end at `n`, and the rows of these
steps have the properties `Reduced`. -/
theorem run_sound {a b n : ℕ} : ∀ (l : List (Rel × List ℕ)) (k : ℕ) (T : Store)
    (U : ℕ → ℕ → ZMod P), Good (n + 1) k T.get U →
    run a b n (lowPat (n + 1)) (highPat (n + 1)) (ones 1 n) l k T = true → k + l.length = n ∧
      ∃ U' : ℕ → ℕ → ZMod P, (∀ t < k, U' t = U t) ∧ Reduced a b n l k fun t j => U' t (j + 1)
  | [], k, T, U, _, h =>
    ⟨Nat.eq_of_beq_eq_true h, U, fun _ _ => rfl, fun i hi => absurd hi (by simp)⟩
  | x :: l, k, T, U, hT, h => by
    obtain ⟨v, T', c, m1, l3, l4, l5, hT'⟩ := one_step (next := fun T => force (Nat.succ k) fun k =>
      run a b n (lowPat (n + 1)) (highPat (n + 1)) (ones 1 n) l k T) hT
      (Nat.mod_lt (Nat.succ k) (show 0 < 2147483648 by norm_num)).le h
    rw [force_eq] at m1
    obtain ⟨n1, U', n2, n3⟩ := run_sound l (k + 1) T' _ hT' m1
    have hkn : k < n := by omega
    have e0 : U' k = v := by rw [n2 k (by omega), Function.update_self]
    have e1 (t : ℕ) (ht : t < k) : U' t = U t := by
      rw [n2 t (by omega), Function.update_of_ne ht.ne]
    refine ⟨by rw [List.length_cons]; omega, U', e1, fun i hi => ?_⟩
    rcases i with _ | i
    · simp only [Nat.add_zero, List.getElem_cons_zero, e0]
      refine ⟨⟨c, fun j hj => ?_⟩, l4 hkn.le, l5 hkn⟩
      rw [l3 j hj]
      exact congrArg _ (sum_congr rfl fun t ht => by rw [e1 t (mem_range.1 ht)])
    · have h5 := n3 i (by simpa using hi)
      rw [show k + (i + 1) = k + 1 + i by omega]
      simpa only [List.getElem_cons_succ] using h5

/-- **An accepted elimination proves that the matrix of the block is regular** at the point
`(2 ^ a, 2 ^ b)` modulo the prime. -/
theorem test_sound {a b n : ℕ} {l : List (Rel × List ℕ)} (h : test a b n l = true) :
    ∃ hn : l.length = n, (Matrix.of fun i j : Fin n =>
      coeff (pt a) (pt b) (l[i.1]'(hn ▸ i.2)).1 j).det ≠ 0 := by
  simp only [test, force_eq, Bool.and_eq_true] at h
  obtain ⟨h1, U, -, h2⟩ := run_sound l 0 .nil (fun _ _ => 0) (fun t => Or.inl rfl) h.2
  have hn : l.length = n := by omega
  refine ⟨hn, ?_⟩
  have h6 (i : Fin n) := h2 i.1 (hn ▸ i.2)
  choose c h3 using fun i => (h6 i).1
  have h4 := fun i => (h6 i).2.1
  have h5 := fun i => (h6 i).2.2
  simp only [Nat.zero_add] at h3 h4 h5
  refine det_ne_zero_of_steps _ (Matrix.of fun i j : Fin n => U i (j + 1))
    (Matrix.of fun i t : Fin n => if t < i then c i t else 0) (fun k t hkt => ?_) (fun k j => ?_)
    (fun k j hj => h4 k j hj) h5
  · simp [not_lt.2 hkt]
  · simp only [Matrix.of_apply]
    rw [h3 k j j.2]
    congr 1
    have h7 : ∑ t ∈ range k.1, c k t * U t (j + 1) =
        ∑ t ∈ range n, (if t < k.1 then c k t else 0) * U t (j + 1) := by
      refine sum_subset_zero_on_sdiff (range_subset_range.2 k.2.le) (fun t ht => ?_) fun t ht => ?_
      · rw [ite_eq_right fun h => (mem_sdiff.1 ht).2 (mem_range.2 h), zero_mul]
      · rw [ite_eq_left (mem_range.1 ht)]
    rw [h7, ← Fin.sum_univ_eq_sum_range (fun t => (if t < k.1 then c k t else 0) * U t (j + 1)) n]
    rfl

end QED.Algebra.RatCert.Elim

end

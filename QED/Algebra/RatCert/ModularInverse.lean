/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.NumberLanes
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# A stored inverse of a sparse matrix modulo `q`

The row `i` of a matrix `A` with `N` rows and columns is given by its entries that are not zero: the
entry `p` stands in the column `col p`, and it is the natural number `val p` modulo `q`. The inverse
modulo `q` is stored with one number `Y j` for each row, with `s` bits for each entry. For the row
`i` of `A` the kernel adds the stored rows, each times its entry of `A` modulo `q`. The sum is one
number with `N` lanes of `s` bits. It must be `2 ^ (s i)` plus `q` times a number with small lanes,
and then each lane is `1` or `0` modulo `q`. This takes one product of a small number with a stored
row for each entry of `A`, and no division lane by lane.

`exists_modular_inverse` is the result: `A` has an inverse modulo `q`. `storedRow` reads the rows
`Y j` from a short list of long numbers, which is faster for the kernel than a tree with one number
for each row.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset

noncomputable section

/-- The sizes of the test: rows, bits of a packedLane, bits of an entry of the inverse, bits of a
quotient, and the modulus. -/
structure InverseSizes where
  N : ℕ
  s : ℕ
  b : ℕ
  t : ℕ
  q : ℕ

/-- The row `j` of a stored matrix, from numbers with 64 rows of `L` bits each. -/
def storedRow (L : ℕ) (Y : List ℕ) (j : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (numberAt Y (Nat.shiftRight j (nat_lit 6)))
    (Nat.mul L (Nat.land j (nat_lit 63)))) (twoPow L)

/-- The sum of the rows `Y (col p)`, each times `val p` modulo `q`, for the entries `p < n`. -/
def rowCombination (q : ℕ) (Y : ℕ → ℕ) (n : ℕ) (col val : ℕ → ℕ) : ℕ :=
  Nat.rec (nat_lit 0) (fun p r => Nat.add (Nat.mul (Nat.mod (val p) q) (Y (col p))) r) n

/-- The columns of the entries `p < n` are below `N`. -/
def columnsBelow (N n : ℕ) (col : ℕ → ℕ) : Bool :=
  Nat.rec true (fun p r => lazyAnd (Nat.ble (Nat.succ (col p)) N) r) n

/-- The number `S` is `2 ^ (s i)` plus `q` times a number with `N` lanes of `s` bits, and only the
first `t` bits of each lane are used. -/
def unitLanes (N s t q i S : ℕ) : Bool :=
  evalFirst (Nat.div (Nat.sub S (twoPow (Nat.mul s i))) q) fun R =>
    lazyAnd (Nat.beq (Nat.add (Nat.mul q R) (twoPow (Nat.mul s i))) S) (lanesBelow N s t R)

/-- The test of the row `i` with `n` entries. -/
def checkInverseRow (c : InverseSizes) (Y : ℕ → ℕ) (i n : ℕ) (col val : ℕ → ℕ) : Bool :=
  InverseSizes.rec (fun N s _ t q => lazyAnd (columnsBelow N n col) (lazyAnd (Nat.ble n N)
    (evalFirst (rowCombination q Y n col val) (unitLanes N s t q i)))) c

/-- The test of the sizes: no carry from one lane to the next one. -/
def checkInverseSizes (c : InverseSizes) : Bool :=
  lazyAnd (Nat.ble c.b c.s) (lazyAnd (Nat.ble c.t c.s) (lazyAnd (Nat.ble (nat_lit 2) c.q) (lazyAnd
    (Nat.ble (Nat.mul (Nat.mul c.N c.q) (twoPow c.b)) (twoPow c.s))
    (Nat.ble (Nat.mul c.q (twoPow c.t)) (twoPow c.s)))))

/-- The entries of the inverse fit into their lanes. -/
def checkInverseLanes (c : InverseSizes) (Y : ℕ → ℕ) : Bool :=
  Nat.rec true (fun j r => lazyAnd (lanesBelow c.N c.s c.b (Y j)) r) c.N

/-! ### The rows -/

/-- The columns of a tested row. -/
private theorem lt_of_columnsBelow {N : ℕ} {col : ℕ → ℕ} : ∀ {n : ℕ},
    columnsBelow N n col = true → ∀ p < n, col p < N
  | n + 1, h, p, hp => by
    have h1 : lazyAnd (Nat.ble (col n + 1) N) (columnsBelow N n col) = true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
    exacts [lt_of_columnsBelow h1.2 p hp, Nat.le_of_ble_eq_true h1.1]

/-- The combination of the stored rows is a sum. -/
private theorem rowCombination_eq (q : ℕ) (Y : ℕ → ℕ) (col val : ℕ → ℕ) : ∀ n : ℕ,
    rowCombination q Y n col val = ∑ p ∈ range n, val p % q * Y (col p)
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, ← rowCombination_eq q Y col val n]
    exact Nat.add_comm _ _

/-- **One tested row.** Each lane of the sum is `1` or `0` modulo `q`. -/
private theorem row_of_check {c : InverseSizes} {Y : ℕ → ℕ} (hc : checkInverseSizes c = true)
    (hY : ∀ j < c.N, lanesBelow c.N c.s c.b (Y j) = true) {i n : ℕ} (hi : i < c.N)
    {col val : ℕ → ℕ} (h : checkInverseRow c Y i n col val = true) :
    (∀ p < n, col p < c.N) ∧ ∀ k < c.N,
      ∑ p ∈ range n, (val p : ZMod c.q) * (packedLane c.s (Y (col p)) k : ZMod c.q) =
        if i = k then 1 else 0 := by
  obtain ⟨N, s, b, t, q⟩ := c
  simp only [checkInverseSizes, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨hb, ht, hq, hB, hT⟩ := hc
  change N * q * 2 ^ b ≤ 2 ^ s at hB
  change q * 2 ^ t ≤ 2 ^ s at hT
  simp only [checkInverseRow, lazyAnd_eq, Bool.and_eq_true, evalFirst_eq, unitLanes] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  replace h2 := Nat.le_of_ble_eq_true h2
  replace h1 := lt_of_columnsBelow h1
  simp only at hY hi h3 h4 ⊢
  refine ⟨h1, ?_⟩
  have hY' (j) (hj : j < N) := lane_lt_of_lanesBelow hb (hY j hj)
  set S := rowCombination q Y n col val with hS
  set R := Nat.div (Nat.sub S (twoPow (Nat.mul s i))) q
  have h5 := lane_lt_of_lanesBelow ht h4
  have h6 : q * R + 2 ^ (s * i) = S := Nat.eq_of_beq_eq_true h3
  have h7 : S = ∑ k ∈ range N, (∑ p ∈ range n, val p % q * packedLane s (Y (col p)) k) *
      2 ^ (s * k) := by
    rw [hS, rowCombination_eq]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Nat.mul_assoc]
    rw [← Finset.mul_sum, sum_packedLane s N (hY' _ (h1 p (mem_range.1 hp))).1]
  have h8 : q * R + 2 ^ (s * i) =
      ∑ k ∈ range N, (q * packedLane s R k + if i = k then 1 else 0) * 2 ^ (s * k) := by
    simp only [add_mul, Finset.sum_add_distrib, Nat.mul_assoc, ite_mul, Nat.one_mul, Nat.zero_mul]
    rw [← Finset.mul_sum, sum_packedLane s N h5.1, Finset.sum_ite_eq, ite_eq_left (mem_range.2 hi)]
  intro k hk
  have h9 := lanes_eq (fun k hk => ?_) (fun k hk => ?_) (h7.symm.trans (h6.symm.trans h8)) k hk
  · have h10 := congrArg (Nat.cast : ℕ → ZMod q) h9
    push_cast [ZMod.natCast_mod] at h10
    simpa using h10
  · have h10 (p) (hp : p ∈ range n) : val p % q * packedLane s (Y (col p)) k ≤ q * 2 ^ b - 1 := by
      have h11 : (val p % q + 1) * (packedLane s (Y (col p)) k + 1) ≤ q * 2 ^ b :=
        Nat.mul_le_mul (Nat.mod_lt _ (Nat.zero_lt_of_lt hq))
          ((hY' _ (h1 p (mem_range.1 hp))).2 k hk)
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h11
      omega
    have h11 := Finset.sum_le_card_nsmul _ _ _ h10
    rw [card_range, smul_eq_mul] at h11
    have h12 : 0 < q * 2 ^ b := Nat.mul_pos (Nat.zero_lt_of_lt hq) (Nat.two_pow_pos b)
    have h13 : N * (q * 2 ^ b - 1) < N * (q * 2 ^ b) :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt h12 Nat.one_pos) (Nat.zero_lt_of_lt hi)
    rw [← Nat.mul_assoc N q] at h13
    exact (h11.trans (Nat.mul_le_mul_right _ h2)).trans_lt (h13.trans_le hB)
  · have h10 := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (h5.2 k hk))
    rw [Nat.mul_succ] at h10
    split_ifs <;> omega

/-- **The matrix has an inverse modulo `q`**, if the tests accept the stored rows `Y` and each row
of the matrix. The entry `(i, j)` of the matrix is modulo `q` the sum of the numbers `val i p` with
the column `j`. -/
theorem exists_modular_inverse {c : InverseSizes} {Y : ℕ → ℕ} (hc : checkInverseSizes c = true)
    (hY : checkInverseLanes c Y = true) {n : ℕ → ℕ} {col val : ℕ → ℕ → ℕ}
    (h : ∀ i < c.N, checkInverseRow c Y i (n i) (col i) (val i) = true)
    {A : Matrix (Fin c.N) (Fin c.N) ℤ}
    (hA : ∀ i j, (A i j : ZMod c.q) =
      ∑ p ∈ range (n i), if col i p = j then (val i p : ZMod c.q) else 0) :
    ∃ B : Matrix (Fin c.N) (Fin c.N) ℤ, ∀ i k,
      ((∑ j, A i j * B j k : ℤ) : ZMod c.q) = if i = k then 1 else 0 := by
  have h1 : ∀ m, Nat.rec true (fun j r => lazyAnd (lanesBelow c.N c.s c.b (Y j)) r) m = true →
      ∀ j < m, lanesBelow c.N c.s c.b (Y j) = true := by
    intro m
    induction m with
    | zero => exact fun _ j hj => absurd hj j.not_lt_zero
    | succ m ih =>
      intro h j hj
      simp only [lazyAnd_eq, Bool.and_eq_true] at h ih
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      exacts [ih h.2 j hj, h.1]
  refine ⟨.of fun j k => packedLane c.s (Y j) k, fun i k => ?_⟩
  obtain ⟨h2, h3⟩ := row_of_check hc (h1 c.N hY) i.2 (h i i.2)
  have h4 := h3 k k.2
  simp only [Fin.val_inj] at h4
  rw [← h4]
  push_cast
  simp only [hA, Finset.sum_mul, Matrix.of_apply, Int.cast_natCast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_eq_single ⟨col i p, h2 p (mem_range.1 hp)⟩]
  · simp
  · intro j _ hj
    rw [ite_eq_right fun h5 => hj (Fin.ext h5.symm), zero_mul]
  · simp

end

end QED.Algebra.RatCert.Replay

end

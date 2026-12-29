/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LimitRow
public import QED.Algebra.RatCert.ModularInverse
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The matrix of the stored numerators is invertible modulo `q`

The rows of a matrix of polynomials are stored as `LimitRow`. At the point `z = 2 ^ w` the bits of
an entry are its value, up to an offset that is the same for the whole row. If `2 ^ w` is `z₀`
modulo `q` for each row, then the test of `ModularInverse` needs only one reduction modulo `q` for
each entry. The result is that the values of the numerators at `z₀` have an inverse modulo `q`, and
so the determinant of the matrix is not zero (`det_numerator_ne_zero`).
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Polynomial Finset

noncomputable section

/-- The entry `p` of a row at the point `2 ^ w`, modulo `q` and without a negative number: its bits,
and the offset of its digits is subtracted. The bits `h` have the places of the entries. -/
def entryResidue (h x q p : ℕ) : ℕ :=
  evalFirst (bitField h (Nat.add (Nat.mul (nat_lit 96) p) (nat_lit 16)) (nat_lit 16)) fun w =>
  evalFirst (bitField h (Nat.add (Nat.mul (nat_lit 96) p) (nat_lit 32)) (nat_lit 16)) fun nz =>
    Nat.add (bitField x (bitField h (Nat.add (Nat.mul (nat_lit 96) p) (nat_lit 64)) (nat_lit 32))
      (Nat.mul w nz)) (Nat.sub q (Nat.mod (copies (twoPow (Nat.pred w)) w nz) q))

/-- The widths `w` of the entries `p < n` are not zero, and all points `2 ^ w` are `z₀` modulo `q`.
-/
def checkWidths (h q z₀ n : ℕ) : Bool := Nat.rec true (fun p s => evalFirst
  (bitField h (Nat.add (Nat.mul (nat_lit 96) p) (nat_lit 16)) (nat_lit 16)) fun w =>
    lazyAnd (Nat.ble (nat_lit 1) w) (lazyAnd (Nat.beq (Nat.mod (twoPow w) q) z₀) s)) n

/-- The test of the row `i` of the matrix with the stored inverse `Y`, at the point `z₀`. -/
def checkLimitRow (c : InverseSizes) (Y : ℕ → ℕ) (z₀ i : ℕ) (r : LimitRow) : Bool :=
  LimitRow.rec (fun n h x _ _ => lazyAnd (checkWidths h c.q z₀ n)
    (checkInverseRow c Y i n (fun p => bitField h (Nat.mul (nat_lit 96) p) (nat_lit 16))
      (entryResidue h x c.q))) r

/-- The test of the rows `a, …, a + n - 1`. -/
def checkLimitRows (c : InverseSizes) (Y : ℕ → ℕ) (z₀ : ℕ) (r : ℕ → LimitRow) (a n : ℕ) : Bool :=
  Nat.rec true (fun i s => lazyAnd (checkLimitRow c Y z₀ (Nat.add a i) (r (Nat.add a i))) s) n

/-- Each row of an accepted interval is accepted. -/
theorem checkLimitRow_of_rows {c : InverseSizes} {Y : ℕ → ℕ} {z₀ : ℕ} {r : ℕ → LimitRow} {a : ℕ} :
    ∀ {n : ℕ}, checkLimitRows c Y z₀ r a n = true → ∀ i, a ≤ i → i < a + n →
      checkLimitRow c Y z₀ i (r i) = true
  | 0, _, i, h1, h2 => absurd h2 (by omega)
  | n + 1, h, i, h1, h2 => by
    have h3 : lazyAnd (checkLimitRow c Y z₀ (a + n) (r (a + n))) (checkLimitRows c Y z₀ r a n) =
        true := h
    rw [lazyAnd_eq, Bool.and_eq_true] at h3
    rcases Nat.lt_or_ge i (a + n) with h4 | h4
    · exact checkLimitRow_of_rows h3.2 i h1 h4
    · exact (show i = a + n by omega) ▸ h3.1

/-- The meaning of `checkWidths`. -/
private theorem width_of_check {r : LimitRow} {q z₀ : ℕ} : ∀ {n : ℕ},
    checkWidths r.h q z₀ n = true → ∀ p < n, 1 ≤ r.width p ∧ 2 ^ r.width p % q = z₀
  | 0, _, p, hp => absurd hp p.not_lt_zero
  | n + 1, h, p, hp => by
    have h1 : evalFirst (r.width n) (fun w => lazyAnd (Nat.ble 1 w)
        (lazyAnd (Nat.beq (2 ^ w % q) z₀) (checkWidths r.h q z₀ n))) = true := h
    rw [evalFirst_eq, lazyAnd_eq, lazyAnd_eq, Bool.and_eq_true, Bool.and_eq_true] at h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
    · exact width_of_check h1.2.2 p hp
    · exact ⟨Nat.le_of_ble_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2.1⟩

/-- The value of an entry at `z = 2 ^ w`: the bits of the entry minus the offset. -/
private theorem entry_eval (r : LimitRow) (p : ℕ) (hw : 1 ≤ r.width p) :
    (r.entry p).eval ((2 : ℤ) ^ r.width p) =
      (bitField r.x (r.start p) (r.width p * r.places p) : ℕ) -
        (copies (2 ^ (r.width p - 1)) (r.width p) (r.places p) : ℕ) := by
  rw [LimitRow.entry]
  generalize r.width p = w at hw ⊢
  generalize r.places p = nz
  generalize r.start p = o
  have h0 : bitField r.x o (w * nz) < 2 ^ (w * nz) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [repEq _ _ _ (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.sub_lt hw Nat.one_pos)),
    ← sum_packedLane w nz h0]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_mul, Finset.sum_sub_distrib]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun b hb => ?_
    rw [← pow_mul]
    congr 1
    have h1 : packedLane w (bitField r.x o (w * nz)) b = bitField r.x (o + w * b) w := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      change (packedLane w (r.x >>> o % 2 ^ (w * nz)) b).testBit j =
        (r.x >>> (o + w * b) % 2 ^ w).testBit j
      rw [packedLane, ← Nat.shiftRight_eq_div_pow]
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hj : j < w
      · have h2 : w * b + j < w * nz := by
          have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt (mem_range.1 hb))
          rw [Nat.mul_succ] at this
          omega
        simp only [hj, h2, decide_true, Bool.true_and, Nat.add_assoc]
      · simp [hj]
    exact_mod_cast h1.symm
  · exact Finset.sum_congr rfl fun b _ => by rw [← pow_mul]

/-- A difference modulo `q` as a natural number. -/
private theorem cast_sub_eq {q : ℕ} (hq : 0 < q) (u v : ℕ) :
    (((u : ℤ) - (v : ℤ) : ℤ) : ZMod q) = ((u + (q - v % q) : ℕ) : ZMod q) := by
  have h : v % q ≤ q := (Nat.mod_lt _ hq).le
  push_cast [Nat.cast_sub h]
  simp [sub_eq_add_neg]

/-- **The values of the numerators at `z₀` have an inverse modulo `q`**, if the tests accept the
stored rows `Y` and each row of the matrix. -/
private theorem exists_modular_inverse_numerator {c : InverseSizes} {Y : ℕ → ℕ}
    (hc : checkInverseSizes c = true) (hY : checkInverseLanes c Y = true) {z₀ : ℕ}
    {r : ℕ → LimitRow} (h : ∀ i < c.N, checkLimitRow c Y z₀ i (r i) = true) :
    ∃ B : Matrix (Fin c.N) (Fin c.N) ℤ, ∀ i k : Fin c.N,
      ((∑ j : Fin c.N, ((r i).numerator j).eval (z₀ : ℤ) * B j k : ℤ) : ZMod c.q) =
        if i = k then 1 else 0 := by
  have hq : 0 < c.q := by
    simp only [checkInverseSizes, lazyAnd_eq, Bool.and_eq_true] at hc
    exact Nat.zero_lt_of_lt (Nat.le_of_ble_eq_true hc.2.2.1)
  have h1 (i) (hi : i < c.N) : checkWidths (r i).h c.q z₀ (r i).n = true ∧
      checkInverseRow c Y i (r i).n (r i).column (entryResidue (r i).h (r i).x c.q) = true := by
    have h2 : lazyAnd (checkWidths (r i).h c.q z₀ (r i).n) (checkInverseRow c Y i (r i).n
      (r i).column (entryResidue (r i).h (r i).x c.q)) = true := h i hi
    rwa [lazyAnd_eq, Bool.and_eq_true] at h2
  refine exists_modular_inverse hc hY (n := fun i => (r i).n) (col := fun i => (r i).column)
    (val := fun i => entryResidue (r i).h (r i).x c.q) (fun i hi => (h1 i hi).2)
    (A := .of fun i j => ((r i).numerator j).eval (z₀ : ℤ)) fun i j => ?_
  simp only [Matrix.of_apply]
  rw [LimitRow.numerator, eval_finsetSum]
  push_cast
  refine Finset.sum_congr rfl fun p hp => ?_
  split_ifs
  · obtain ⟨h2, h3⟩ := width_of_check (h1 i i.2).1 p (mem_range.1 hp)
    have h4 : ((z₀ : ℤ) : ZMod c.q) = ((2 ^ (r i).width p : ℤ) : ZMod c.q) := by
      rw [← h3]
      simp
    have h5 (f : ℤ[X]) : ((f.eval (z₀ : ℤ) : ℤ) : ZMod c.q) =
        (f.eval ((2 : ℤ) ^ (r i).width p) : ℤ) := by
      have h6 (y : ℤ) : ((f.eval y : ℤ) : ZMod c.q) =
          (f.map (Int.castRingHom _)).eval (y : ZMod c.q) :=
        (eval_intCast_map (Int.castRingHom (ZMod c.q)) f y).symm
      rw [h6, h6, h4]
    have h6 : entryResidue (r i).h (r i).x c.q p =
        bitField (r i).x ((r i).start p) ((r i).width p * (r i).places p) +
          (c.q - copies (2 ^ ((r i).width p - 1)) ((r i).width p) ((r i).places p) % c.q) := by
      rw [entryResidue, evalFirst_eq, evalFirst_eq]
      rfl
    rw [h5, entry_eval _ _ h2, h6]
    exact cast_sub_eq hq _ _
  · simp

/-- **The determinant of the matrix of the numerators is not zero**, if the tests accept the stored
rows `Y` and each row of the matrix. -/
theorem det_numerator_ne_zero {c : InverseSizes} {Y : ℕ → ℕ} (hc : checkInverseSizes c = true)
    (hq : 1 < c.q) (hY : checkInverseLanes c Y = true) {z₀ : ℕ} {r : ℕ → LimitRow}
    (h : ∀ i < c.N, checkLimitRow c Y z₀ i (r i) = true) :
    (Matrix.of fun i k : Fin c.N => (r i).numerator k).det ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_modular_inverse_numerator hc hY h
  have : Fact (1 < c.q) := ⟨hq⟩
  set φ : ℤ[X] →+* ZMod c.q := (Int.castRingHom _).comp (evalRingHom (z₀ : ℤ)) with hφ
  have h1 : φ.mapMatrix (Matrix.of fun i k : Fin c.N => (r i).numerator k) *
      (Int.castRingHom (ZMod c.q)).mapMatrix B = 1 := by
    ext i k
    rw [Matrix.one_apply, ← hB i k, Matrix.mul_apply]
    push_cast
    rfl
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, ← RingHom.map_det, h0, map_zero, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

end

end QED.Algebra.RatCert.Replay

end

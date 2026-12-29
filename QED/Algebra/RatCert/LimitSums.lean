/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.CoefficientResidue
public import QED.Algebra.RatCert.CommonFactor
import all QED.Algebra.RatCert.BlockValues
import all QED.Algebra.RatCert.StoredBlock

/-!
# The limits of a row at one point

The limits of the products of a row with the new columns are polynomials in `z` over one
denominator. The kernel puts their values at `z = 2 ^ B` into lanes of `B nz` bits, one lane for
each column.
`limitSum_eq` is this statement, for a row that passes the test `checkLimitPlaces`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset Polynomial

/-- **The test of the places** for the limits: the columns increase, and the entries fit into their
places. -/
noncomputable def checkLimitPlaces (B nz : Nat) (Y : LimitRow) : Bool :=
  LimitRow.rec (fun n h _ _ _ => Nat.rec true (fun p s =>
    evalFirst (bitField h (Nat.mul (nat_lit 96) p) (nat_lit 96)) fun c =>
    evalFirst (bitField c (nat_lit 16) (nat_lit 16)) fun w =>
    evalFirst (bitField c (nat_lit 32) (nat_lit 16)) fun z =>
      lazyAnd (Nat.ble (nat_lit 1) w) (lazyAnd (Nat.ble w B) (lazyAnd (Nat.ble (nat_lit 1) z)
        (lazyAnd (Nat.ble z nz) (lazyAnd (Bool.rec (Nat.ble
          (Nat.succ (bitField h (Nat.mul (nat_lit 96) (Nat.pred p)) (nat_lit 16)))
            (Nat.mod c (nat_lit 65536))) true (Nat.beq p (nat_lit 0))) s))))) n) Y

/-- The numbers of an entry are read from its 96 bits. -/
private theorem entry_fields (Y : LimitRow) (p : ℕ) :
    bitField Y.h (96 * p) 96 % 65536 = Y.column p ∧
    bitField (bitField Y.h (96 * p) 96) 16 16 = Y.width p ∧
    bitField (bitField Y.h (96 * p) 96) 32 16 = Y.places p ∧
    bitField Y.h (96 * p) 96 >>> 64 = Y.start p := by
  refine ⟨?_, bitField_bitField _ _ _ _ _ (by norm_num), bitField_bitField _ _ _ _ _ (by norm_num),
    ?_⟩
  · exact bitField_bitField Y.h (96 * p) 96 0 16 (by norm_num)
  · refine Eq.trans ?_ (bitField_bitField Y.h (96 * p) 96 64 32 (by norm_num))
    have h1 : bitField Y.h (96 * p) 96 >>> 64 < 2 ^ 32 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    exact (Nat.mod_eq_of_lt h1).symm

/-- The entry `p` fits into its places. -/
private structure EntryPlaces (B nz : ℕ) (Y : LimitRow) (p : ℕ) : Prop where
  width_pos : 1 ≤ Y.width p
  width_le : Y.width p ≤ B
  places_pos : 1 ≤ Y.places p
  places_le : Y.places p ≤ nz

/-- The meaning of the test of the places. -/
private theorem places_of_check {B nz : ℕ} {Y : LimitRow} (h : checkLimitPlaces B nz Y = true) :
    (∀ p < Y.n, EntryPlaces B nz Y p) ∧ ∀ p < Y.n, ∀ q < p, Y.column q < Y.column p := by
  have h1 : ∀ p < Y.n, EntryPlaces B nz Y p ∧ (p = 0 ∨ Y.column (p - 1) < Y.column p) := by
    refine forall_of_rec (fun p s h1 => ?_) h
    simp only [evalFirst_eq, lazyAnd_eq, Bool.and_eq_true] at h1
    obtain ⟨h3, h4, h5, h6, h7, h8⟩ := h1
    obtain ⟨h9, h10, h11, -⟩ := entry_fields Y p
    refine ⟨h8, ⟨h10 ▸ Nat.le_of_ble_eq_true h3, h10 ▸ Nat.le_of_ble_eq_true h4,
      h11 ▸ Nat.le_of_ble_eq_true h5, h11 ▸ Nat.le_of_ble_eq_true h6⟩, ?_⟩
    rcases h12 : Nat.beq p 0 with _ | _
    · simp only [h12] at h7
      exact .inr (h9 ▸ Nat.le_of_ble_eq_true h7)
    · exact .inl (Nat.eq_of_beq_eq_true h12)
  refine ⟨fun p hp => (h1 p hp).1, fun p hp => ?_⟩
  induction p with
  | zero => exact fun q hq => absurd hq q.not_lt_zero
  | succ p ih =>
    intro q hq
    have h2 := (h1 (p + 1) hp).2.resolve_left (Nat.succ_ne_zero p)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · exact (ih (Nat.lt_of_succ_lt hp) q hq).trans h2
    · exact h2

/-- The number that the kernel computes for the entry `p`, and its offset. -/
private noncomputable def entryValue (B : ℕ) (Y : LimitRow) (p : ℕ) : ℕ :=
  blockValue B (Y.places p) (Y.width p) (Y.places p) 1
    (bitField Y.x (Y.start p) (Y.width p * Y.places p)) 0
/-- The offset of these digits. -/
private noncomputable def entryBias (B : ℕ) (Y : LimitRow) (p : ℕ) : ℕ :=
  blockBias ⟨B, Y.places p⟩ (Y.width p) (Y.places p) 1

/-- An entry is a row of digits. -/
theorem LimitRow.entry_eq_digitRow (Y : LimitRow) (p : ℕ) : Y.entry p =
    digitRow (Y.width p) (Y.places p) (bitField Y.x (Y.start p) (Y.width p * Y.places p)) 0 := by
  refine Finset.sum_congr rfl fun b hb => ?_
  have h : packedLane (Y.width p) (bitField Y.x (Y.start p) (Y.width p * Y.places p))
      (Y.places p * 0 + b) = bitField Y.x (Y.start p + Y.width p * b) (Y.width p) := by
    rw [← bitField_bitField Y.x (Y.start p) (Y.width p * Y.places p) (Y.width p * b),
      packedLane, ← Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.zero_add]
    · rfl
    · rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (mem_range.1 hb)
  rw [h]

/-- They fit into a lane, and their difference is the value of the entry. -/
private theorem entryValue_eq {B nz : ℕ} {Y : LimitRow} {p : ℕ} (h : EntryPlaces B nz Y p) :
    entryValue B Y p < 2 ^ (B * nz) ∧ entryBias B Y p < 2 ^ (B * nz) ∧
      (entryValue B Y p : ℤ) - entryBias B Y p = (Y.entry p).eval ((2 ^ B : ℕ) : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : 2 ^ (B * Y.places p * 1) ≤ 2 ^ (B * nz) := by
    rw [Nat.mul_one]
    exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left B h4)
  have hy : bitField Y.x (Y.start p) (Y.width p * Y.places p) <
      2 ^ (Y.width p * (Y.places p * 1)) := by
    rw [Nat.mul_one]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have h6 : Y.places p * 1 ≤ 2 ^ 20 := by
    have : Y.places p < 2 ^ 16 := Nat.mod_lt _ (Nat.two_pow_pos _)
    omega
  refine ⟨?_, (blockBias_lt _ _ _ _ _).trans_le h5, ?_⟩
  · refine lt_of_lt_of_le ?_ h5
    change spreadBlock ⟨B, Y.places p⟩ ⟨Y.width p, Y.places p, _, levels 1, _⟩ + 0 < _
    refine (spreadBlock_eq le_rfl h2 hy h6 h3).trans_lt ?_
    rw [Finset.sum_range_one]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    exact pack_lt fun i _ => (readDigit_lt _ _ _).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two h2)
  · have h7 := blockValue_sub_bias h1 h2 h3 le_rfl h6 hy 0
    rw [Nat.cast_zero, add_zero, Finset.sum_range_one, Nat.mul_zero, pow_zero, mul_one] at h7
    rw [Y.entry_eq_digitRow]
    exact h7

/-- The first `n` steps of the sum. -/
private noncomputable def limitLoop (k0 N B F h y : ℕ) (r : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) r (fun p ih s1 s2 =>
    evalFirst (bitField h (Nat.mul (nat_lit 96) p) (nat_lit 96)) fun c =>
    evalFirst (Nat.mod c (nat_lit 65536)) fun k => Bool.rec (ih s1 s2) (Bool.rec
      (evalFirst (Nat.mul F (Nat.sub k k0)) fun u =>
        evalFirst (bitField c (nat_lit 16) (nat_lit 16)) fun w =>
        evalFirst (bitField c (nat_lit 32) (nat_lit 16)) fun nz =>
        evalFirst (Nat.add s1 (Nat.shiftLeft (blockValue B nz w nz (nat_lit 1) (bitField y
          (Nat.shiftRight c (nat_lit 64)) (Nat.mul w nz)) (nat_lit 0)) u)) fun s1 =>
        evalFirst (Nat.add s2 (Nat.shiftLeft (blockBias ⟨B, nz⟩ w nz (nat_lit 1)) u)) fun s2 =>
          ih s1 s2) (ih s1 s2) (Nat.ble (Nat.add k0 N) k)) (Nat.ble k0 k)) n

/-- One more step of the sum. -/
private theorem limitLoop_succ (k0 N B F : ℕ) (Y : LimitRow) (r : ℕ → ℕ → Bool) (n s1 s2 : ℕ) :
    limitLoop k0 N B F Y.h Y.x r (n + 1) s1 s2 =
      if k0 ≤ Y.column n ∧ Y.column n < k0 + N then limitLoop k0 N B F Y.h Y.x r n
        (s1 + entryValue B Y n * 2 ^ (F * (Y.column n - k0)))
        (s2 + entryBias B Y n * 2 ^ (F * (Y.column n - k0)))
      else limitLoop k0 N B F Y.h Y.x r n s1 s2 := by
  obtain ⟨h9, h10, h11, h12⟩ := entry_fields Y n
  have h1 : limitLoop k0 N B F Y.h Y.x r (n + 1) s1 s2 =
      Bool.rec (limitLoop k0 N B F Y.h Y.x r n s1 s2) (Bool.rec (limitLoop k0 N B F Y.h Y.x r n
        (s1 + entryValue B Y n <<< (F * (Y.column n - k0)))
        (s2 + entryBias B Y n <<< (F * (Y.column n - k0)))) (limitLoop k0 N B F Y.h Y.x r n s1 s2)
          (Nat.ble (k0 + N) (Y.column n))) (Nat.ble k0 (Y.column n)) := by
    rw [entryValue, entryBias, ← h9, ← h10, ← h11, ← h12]
    simp only [limitLoop, evalFirst_eq]
    rfl
  rw [h1, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  rcases h2 : Nat.ble k0 (Y.column n) with _ | _
  · rw [ite_eq_right fun h3 => by rw [Nat.ble_eq_true_of_le h3.1] at h2; exact Bool.noConfusion h2]
  · rcases h3 : Nat.ble (k0 + N) (Y.column n) with _ | _
    · rw [ite_eq_left ⟨Nat.le_of_ble_eq_true h2, Nat.lt_of_not_le fun h4 => by
        rw [Nat.ble_eq_true_of_le h4] at h3; exact Bool.noConfusion h3⟩]
    · rw [ite_eq_right fun h4 => absurd (Nat.le_of_ble_eq_true h3) (Nat.not_le.2 h4.2)]

/-- The sum of the entries in the columns of the group, each in its lane. -/
private theorem limitLoop_eq (k0 N B F : ℕ) (Y : LimitRow) (r : ℕ → ℕ → Bool) (n : ℕ) :
    ∀ s1 s2 : ℕ, limitLoop k0 N B F Y.h Y.x r n s1 s2 =
      r (s1 + ∑ u ∈ range N, (∑ p ∈ range n, if Y.column p = k0 + u then entryValue B Y p else 0) *
          2 ^ (F * u))
        (s2 + ∑ u ∈ range N, (∑ p ∈ range n, if Y.column p = k0 + u then entryBias B Y p else 0) *
          2 ^ (F * u)) := by
  induction n with
  | zero => simp [limitLoop]
  | succ n ih =>
    intro s1 s2
    have h1 (f : ℕ → ℕ) : ∑ u ∈ range N, (∑ p ∈ range (n + 1),
        if Y.column p = k0 + u then f p else 0) * 2 ^ (F * u) =
      (if k0 ≤ Y.column n ∧ Y.column n < k0 + N then f n * 2 ^ (F * (Y.column n - k0)) else 0) +
        ∑ u ∈ range N, (∑ p ∈ range n, if Y.column p = k0 + u then f p else 0) * 2 ^ (F * u) := by
      simp only [Finset.sum_range_succ, Nat.add_mul, Finset.sum_add_distrib]
      rw [Nat.add_comm]
      congr 1
      split_ifs with h2
      · rw [Finset.sum_eq_single_of_mem (Y.column n - k0) (mem_range.2 (by omega))
          fun u _ hu => by rw [ite_eq_right (by omega), Nat.zero_mul], ite_eq_left (by omega)]
      · exact Finset.sum_eq_zero fun u hu => by
          have := mem_range.1 hu
          rw [ite_eq_right (by omega), Nat.zero_mul]
    rw [limitLoop_succ, h1, h1]
    split_ifs
    · rw [ih, Nat.add_assoc, Nat.add_assoc]
    · rw [ih, Nat.zero_add, Nat.zero_add]

/-- **The numerator in a column is one entry**, or zero, and the size of the entry is known. -/
theorem numerator_of_checkLimitPlaces {B nz : ℕ} {Y : LimitRow}
    (h : checkLimitPlaces B nz Y = true) (k : ℕ) : Y.numerator k = 0 ∨
      ∃ p < Y.n, Y.numerator k = Y.entry p ∧ ∀ x, sizeAt x (Y.entry p) ≤
        2 ^ (Y.width p - 1) * pointSum x (Y.places p) := by
  obtain ⟨h1, h2⟩ := places_of_check h
  by_cases h4 : ∃ p < Y.n, Y.column p = k
  · obtain ⟨p, hp, h5⟩ := h4
    refine .inr ⟨p, hp, ?_, fun x => ?_⟩
    · rw [LimitRow.numerator, Finset.sum_eq_single_of_mem p (mem_range.2 hp) fun q hq h6 =>
        ite_eq_right fun h7 => ?_, ite_eq_left h5]
      rcases Nat.lt_or_gt_of_ne h6 with h8 | h8
      · exact absurd (h7.trans h5.symm) (h2 p hp q h8).ne
      · exact absurd (h7.trans h5.symm) (h2 q (mem_range.1 hq) p h8).ne'
    · rw [Y.entry_eq_digitRow]
      exact sizeAt_digitRow_le fun _ _ =>
        natAbs_digit_le (h1 p hp).width_pos (Nat.mod_lt _ (Nat.two_pow_pos _))
  · exact .inl (Finset.sum_eq_zero fun p hp => ite_eq_right fun h5 => h4 ⟨p, mem_range.1 hp, h5⟩)

/-- **The limits in their lanes.** -/
theorem limitSum_eq {B nz : ℕ} {Y : LimitRow} (h : checkLimitPlaces B nz Y = true) (k0 N : ℕ) :
    ∃ r₁ r₂ : ℕ, (∀ c, limitSum k0 N B (B * nz) Y c = c r₁ r₂) ∧
      ∀ u < N, (bitField r₁ (B * nz * u) (B * nz) : ℤ) - bitField r₂ (B * nz * u) (B * nz) =
        (Y.numerator (k0 + u)).eval ((2 ^ B : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := places_of_check h
  refine ⟨_, _, fun c => limitLoop_eq k0 N B (B * nz) Y c Y.n 0 0, fun u hu => ?_⟩
  -- there is at most one entry for each column
  have h3 (f : ℕ → ℕ) (k : ℕ) (hf : ∀ p < Y.n, f p < 2 ^ (B * nz)) :
      ∑ p ∈ range Y.n, (if Y.column p = k then f p else 0) < 2 ^ (B * nz) := by
    by_cases h4 : ∃ p < Y.n, Y.column p = k
    · obtain ⟨p, hp, h5⟩ := h4
      rw [Finset.sum_eq_single_of_mem p (mem_range.2 hp) fun q hq h6 => ite_eq_right fun h7 => ?_,
        ite_eq_left h5]
      · exact hf p hp
      · rcases Nat.lt_or_gt_of_ne h6 with h8 | h8
        · exact absurd (h7.trans h5.symm) (h2 p hp q h8).ne
        · exact absurd (h7.trans h5.symm) (h2 q (mem_range.1 hq) p h8).ne'
    · rw [Finset.sum_eq_zero fun p hp => ite_eq_right fun h5 => h4 ⟨p, mem_range.1 hp, h5⟩]
      exact Nat.two_pow_pos _
  have h4 (f : ℕ → ℕ) (hf : ∀ p < Y.n, f p < 2 ^ (B * nz)) :
      bitField (0 + ∑ u ∈ range N, (∑ p ∈ range Y.n, if Y.column p = k0 + u then f p else 0) *
        2 ^ (B * nz * u)) (B * nz * u) (B * nz) =
          ∑ p ∈ range Y.n, if Y.column p = k0 + u then f p else 0 := by
    set g : ℕ → ℕ := fun u => if u < N then
      ∑ p ∈ range Y.n, (if Y.column p = k0 + u then f p else 0) else 0 with hg
    have h5 : ∑ u ∈ range N, (∑ p ∈ range Y.n, if Y.column p = k0 + u then f p else 0) *
        2 ^ (B * nz * u) = packDigits (B * nz) N g :=
      Finset.sum_congr rfl fun u hu => by rw [hg]; simp only [mem_range.1 hu, ite_true]
    have h6 := pack_window (w := B * nz) (n := N) (f := g) (fun u => ?_)
      (fun u hu => ite_eq_right (Nat.not_lt.2 hu)) u 1
    · rw [Nat.zero_add, h5, bitField]
      change packDigits (B * nz) N g >>> (B * nz * u) % 2 ^ (B * nz) = _
      rw [Nat.shiftRight_eq_div_pow]
      rw [Nat.mul_one, pack_one] at h6
      exact h6.trans (ite_eq_left hu)
    · simp only [hg]
      split_ifs
      · exact h3 f _ hf
      · exact Nat.two_pow_pos _
  rw [h4 _ fun p hp => (entryValue_eq (h1 p hp)).1, h4 _ fun p hp => (entryValue_eq (h1 p hp)).2.1,
    LimitRow.numerator, eval_finsetSum]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  split_ifs
  · exact_mod_cast (entryValue_eq (h1 p (mem_range.1 hp))).2.2
  · simp

end QED.Algebra.RatCert.Replay

end

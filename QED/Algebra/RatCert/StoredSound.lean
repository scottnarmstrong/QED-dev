/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.StoredBlock
public import QED.Algebra.RatCert.StoredCofactor
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Stored labels: an accepted label has the value of its functions

The packed number of a label in a group is the sum of its lanes, and each lane is a numerator times
a cofactor. The bounds of the test make this sum unique, so the numbers used in the relations are
the functions of the label.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset
open QED.Algebra.RowCert (Pol2 ev)

noncomputable section

/-! ### Packed fields and denominators -/

/-- Read one field of the given bit width. -/
private def packedWord (w x i : ℕ) : ℕ := x / 2 ^ (w * i) % 2 ^ w

private theorem packedWord_zero (w x : ℕ) : packedWord w x 0 = x % 2 ^ w := by
  simp [packedWord]

private theorem packedWord_succ (w x i : ℕ) :
    packedWord w x (i + 1) = packedWord w (x / 2 ^ w) i := by
  simp only [packedWord, Nat.mul_succ, pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ w)]

private theorem packedWord_bit {w x i j : ℕ} (hj : j < w) :
    (packedWord w x i).testBit j = x.testBit (w * i + j) := by
  simp [packedWord, Nat.testBit_mod_two_pow, hj, ← Nat.shiftRight_eq_div_pow, Nat.add_comm]

/-- The first copy of a repeated field lies below the shifted tail. -/
private theorem rep_split {m w : ℕ} (hm : m < 2 ^ w) (n : ℕ) :
    copies m w (n + 1) = m + copies m w n * 2 ^ w := by
  rw [repEq m w (n + 1) hm, repEq m w n hm, Finset.sum_range_succ', Finset.sum_mul]
  simp only [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.mul_succ, pow_add, Nat.mul_assoc]
  ac_rfl

/-- A field inside the repetition has the value that was repeated. -/
private theorem rep_word {m w n i : ℕ} (hm : m < 2 ^ w) (hi : i < n) :
    packedWord w (copies m w n) i = m := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [rep_split hm]
    cases i with
    | zero => rw [packedWord_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
    | succ i =>
      rw [packedWord_succ, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hm, Nat.zero_add]
      exact ih (by omega)

/-- Addition of fields whose individual digits are at most fifteen. -/
private theorem small_digits_add {a b n : ℕ}
    (ha : ∀ i < n, packedWord 5 a i < 16) (hb : ∀ i < n, packedWord 5 b i < 16) :
    ∀ i < n, packedWord 5 (a + b) i = packedWord 5 a i + packedWord 5 b i := by
  induction n generalizing a b with
  | zero => intro i hi; omega
  | succ n ih =>
    have ha0 : a % 32 < 16 := by simpa [packedWord_zero] using ha 0 (by omega)
    have hb0 : b % 32 < 16 := by simpa [packedWord_zero] using hb 0 (by omega)
    intro i hi
    cases i with
    | zero =>
      simp only [packedWord_zero]
      change (a + b) % 32 = a % 32 + b % 32
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : a % 32 + b % 32 < 32)]
    | succ i =>
      have hdiv : (a + b) / 32 = a / 32 + b / 32 := by omega
      simp only [packedWord_succ]
      change packedWord 5 ((a + b) / 32) i = packedWord 5 (a / 32) i + packedWord 5 (b / 32) i
      rw [hdiv]
      exact ih (fun j hj => by
          change packedWord 5 (a / 2 ^ 5) j < 16
          rw [← packedWord_succ]
          exact ha (j + 1) (by omega))
        (fun j hj => by
          change packedWord 5 (b / 2 ^ 5) j < 16
          rw [← packedWord_succ]
          exact hb (j + 1) (by omega)) i (by omega)

/-- Appending a four-bit power in a new field preserves the digit bound. -/
private theorem small_digits_append {k f r : ℕ} (hk : k < 16) (hr : r < 2 ^ (5 * f))
    (hd : ∀ i, packedWord 5 r i < 16) :
    ∀ i, packedWord 5 (r + k * 2 ^ (5 * f)) i < 16 := by
  induction f generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst r
    intro i
    simp only [Nat.mul_zero, pow_zero, mul_one, zero_add]
    exact (Nat.mod_le _ _).trans_lt ((Nat.div_le_self _ _).trans_lt hk)
  | succ f ih =>
    intro i
    rw [Nat.mul_succ, pow_add, ← Nat.mul_assoc]
    cases i with
    | zero =>
      rw [packedWord_zero, Nat.add_mul_mod_self_right, ← packedWord_zero]
      exact hd 0
    | succ i =>
      rw [packedWord_succ, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      refine ih (r := r / 2 ^ 5) ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ?_)
        (fun j => by rw [← packedWord_succ]; exact hd (j + 1)) i
      rwa [← pow_add, ← Nat.mul_succ]

/-- The cofactor check keeps every exponent in its own field. -/
private theorem cfe_small_digits {f : Cofactor} (h : cofactorOrdered f = true) :
    ∀ i, packedWord 5 (cofactorPowers f) i < 16 := by
  induction f with
  | o r b => simp [cofactorPowers, packedWord]
  | c p f ih =>
    obtain ⟨j, k, v, b⟩ := p
    change lazyAnd (Nat.ble (cofactorPowers f + 1) ((1 - (k >>> 4)) * 2 ^ (5 * j))) (cofactorOrdered
        f) = true at h
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.shiftRight_eq_div_pow] at h
    have hk : k < 16 := by
      by_contra! hn
      have : 1 ≤ k / 16 := (Nat.le_div_iff_mul_le (by decide)).2 (by simpa using hn)
      have hs : 1 - k / 16 = 0 := by omega
      have hle := h.1
      change cofactorPowers f + 1 ≤ (1 - k / 16) * 2 ^ (5 * j) at hle
      rw [hs, zero_mul] at hle
      omega
    have hr : cofactorPowers f < 2 ^ (5 * j) := by
      have hle := h.1
      change cofactorPowers f + 1 ≤ (1 - k / 16) * 2 ^ (5 * j) at hle
      rw [Nat.div_eq_of_lt hk, Nat.sub_zero, one_mul] at hle
      omega
    change ∀ i, packedWord 5 ((k <<< (5 * j)) + cofactorPowers f) i < 16
    rw [Nat.shiftLeft_eq, Nat.add_comm]
    exact small_digits_append hk hr (ih h.2)

/-- The repeated mask has its high bit set in each exponent field. -/
private def exponentMask : ℕ :=
  20336519327171344109563375535557994221976639623466036989908796595739727365934044186536395486392205003387124790067200

private theorem exponentMask_bit (i : ℕ) (hi : i < 64) :
    exponentMask.testBit (64 + 5 * i + 4) = true := by
  interval_cases i <;> decide

private theorem exponentMask_fits : exponentMask < 2 ^ 512 := by
  exact Nat.lt_of_succ_le (Nat.le_of_ble_eq_true (by decide +kernel))

/-- The column and the powers are the first 384 bits of an entry. -/
private theorem columnAndPowers_eq (x p : ℕ) {n : ℕ} (h : n = 384) :
    columnAndPowers x p = (x >>> (512 * p)) % 2 ^ n := by
  unfold columnAndPowers
  rw [show nat_lit 384 = n from h.symm]
  rfl

/-- A power of two times a power of two. -/
private theorem two_pow_mul (a b : ℕ) : 2 ^ a * 2 ^ b = 2 ^ (a + b) := (pow_add 2 a b).symm

/-- The numerator exponent check makes every function exponent at most fifteen. -/
private theorem function_small_digits {x n p : ℕ} (h : smallPowers n x = true) (hp : p < n) :
    ∀ i < 64, packedWord 5 (columnAndPowers x p / 2 ^ 64) i < 16 := by
  intro i hi
  have hmask : (copies exponentMask 512 n).testBit (512 * p + (64 + 5 * i + 4)) = true := by
    rw [← packedWord_bit (w := 512) (by omega : 64 + 5 * i + 4 < 512),
      rep_word exponentMask_fits hp, exponentMask_bit i hi]
  change Nat.beq (x &&& copies exponentMask 512 n) 0 = true at h
  have hx := congrArg (fun a : ℕ => a.testBit (512 * p + (64 + 5 * i + 4))) (Nat.eq_of_beq_eq_true
      h)
  simp only [Nat.testBit_and, hmask, Bool.and_true] at hx
  have hd : (packedWord 5 (columnAndPowers x p / 2 ^ 64) i).testBit 4 = false := by
    rw [packedWord_bit (by decide : 4 < 5), ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    obtain ⟨m, hm⟩ : ∃ m, m = 384 := ⟨_, rfl⟩
    rw [columnAndPowers_eq x p hm]
    have hj : 64 + (5 * i + 4) < m := by omega
    rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight]
    simpa only [Nat.add_assoc, Nat.zero_testBit] using hx
  have hlt : packedWord 5 (columnAndPowers x p / 2 ^ 64) i < 32 := Nat.mod_lt _ (by decide)
  rw [Nat.testBit_eq_decide_div_mod_eq] at hd
  simp only [show (2 : ℕ) ^ 4 = 16 by decide, decide_eq_false_iff_not] at hd
  omega

/-- Decode the column, integer and powers in a checked function and lane pair. -/
theorem checkFunction_fields {x y p i : ℕ} {f : Cofactor} (h : checkFunction x y p i f = true) :
    cofactorOrdered f = true ∧ cofactorPowers f < 2 ^ 320 ∧ columnAndPowers y i % 2 ^ 64 =
        columnAndPowers x p % 2 ^ 64 ∧
      1 ≤ functionInteger y i ∧ cofactorInteger f * functionInteger x p = functionInteger y i ∧
      columnAndPowers y i / 2 ^ 64 = cofactorPowers f + columnAndPowers x p / 2 ^ 64 := by
  change lazyAnd (Nat.beq ((cofactorPowers f <<< 64) + columnAndPowers x p) (columnAndPowers y i))
    (lazyAnd (lazyAnd (Nat.ble 1 (functionInteger y i)) (Nat.beq (cofactorInteger f *
        functionInteger x p) (functionInteger y i))) (cofactorOrdered f)) = true at h
  simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.shiftLeft_eq] at h
  obtain ⟨hJ', ⟨hK, hr'⟩, ho⟩ := h
  have hJ := Nat.eq_of_beq_eq_true hJ'
  have hr := Nat.eq_of_beq_eq_true hr'
  obtain ⟨m, hm⟩ : ∃ m, m = 384 := ⟨_, rfl⟩
  have hm' : 320 + 64 = m := by omega
  have hJlt : columnAndPowers y i < 2 ^ m := by
    rw [columnAndPowers_eq y i hm]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hflt : cofactorPowers f < 2 ^ 320 := by
    by_contra! hn
    have hle := Nat.mul_le_mul_right (2 ^ 64) hn
    rw [two_pow_mul, hm'] at hle
    have hle' : cofactorPowers f * 2 ^ 64 ≤ columnAndPowers y i := by
      rw [← hJ]
      exact Nat.le_add_right _ _
    exact (not_lt_of_ge (hle.trans hle')) hJlt
  refine ⟨ho, hflt, ?_, hK, hr, ?_⟩
  · rw [← hJ, Nat.add_comm, Nat.add_mul_mod_self_right]
  · rw [← hJ, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_comm]

/-- The lane denominator is the product of the cofactor and function denominators. -/
theorem lane_den_mul (Fs : ℕ → Factor) (z e : ℂ) {x y n p i : ℕ} {f : Cofactor}
    (hx : smallPowers n x = true) (hp : p < n) (h : checkFunction x y p i f = true) :
    denominator Fs z e (functionInteger y i) (columnAndPowers y i / 2 ^ 64) =
      denominator Fs z e (cofactorInteger f) (cofactorPowers f) * denominator Fs z e
          (functionInteger x p) (columnAndPowers x p / 2 ^ 64) := by
  obtain ⟨ho, _, _, _, hk, hE⟩ := checkFunction_fields h
  rw [hE, ← hk, denominator, denominator, denominator, Nat.cast_mul]
  rw [show (∏ j ∈ range 64, ev z e (Fs j).pol ^ ((cofactorPowers f + columnAndPowers x p / 2 ^ 64) /
      32 ^ j % 32)) =
      ∏ j ∈ range 64, ev z e (Fs j).pol ^ (cofactorPowers f / 32 ^ j % 32) *
        ev z e (Fs j).pol ^ (columnAndPowers x p / 2 ^ 64 / 32 ^ j % 32) from ?_, prod_mul_distrib]
  · ring
  · refine prod_congr rfl fun j hj => ?_
    rw [← pow_add]
    congr 1
    simpa [packedWord, pow_mul] using small_digits_add (n := 64)
      (fun u _ => cfe_small_digits ho u) (function_small_digits hx hp) j (mem_range.1 hj)

/-- The three guard bits recover the three independent field comparisons. -/
theorem boundsLe_components {a b c x y z : ℕ}
    (ha : a < 524288) (hb : b < 524288) (hc : c < 524288)
    (hx : x < 524288) (hy : y < 524288) (hz : z < 524288)
    (h : boundsLe ((524288 + a) + 1048576 * ((524288 + b) + 1048576 * (524288 + c)))
      (x + 1048576 * (y + 1048576 * z)) = true) :
    x ≤ a ∧ y ≤ b ∧ z ≤ c := by
  let dx := 524288 + a - x
  let dy := 524288 + b - y
  let dz := 524288 + c - z
  have he : (524288 + a) + 1048576 * ((524288 + b) + 1048576 * (524288 + c)) -
      (x + 1048576 * (y + 1048576 * z)) = dx + 1048576 * (dy + 1048576 * dz) := by
    dsimp [dx, dy, dz]
    omega
  have hx' : dx < 1048576 := by dsimp [dx]; omega
  have hy' : dy < 1048576 := by dsimp [dy]; omega
  have hz' : dz < 1048576 := by dsimp [dz]; omega
  let q := dx + 1048576 * (dy + 1048576 * dz)
  change Nat.beq (_ &&& guardBits) guardBits = true at h
  have hm : q &&& guardBits = guardBits := by
    dsimp [q]
    rw [← he]
    exact Nat.eq_of_beq_eq_true h
  have hw (i : ℕ) (hi : guardBits.testBit (20 * i + 19) = true) :
      524288 ≤ packedWord 20 q i := by
    have heq : (q &&& guardBits).testBit (20 * i + 19) = guardBits.testBit (20 * i + 19) :=
      congrArg (fun r : ℕ => r.testBit (20 * i + 19)) hm
    rw [Nat.testBit_and, hi, Bool.and_true, ← packedWord_bit (w := 20) (by decide : 19 < 20)] at heq
    exact Nat.ge_two_pow_of_testBit heq
  have h0 : packedWord 20 q 0 = dx := by
    rw [packedWord_zero]
    change q % 1048576 = dx
    dsimp [q]
    omega
  have h1 : packedWord 20 q 1 = dy := by
    change q / 1048576 % 1048576 = dy
    dsimp [q]
    omega
  have h2 : packedWord 20 q 2 = dz := by
    change q / 1099511627776 % 1048576 = dz
    dsimp [q]
    omega
  have ha' := hw 0 (by decide)
  have hb' := hw 1 (by decide)
  have hc' := hw 2 (by decide)
  rw [h0] at ha'
  rw [h1] at hb'
  rw [h2] at hc'
  dsimp [dx, dy, dz] at ha' hb' hc'
  omega

/-! ### Bounds and values for checked lane entries -/

/-- The dimensions and limits used for a stored-label group. -/
theorem stored_params {P : PackParams} (h : checkParams P = true) :
    paramsAdmissible 0 0 P = true ∧ 2 ≤ P.nr ∧ P.w ≤ 262144 ∧ P.nz ≤ 262144 ∧ P.nh ≤ 262144 := by
  change lazyAnd (paramsAdmissible 0 0 P) (lazyAnd (Nat.ble 2 P.nr)
    (lazyAnd (Nat.ble P.w 262144) (lazyAnd (Nat.ble P.nz 262144) (Nat.ble P.nh 262144)))) =
        true at h
  simpa only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] using h

/-- Apply the same selection to data of any type after identifying the selected block. -/
theorem withBlock_eq_option {α : Type} (B : DigitBlocks) (i : ℕ) (f : DigitBlock → α) (r : α) :
    withBlock B i f r = ((withBlock B i some none).map f).getD r := by
  induction B generalizing i with
  | z => rfl
  | c b l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- A block of an accepted list passes the test. -/
theorem checkBlock_of_withBlock {B : DigitBlocks} {i : ℕ} {b : DigitBlock} (h : checkBlocks B =
    true)
    (hs : withBlock B i some none = some b) : checkBlock b = true := by
  induction B generalizing i with
  | z => cases hs
  | c a l ih =>
    change lazyAnd (checkBlock a) (checkBlocks l) = true at h
    rw [lazyAnd_eq, Bool.and_eq_true] at h
    cases i with
    | zero =>
      change some a = some b at hs
      cases hs
      exact h.1
    | succ i => exact ih h.2 hs

/-- A signed block digit has at most half the unsigned field's range. -/
private theorem block_bd (B : DigitBlock) (o a : ℕ) (hb : 1 ≤ B.b) :
    Bd (B.pol o a) (2 ^ (B.b - 1)) B.z a := by
  apply Bd.ofDigits
  intro i _ j _
  let d := B.x / 2 ^ (B.b * (B.z * (o + j) + i)) % 2 ^ B.b
  have hd : d < 2 ^ B.b := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [show B.b = B.b - 1 + 1 by omega, pow_succ] at hd
  have hd' : (d : ℤ) < ((2 ^ (B.b - 1) : ℕ) : ℤ) * 2 := by exact_mod_cast hd
  change |(d : ℤ) - 2 ^ (B.b - 1)| ≤ ((2 ^ (B.b - 1) : ℕ) : ℤ)
  rw [abs_le]
  push_cast at hd' ⊢
  constructor <;> linarith [Int.natCast_nonneg d]

private theorem lim_fields (P : PackParams) :
    storedLimits P = (524288 + (P.w - 1)) + 1048576 * ((524288 + P.nz) + 1048576 * (524288 +
        P.nh)) := by
  cases P with
  | mk w nz nh ht zm em ts nr =>
    change w.pred + ((nz <<< 20) + (nh <<< 40)) + 576461302059761664 =
      524288 + (w - 1) + 1048576 * (524288 + nz + 1048576 * (524288 + nh))
    rw [Nat.pred_eq_sub_one, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    change (w - 1) + (nz * 1048576 + nh * 1099511627776) + 576461302059761664 = _
    omega

private theorem add_bound_fields (b z a s dz de : ℕ) :
    b + 2 ^ 20 * z + 2 ^ 40 * a + (s + 2 ^ 20 * dz + 2 ^ 40 * de) =
      (b + s) + 1048576 * ((z + dz) + 1048576 * (a + de)) := by
  change b + 1048576 * z + 1099511627776 * a + (s + 1048576 * dz + 1099511627776 * de) = _
  omega

/-- Read the three bounds associated with the selected numerator block. -/
theorem numeratorBounds_of_block {V : StoredValue} {p : ℕ} {B : DigitBlock}
    (hsel : withBlock V.B (shortField V.x p 448) some none = some B) :
    numeratorBounds V p = B.b + 2 ^ 20 * B.z + 2 ^ 40 * shortField V.x p 480 := by
  cases V with
  | mk n Bs x =>
    let bounds : DigitBlock → ℕ := DigitBlock.rec (fun b z _ _ _ => b + ((z <<< 20) +
        (shortField x p 480 <<< 40)))
    have hs : withBlock Bs (shortField x p 448) some none = some B := hsel
    calc
      numeratorBounds ⟨n, Bs, x⟩ p = withBlock Bs (shortField x p 448) bounds guardBits := rfl
      _ = ((withBlock Bs (shortField x p 448) some none).map bounds).getD guardBits :=
          withBlock_eq_option _ _ _ _
      _ = bounds B := by simp only [hs, Option.map_some, Option.getD_some]
      _ = _ := by
        cases B with
        | mk b z l1 l2 value =>
          change b + ((z <<< 20) + (shortField x p 480 <<< 40)) = b + 2 ^ 20 * z +
              2 ^ 40 * shortField x p 480
          simp only [Nat.shiftLeft_eq, Nat.add_assoc, Nat.mul_comm z, Nat.mul_comm (shortField x p
              480)]

/-- The packed bounds imply the individual bounds for a selected numerator block. -/
theorem checked_block_bounds {Fs : ℕ → Factor} {P : PackParams} {V : StoredValue} {p : ℕ}
    {f : Cofactor}
    {B : DigitBlock} {s dz de : ℕ} (hPs : checkParams P = true) (hBs : checkBlocks V.B = true)
    (hB : boundsLe (storedLimits P) (numeratorBounds V p + cofactorBounds Fs f) = true)
        (hsel : withBlock V.B (shortField V.x p 448) some none = some B)
    (hs : s ≤ 270000) (hz : dz ≤ 250000) (he : de ≤ 250000)
    (hcf : cofactorBounds Fs f = s + 2 ^ 20 * dz + 2 ^ 40 * de) :
    1 ≤ B.b ∧ B.b + s ≤ P.w - 1 ∧ B.z + dz ≤ P.nz ∧ shortField V.x p 480 + de ≤ P.nh := by
  have hBk := checkBlock_of_withBlock hBs hsel
  have hlim := stored_params hPs
  have hBk' : 1 ≤ B.b ∧ B.b ≤ 65536 ∧ B.z ≤ 65536 := by
    cases B
    simp only [checkBlock, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hBk
    exact ⟨hBk.1.1, hBk.1.2.1, hBk.1.2.2⟩
  have ha : shortField V.x p 480 ≤ 65536 := (Nat.mod_lt _ (by decide : 0 < 65536)).le
  have hband := add_bound_fields B.b B.z (shortField V.x p 480) s dz de
  rw [lim_fields P, numeratorBounds_of_block hsel, hcf, hband] at hB
  have hw := ((Nat.sub_le P.w 1).trans hlim.2.2.1).trans_lt (by decide : 262144 < 524288)
  have hz' := hlim.2.2.2.1.trans_lt (by decide : 262144 < 524288)
  have he' := hlim.2.2.2.2.trans_lt (by decide : 262144 < 524288)
  have hbx := (Nat.add_le_add hBk'.2.1 hs).trans_lt (by decide : 65536 + 270000 < 524288)
  have hby := (Nat.add_le_add hBk'.2.2 hz).trans_lt (by decide : 65536 + 250000 < 524288)
  have hbz := (Nat.add_le_add ha he).trans_lt (by decide : 65536 + 250000 < 524288)
  exact ⟨hBk'.1, boundsLe_components hw hz' he' hbx hby hbz hB⟩

/-- The summand of a stored label indexed by a single function. -/
def storedFunctionValue (Fs : ℕ → Factor) (J : ℕ → ℂ) (z e : ℂ) (V : StoredValue) (p : ℕ) : ℂ :=
  ev z e (V.num p) / denominator Fs z e (functionInteger V.x p) (columnAndPowers V.x p / 2 ^ 64) * J
      (columnAndPowers V.x p % 2 ^ 64)

/-- Cancel the cofactor when evaluating a polynomial product in its lane. -/
private theorem cancel_lane_cofactor (u q j d : ℂ) (hq : q ≠ 0) :
    u * q * (j / (q * d)) = u / d * j := by
  rw [← mul_div_assoc, div_mul_eq_mul_div₀]
  rw [show u * q * j = q * (u * j) by ac_rfl, mul_div_mul_left _ _ hq]

/-- One checked lane product has the required box, integer encoding and function value. -/
theorem storedEntry_sound (hblock : BlockSound) (hcof : CofactorSound)
    {Fs : ℕ → Factor} {P : PackParams} {V : StoredValue} {T : ℕ → ℕ} {g i p : ℕ} {f : Cofactor}
    (hPs : checkParams P = true) (hBs : checkBlocks V.B = true) (hx : smallPowers V.n V.x = true)
        (hp : p < V.n)
    (hF : checkFunction V.x (T g) p i f = true) (hc : checkCofactor Fs ⟨P.w, P.nz⟩ f = true)
    (hb : boundsLe (storedLimits P) (numeratorBounds V p + cofactorBounds Fs f) = true) :
    ∃ A : Pol2, Bd A (2 ^ (P.w - 2)) P.nz P.nh ∧
      ev ((2 : ℤ) ^ P.w) (2 ^ (P.w * P.nz)) A =
        ((numeratorDigits ⟨P.w, P.nz⟩ V p : ℤ) - numeratorBias ⟨P.w, P.nz⟩ V p) * (cofactorValue f :
            ℤ) ∧
      ∀ (J : ℕ → ℂ) (z e : ℂ), (∀ j < 64, ev z e (Fs j).pol ≠ 0) →
        ev z e A * laneValue Fs J z e T g i = storedFunctionValue Fs J z e V p := by
  obtain ⟨ho, hce, hJ, hK, hk, _⟩ := checkFunction_fields hF
  obtain ⟨q, s, dz, de, hs, hz, he, hcf, hq, hqv, hqden⟩ := hcof Fs ⟨P.w, P.nz⟩ f hc ho hce
  have hnB {B : DigitBlock} (hh : withBlock V.B (shortField V.x p 448) some none = some B) :=
    checked_block_bounds hPs hBs hb hh hs hz he hcf
  have hnv := hblock ⟨P.w, P.nz⟩ V p hBs (fun B hB => by
    obtain ⟨_, hb, hz, _⟩ := hnB hB
    change B.b ≤ P.w ∧ B.z ≤ P.nz
    exact ⟨by omega, by omega⟩)
  refine ⟨V.num p * q, ?_, ?_, ?_⟩
  · have hnum : V.num p = ((withBlock V.B (shortField V.x p 448) some none).map
          (fun B => B.pol (shortField V.x p 464) (shortField V.x p 480))).getD 0 := by
      exact withBlock_eq_option _ _ _ _
    cases hsel : withBlock V.B (shortField V.x p 448) some none with
    | none =>
      rw [hnum, hsel]
      simpa using Bd.zero (2 ^ (P.w - 2)) P.nz P.nh
    | some B =>
      obtain ⟨hb0, hb1, hz1, he1⟩ := hnB hsel
      rw [hnum, hsel]
      change Bd (B.pol (shortField V.x p 464) (shortField V.x p 480) * q) _ _ _
      rw [mul_comm]
      refine (hq (block_bd B _ _ hb0)).mono ?_ hz1 he1
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [map_mul, ← hnv, hqv]
  · intro J z e hFs
    have hr : cofactorInteger f ≠ 0 := by
      intro hn
      simp [hn] at hk
      omega
    have hden : denominator Fs z e (cofactorInteger f) (cofactorPowers f) ≠ 0 := by
      unfold denominator
      exact mul_ne_zero (by exact_mod_cast hr)
        (prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (hFs j (mem_range.1 hj)))
    unfold laneValue storedFunctionValue
    rw [map_mul, hqden, hJ, lane_den_mul Fs z e hx hp hF]
    exact cancel_lane_cofactor _ _ _ _ hden

/-! ### Group and lane lists -/

/-- A lane together with its function and cofactor. -/
structure LaneEntry where
  index : ℕ
  fn : ℕ
  cof : Cofactor

/-- Expand the distances from the preceding lane into absolute lane indices. -/
def laneEntries : PlainLanes → ℕ → List LaneEntry
  | .z, _ => []
  | .c d p f l, i => ⟨i + d, p, f⟩ :: laneEntries l (i + d)

/-- The two lists of lanes checked in one group. -/
structure GroupEntry where
  index : ℕ
  cls : DigitClass
  pos : PlainLanes
  neg : PlainLanes

/-- The rows of the stored group list. -/
def groupEntries : PlainGroups → List GroupEntry
  | .z => []
  | .c g c p m l => ⟨g, c, p, m⟩ :: groupEntries l

/-- All lanes of one group, with the positive list first. -/
def GroupEntry.lanes (a : GroupEntry) : List LaneEntry :=
  laneEntries a.pos 0 ++ laneEntries a.neg 0

/-- Every lane lies between the starting position and the last position of its list. -/
theorem laneEntries_bounds {l : PlainLanes} {i : ℕ} {a : LaneEntry} (ha : a ∈ laneEntries l i) :
    i ≤ a.index ∧ a.index ≤ i + plainLanesEnd l := by
  induction l generalizing i with
  | z => simp [laneEntries] at ha
  | c d p f l ih =>
    have hs : plainLanesEnd (.c d p f l) = d + plainLanesEnd l := rfl
    rw [hs]
    simp only [laneEntries, List.mem_cons] at ha
    rcases ha with rfl | ha
    · dsimp
      omega
    · obtain ⟨h₁, h₂⟩ := ih ha
      omega

/-- The first distance of a list is positive. -/
private def positiveFirst (l : PlainLanes) : Bool :=
  PlainLanes.rec true (fun d _ _ _ _ => Nat.ble 1 d) l

private theorem lnD_tail {d p : ℕ} {f : Cofactor} {l : PlainLanes} (h : plainLanesSorted
    (.c d p f l) = true) :
    positiveFirst l = true ∧ plainLanesSorted l = true := by
  change lazyAnd (positiveFirst l) (plainLanesSorted l) = true at h
  simpa only [lazyAnd_eq, Bool.and_eq_true] using h

private theorem storedLanes_strict {l : PlainLanes} {i : ℕ} {a : LaneEntry}
    (h : positiveFirst l = true) (ha : a ∈ laneEntries l i) : i < a.index := by
  cases l with
  | z => simp [laneEntries] at ha
  | c d p f l =>
    have hd : 1 ≤ d := Nat.le_of_ble_eq_true h
    simp only [laneEntries, List.mem_cons] at ha
    rcases ha with rfl | ha
    · dsimp
      omega
    · have hl := (laneEntries_bounds ha).1
      omega

private theorem storedLanes_nodup {l : PlainLanes} (h : plainLanesSorted l = true) (i : ℕ) :
    (List.map LaneEntry.index (laneEntries l i)).Nodup := by
  induction l generalizing i with
  | z => simp [laneEntries]
  | c d p f l ih =>
    have ht := lnD_tail h
    simp only [laneEntries, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht.2 _⟩
    intro hm
    obtain ⟨a, ha, he⟩ := List.mem_map.1 hm
    exact (Nat.ne_of_gt (storedLanes_strict ht.1 ha)) he

private theorem lnM_even {l : PlainLanes} (h : positiveFirst l = true) : plainLaneSet l % 2 = 0 :=
    by
  cases l with
  | z => rfl
  | c d p f l =>
    have hd : 1 ≤ d := Nat.le_of_ble_eq_true h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    change ((plainLaneSet l + 1) <<< (1 + k)) % 2 = 0
    rw [Nat.shiftLeft_eq, pow_add, pow_one, mul_left_comm, Nat.mul_mod_right]

private theorem even_succ_bit {m : ℕ} (hm : m % 2 = 0) (i : ℕ) :
    (m + 1).testBit i = if i = 0 then true else m.testBit i := by
  cases i with
  | zero =>
    rw [ite_eq_left rfl, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
    exact decide_eq_true (by omega)
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i), Nat.testBit_add_one, Nat.testBit_add_one,
      show (m + 1) / 2 = m / 2 by omega]

/-- A lane of a checked list has a set bit in the relative lane mask. -/
private theorem storedLanes_bit {l : PlainLanes} {i : ℕ} {a : LaneEntry}
    (h : plainLanesSorted l = true) (ha : a ∈ laneEntries l i) : (plainLaneSet l).testBit
        (a.index - i) = true := by
  induction l generalizing i with
  | z => simp [laneEntries] at ha
  | c d p f l ih =>
    have ht := lnD_tail h
    have hM : plainLaneSet (.c d p f l) = (plainLaneSet l + 1) <<< d := rfl
    rw [hM, Nat.testBit_shiftLeft]
    simp only [laneEntries, List.mem_cons] at ha
    rcases ha with rfl | ha
    · change (decide (i + d - i ≥ d) && (plainLaneSet l + 1).testBit (i + d - i - d)) = true
      rw [show i + d - i = d by omega, Nat.sub_self, even_succ_bit (lnM_even ht.1)]
      simp
    · have he := (laneEntries_bounds ha).1
      rw [decide_eq_true (by omega : a.index - i ≥ d), Bool.true_and,
        show a.index - i - d = a.index - (i + d) by omega, even_succ_bit (lnM_even ht.1)]
      split
      · rfl
      · exact ih ht.2 ha

/-- The distance and mask checks guarantee distinct lane indices within a group. -/
theorem groupEntry_lanes_nodup (a : GroupEntry) (hp : plainLanesSorted a.pos = true)
    (hm : plainLanesSorted a.neg = true)
    (hd : plainLaneSet a.pos &&& plainLaneSet a.neg = 0) : (a.lanes.map LaneEntry.index).Nodup := by
  rw [GroupEntry.lanes, List.map_append, List.nodup_append']
  refine ⟨storedLanes_nodup hp 0, storedLanes_nodup hm 0, ?_⟩
  intro i hi hj
  obtain ⟨p, hpMem, rfl⟩ := List.mem_map.1 hi
  obtain ⟨m, hmMem, he⟩ := List.mem_map.1 hj
  have hb := congrArg (fun n : ℕ => n.testBit p.index) hd
  have hb₁ : (plainLaneSet a.pos).testBit p.index = true := by simpa using storedLanes_bit hp hpMem
  have hb₂ : (plainLaneSet a.neg).testBit p.index = true := by
    simpa only [Nat.sub_zero, he] using storedLanes_bit (i := 0) hm hmMem
  simp [Nat.testBit_and, hb₁, hb₂] at hb

/-- Every lane checked by the small test matches its function and column. -/
theorem plainLanesMatch_mem {x y i : ℕ} {l : PlainLanes} {a : LaneEntry} (h : plainLanesMatch x y l
    i = true)
    (ha : a ∈ laneEntries l i) : checkFunction x y a.fn a.index a.cof = true := by
  induction l generalizing i with
  | z => simp [laneEntries] at ha
  | c d p f l ih =>
    change lazyAnd (checkFunction x y p (i + d) f) (plainLanesMatch x y l (i + d)) = true at h
    rw [lazyAnd_eq, Bool.and_eq_true] at h
    simp only [laneEntries, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact h.1
    · exact ih h.2 ha

/-- The sign test of one numerator. -/
private def laneSign (b : Bool) (x y : ℕ) : Bool :=
  Bool.rec (Nat.ble x y) (Nat.ble y x) b

/-- The numerical lane test gives the sign and the cofactor and bound checks at each entry. -/
theorem plainLanesBounded_mem {Fs : ℕ → Factor} {V : StoredValue} {c : DigitClass} {G i : ℕ}
    {b : Bool} {l : PlainLanes} {a : LaneEntry}
    (h : plainLanesBounded Fs V c G b l = true) (ha : a ∈ laneEntries l i) :
    (if b then numeratorBias c V a.fn ≤ numeratorDigits c V a.fn else numeratorDigits c V a.fn ≤
        numeratorBias c V a.fn) ∧
      checkCofactor Fs c a.cof = true ∧ boundsLe G (numeratorBounds V a.fn + cofactorBounds Fs
          a.cof) = true := by
  induction l generalizing i with
  | z => simp [laneEntries] at ha
  | c d p f l ih =>
    change lazyAnd (lazyAnd (laneSign b (numeratorDigits c V p) (numeratorBias c V p))
      (lazyAnd (checkCofactor Fs c f) (boundsLe G (numeratorBounds V p + cofactorBounds Fs f))))
          (plainLanesBounded Fs V c G b l) = true at h
    simp only [lazyAnd_eq, Bool.and_eq_true] at h
    simp only [laneEntries, List.mem_cons] at ha
    rcases ha with rfl | ha
    · refine ⟨?_, h.1.2⟩
      cases b <;> exact Nat.le_of_ble_eq_true h.1.1
    · exact ih h.2 ha

/-- Expand the distance-based integer encoding with the absolute lane indices. -/
private theorem lnV_expansion (V : StoredValue) (c : DigitClass) (C' : ℕ) (b : Bool)
    (l : PlainLanes) (i : ℕ) :
    (plainLanesValue V c C' b l : ℤ) * 2 ^ (C' * i) =
      ((laneEntries l i).map fun a => (signedDifference b (numeratorDigits c V a.fn) (numeratorBias
          c V a.fn) : ℤ) *
        (cofactorValue a.cof : ℤ) * 2 ^ (C' * a.index)).sum := by
  induction l generalizing i with
  | z => simp [laneEntries, plainLanesValue]
  | c d p f l ih =>
    simp only [laneEntries, List.map_cons, List.sum_cons]
    rw [← ih]
    change ((((signedDifference b (numeratorDigits c V p) (numeratorBias c V p) * cofactorValue f +
        plainLanesValue V c C' b l) <<< (C' * d)) : ℕ) : ℤ) *
      2 ^ (C' * i) = (signedDifference b (numeratorDigits c V p) (numeratorBias c V p) : ℤ) *
          (cofactorValue f : ℤ) *
      2 ^ (C' * (i + d)) + (plainLanesValue V c C' b l : ℤ) * 2 ^ (C' * (i + d))
    rw [Nat.shiftLeft_eq]
    push_cast
    simp only [Nat.mul_add, pow_add]
    ring

private theorem list_sum_neg {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun a => -f a).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_comm]

/-- In a checked list the sign test supplies the sign of each encoded contribution. -/
theorem plainLanesValue_signed {Fs : ℕ → Factor} {V : StoredValue} {c : DigitClass} {G C' i : ℕ}
    {b : Bool} {l : PlainLanes}
    (h : plainLanesBounded Fs V c G b l = true) :
    ((laneEntries l i).map fun a => ((numeratorDigits c V a.fn : ℤ) - numeratorBias c V a.fn) *
      (cofactorValue a.cof : ℤ) * 2 ^ (C' * a.index)).sum =
      (if b then (plainLanesValue V c C' b l : ℤ) else -(plainLanesValue V c C' b l : ℤ)) * 2 ^
          (C' * i) := by
  cases b with
  | true =>
    rw [ite_eq_left rfl, lnV_expansion]
    apply congrArg List.sum
    refine List.map_congr_left fun a ha => ?_
    have hs := (plainLanesBounded_mem h ha).1
    change numeratorBias c V a.fn ≤ numeratorDigits c V a.fn at hs
    rw [show signedDifference true (numeratorDigits c V a.fn) (numeratorBias c V a.fn) =
        numeratorDigits c V a.fn - numeratorBias c V a.fn from rfl,
      Int.natCast_sub hs]
  | false =>
    rw [ite_eq_right (by decide : false ≠ true), neg_mul, lnV_expansion, ← list_sum_neg]
    apply congrArg List.sum
    refine List.map_congr_left fun a ha => ?_
    have hs := (plainLanesBounded_mem h ha).1
    change numeratorDigits c V a.fn ≤ numeratorBias c V a.fn at hs
    rw [show signedDifference false (numeratorDigits c V a.fn) (numeratorBias c V a.fn) =
        numeratorBias c V a.fn - numeratorDigits c V a.fn from rfl,
      Int.natCast_sub hs]
    ring

/-- The group check bounds its indices and orders them strictly. -/
theorem groupEntries_sorted {G lo : ℕ} {l : PlainGroups} (h : plainGroupsSorted G l lo = true) :
    (∀ a ∈ groupEntries l, lo ≤ a.index ∧ a.index < G) ∧
      ((groupEntries l).map GroupEntry.index).Nodup := by
  induction l generalizing lo with
  | z => simp [groupEntries]
  | c g c p m l ih =>
    change lazyAnd (lazyAnd (Nat.ble lo g) (Nat.ble (g + 1) G)) (plainGroupsSorted G l (g + 1)) =
        true at h
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨ht, hn⟩ := ih h.2
    simp only [groupEntries, List.mem_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, ?_, hn⟩
    · intro a ha
      rcases ha with rfl | ha
      · exact ⟨h.1.1, h.1.2⟩
      · exact ⟨h.1.1.trans (by have := (ht a ha).1; omega), (ht a ha).2⟩
    · intro hg
      obtain ⟨a, ha, ha'⟩ := List.mem_map.1 hg
      have := (ht a ha).1
      change a.index = g at ha'
      omega

/-- The group mask records exactly the indices in the stored group list. -/
theorem plainGroupSet_testBit (l : PlainGroups) (i : ℕ) :
    (plainGroupSet l).testBit i = true ↔ i ∈ (groupEntries l).map GroupEntry.index := by
  induction l with
  | z => simp [plainGroupSet, groupEntries]
  | c g c p m l ih =>
    have h : plainGroupSet (.c g c p m l) = 2 ^ g ||| plainGroupSet l := rfl
    rw [h, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, ih]
    simp [groupEntries, eq_comm]

/-- The test of one group without large numbers. -/
private def groupA (x : ℕ) (T : ℕ → ℕ) (a : GroupEntry) : Bool :=
  lazyAnd (lazyAnd (plainLanesMatch x (T a.index) a.pos 0) (plainLanesMatch x (T a.index) a.neg 0))
    (lazyAnd (lazyAnd (plainLanesSorted a.pos) (plainLanesSorted a.neg))
        (Nat.beq (plainLaneSet a.pos &&& plainLaneSet a.neg) 0))

/-- The test of all groups without large numbers. -/
private def groupsA (x : ℕ) (T : ℕ → ℕ) (l : PlainGroups) : Bool :=
  PlainGroups.rec true (fun g c p m _ s => lazyAnd (groupA x T ⟨g, c, p, m⟩) s) l

private theorem groupsA_mem {x : ℕ} {T : ℕ → ℕ} {l : PlainGroups} {a : GroupEntry}
    (h : groupsA x T l = true) (ha : a ∈ groupEntries l) :
    plainLanesMatch x (T a.index) a.pos 0 = true ∧ plainLanesMatch x (T a.index) a.neg 0 = true ∧
      plainLanesSorted a.pos = true ∧ plainLanesSorted a.neg = true ∧ plainLaneSet a.pos &&&
          plainLaneSet a.neg = 0 := by
  induction l with
  | z => simp [groupEntries] at ha
  | c g c p m l ih =>
    change lazyAnd (groupA x T ⟨g, c, p, m⟩) (groupsA x T l) = true at h
    rw [lazyAnd_eq, Bool.and_eq_true] at h
    simp only [groupEntries, List.mem_cons] at ha
    rcases ha with rfl | ha
    · have h' := h.1
      simp only [groupA, lazyAnd_eq, Bool.and_eq_true] at h'
      exact ⟨h'.1.1, h'.1.2, h'.2.1.1, h'.2.1.2, Nat.eq_of_beq_eq_true h'.2.2⟩
    · exact ih h.2 ha

/-- Function indices in the order of the stored group and lane lists. -/
def storedFunctions (l : PlainGroups) : List ℕ :=
  ((groupEntries l).flatMap GroupEntry.lanes).map LaneEntry.fn

private theorem storedFunctions_cons (g : ℕ) (c : DigitClass) (p m : PlainLanes) (l : PlainGroups) :
    storedFunctions (.c g c p m l) =
      ((laneEntries p 0).map LaneEntry.fn ++ (laneEntries m 0).map LaneEntry.fn) ++ storedFunctions
          l := by
  simp [storedFunctions, groupEntries, GroupEntry.lanes, List.flatMap_cons, List.map_append]

private theorem lnN_length (l : PlainLanes) (r i : ℕ) :
    plainLanesCount l r = (laneEntries l i).length + r := by
  induction l generalizing i with
  | z => exact (Nat.zero_add r).symm
  | c d p f l ih =>
    change plainLanesCount l r + 1 = (laneEntries l (i + d)).length + 1 + r
    rw [ih (i + d)]
    omega

private theorem lnS_weight (l : PlainLanes) (r i : ℕ) :
    plainFunctionSet l r = ((laneEntries l i).map fun a => (2 : ℕ) ^ a.fn).sum + r := by
  induction l generalizing i with
  | z => exact (Nat.zero_add r).symm
  | c d p f l ih =>
    change 2 ^ p + plainFunctionSet l r = 2 ^ p + ((laneEntries l (i + d)).map fun a =>
        (2 : ℕ) ^ a.fn).sum + r
    rw [ih (i + d), Nat.add_assoc]

private theorem groups_length (l : PlainGroups) :
    PlainGroups.rec 0 (fun _ _ p m _ s => plainLanesCount p (plainLanesCount m s)) l =
        (storedFunctions l).length := by
  induction l with
  | z => rfl
  | c g c p m l ih =>
    rw [storedFunctions_cons]
    change plainLanesCount p (plainLanesCount m (PlainGroups.rec 0 (fun _ _ p m _ s =>
        plainLanesCount p (plainLanesCount m s)) l)) = _
    rw [lnN_length p _ 0, lnN_length m _ 0, ih]
    simp

private theorem groups_weight (l : PlainGroups) :
    PlainGroups.rec 0 (fun _ _ p m _ s => plainFunctionSet p (plainFunctionSet m s)) l =
        ((storedFunctions l).map fun p => (2 : ℕ) ^ p).sum := by
  induction l with
  | z => rfl
  | c g c p m l ih =>
    rw [storedFunctions_cons]
    change plainFunctionSet p (plainFunctionSet m (PlainGroups.rec 0 (fun _ _ p m _ s =>
        plainFunctionSet p (plainFunctionSet m s)) l)) = _
    rw [lnS_weight p _ 0, lnS_weight m _ 0, ih]
    simp [List.sum_append, List.map_map, Function.comp_def]

/-- Read the group, lane, block and function-index information from the small test. -/
theorem checkPlainShape_parts {G : ℕ} {T : ℕ → ℕ} {t : PlainLabel} (h : checkPlainShape G T t =
    true) :
    plainGroupsSorted G t.l 0 = true ∧ plainGroupSet t.l = labelGroups t.L ∧ checkBlocks t.V.B =
        true ∧ smallPowers t.V.n t.V.x = true ∧
      (∀ a ∈ groupEntries t.l, plainLanesMatch t.V.x (T a.index) a.pos 0 = true ∧
        plainLanesMatch t.V.x (T a.index) a.neg 0 = true ∧ plainLanesSorted a.pos = true ∧
            plainLanesSorted a.neg = true ∧
          plainLaneSet a.pos &&& plainLaneSet a.neg = 0) ∧
      (storedFunctions t.l).length = t.V.n ∧
        ((storedFunctions t.l).map fun p => (2 : ℕ) ^ p).sum + 1 = 2 ^ t.V.n := by
  obtain ⟨L, ⟨n, B, x⟩, l⟩ := t
  change lazyAnd (lazyAnd (plainGroupsSorted G l 0) (Nat.beq (plainGroupSet l) (labelGroups L)))
    (lazyAnd (checkBlocks B) (lazyAnd (smallPowers n x) (lazyAnd (groupsA x T l)
      (lazyAnd (Nat.beq (PlainGroups.rec 0 (fun _ _ p m _ s => plainLanesCount p (plainLanesCount m
          s)) l) n)
        (Nat.beq (PlainGroups.rec 0 (fun _ _ p m _ s => plainFunctionSet p (plainFunctionSet m s)) l
            + 1) (2 ^ n)))))) = true at h
  simp only [lazyAnd_eq, Bool.and_eq_true, groups_length, groups_weight] at h
  exact ⟨h.1.1, Nat.eq_of_beq_eq_true h.1.2, h.2.1, h.2.2.1,
    fun a ha => groupsA_mem h.2.2.2.1 ha,
    Nat.eq_of_beq_eq_true h.2.2.2.2.1, Nat.eq_of_beq_eq_true h.2.2.2.2.2⟩

/-- The test of one group with its numbers. -/
private def groupB (Fs : ℕ → Factor) (R : PackParams) (V : StoredValue) (L : Label) (g : ℕ)
    (a : GroupEntry) : Bool :=
  lazyAnd (checkClass R a.cls) (lazyAnd
    (lazyAnd (Nat.ble (plainLanesEnd a.pos + 1) R.ts) (Nat.ble (plainLanesEnd a.neg + 1) R.ts))
    (lazyAnd (lazyAnd (plainLanesBounded Fs V a.cls (storedLimits R) true a.pos) (plainLanesBounded
        Fs V a.cls (storedLimits R) false a.neg))
      (Nat.beq (plainLanesValue V a.cls (C R) true a.pos + withGroupValue L g false id 0)
        (plainLanesValue V a.cls (C R) false a.neg + withGroupValue L g true id 0))))

/-- The test of all entries for a group with their numbers. -/
private def groupsB (Fs : ℕ → Factor) (R : PackParams) (V : StoredValue) (L : Label) (g : ℕ)
    (l : PlainGroups) : Bool :=
  PlainGroups.rec true (fun g' c p m _ s =>
    Bool.rec s (lazyAnd (groupB Fs R V L g ⟨g', c, p, m⟩) s) (Nat.beq g' g)) l

private theorem groupsB_mem {Fs : ℕ → Factor} {R : PackParams} {V : StoredValue} {L : Label}
    {l : PlainGroups} {a : GroupEntry}
    (h : groupsB Fs R V L a.index l = true) (ha : a ∈ groupEntries l) :
    groupB Fs R V L a.index a = true := by
  induction l with
  | z => simp [groupEntries] at ha
  | c g c p m l ih =>
    change Bool.rec (groupsB Fs R V L a.index l)
      (lazyAnd (groupB Fs R V L a.index ⟨g, c, p, m⟩) (groupsB Fs R V L a.index l))
      (Nat.beq g a.index) = true at h
    simp only [groupEntries, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Nat.beq_refl] at h
      change lazyAnd (groupB Fs R V L g ⟨g, c, p, m⟩) (groupsB Fs R V L g l) = true at h
      rw [lazyAnd_eq, Bool.and_eq_true] at h
      exact h.1
    · apply ih _ ha
      cases heq : Nat.beq g a.index <;> rw [heq] at h
      · exact h
      · change lazyAnd (groupB Fs R V L a.index ⟨g, c, p, m⟩) (groupsB Fs R V L a.index l) =
          true at h
        rw [lazyAnd_eq, Bool.and_eq_true] at h
        exact h.2

/-- Read the numerical check for a listed group. -/
theorem checkPlainInGroup_parts {Fs : ℕ → Factor} {P : ℕ → PackParams} {t : PlainLabel}
    {a : GroupEntry}
    (h : checkPlainInGroup Fs P a.index t = true) (ha : a ∈ groupEntries t.l) :
    smallLabelInGroup (P a.index) a.index t.L = true ∧ a.cls = ⟨(P a.index).w, (P a.index).nz⟩ ∧
      plainLanesEnd a.pos + 1 ≤ (P a.index).ts ∧ plainLanesEnd a.neg + 1 ≤ (P a.index).ts ∧
      plainLanesBounded Fs t.V a.cls (storedLimits (P a.index)) true a.pos = true ∧
      plainLanesBounded Fs t.V a.cls (storedLimits (P a.index)) false a.neg = true ∧
      plainLanesValue t.V a.cls (C (P a.index)) true a.pos + withGroupValue t.L a.index false id 0 =
        plainLanesValue t.V a.cls (C (P a.index)) false a.neg + withGroupValue t.L a.index true id
            0 := by
  cases t with
  | mk L V l =>
    change lazyAnd (smallLabelInGroup (P a.index) a.index L) (groupsB Fs (P a.index) V L a.index l)
        = true at h
    rw [lazyAnd_eq, Bool.and_eq_true] at h
    have hb := groupsB_mem h.2 ha
    simp only [groupB, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hb
    refine ⟨h.1, ?_, hb.2.1.1, hb.2.1.2, hb.2.2.1.1, hb.2.2.1.2, Nat.eq_of_beq_eq_true hb.2.2.2⟩
    have hc := hb.1
    cases hcls : a.cls with
    | mk w nz =>
      rw [hcls] at hc
      simp only [checkClass, lazyAnd_eq, Bool.and_eq_true] at hc
      rw [← Nat.eq_of_beq_eq_true hc.1, ← Nat.eq_of_beq_eq_true hc.2]

/-- A list with distinct in-range keys accounts for all nonzero summands of a range. -/
theorem sum_stored_keys {α M : Type*} [AddCommMonoid M] (l : List α) (k : α → ℕ)
    (f : ℕ → M) {n : ℕ} (hd : (l.map k).Nodup) (hr : ∀ a ∈ l, k a < n)
    (hz : ∀ i < n, i ∉ l.map k → f i = 0) :
    ∑ i ∈ range n, f i = (l.map fun a => f (k a)).sum := by
  have hs : (l.map k).toFinset ⊆ range n := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    exact mem_range.2 (hr a ha)
  rw [← sum_subset hs (fun i hi hnot => hz i (mem_range.1 hi) (by simpa using hnot)),
    List.sum_toFinset f hd, List.map_map]
  rfl

private theorem sum_range_pow_two (n : ℕ) : (∑ p ∈ range n, (2 : ℕ) ^ p) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega

private theorem power_at_most_sum {l : List ℕ} {p : ℕ} (hp : p ∈ l) :
    2 ^ p ≤ (l.map fun i => (2 : ℕ) ^ i).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem hp)

/-- Replacing a repeated exponent by a single higher exponent preserves the weight. -/
private theorem merge_repeated_power {l : List ℕ} (h : ¬l.Nodup) :
    ∃ m : List ℕ, m.length < l.length ∧
      (m.map fun i => (2 : ℕ) ^ i).sum = (l.map fun i => (2 : ℕ) ^ i).sum := by
  classical
  rw [List.nodup_iff_count_le_one, not_forall] at h
  obtain ⟨p, hp⟩ := h
  have hpl : p ∈ l := List.count_pos_iff.1 (by omega : 0 < l.count p)
  have hp' : p ∈ l.erase p := List.count_pos_iff.1 (by rw [List.count_erase]; simp; omega)
  let r := (l.erase p).erase p
  have hperm : l.Perm (p :: p :: r) := (List.perm_cons_erase hpl).trans
    ((List.perm_cons_erase hp').cons p)
  refine ⟨(p + 1) :: r, ?_, ?_⟩
  · have hl := hperm.length_eq
    simp only [List.length_cons] at hl ⊢
    omega
  · rw [(hperm.map (fun i => (2 : ℕ) ^ i)).sum_eq]
    simp [pow_succ]
    omega

private theorem distinct_powers_range {l : List ℕ} {n : ℕ} (hd : l.Nodup)
    (hs : (l.map fun i => (2 : ℕ) ^ i).sum + 1 = 2 ^ n) : l.toFinset = range n := by
  have hsub : l.toFinset ⊆ range n := by
    intro p hp
    have hp' := power_at_most_sum (List.mem_toFinset.1 hp)
    rw [mem_range]
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  refine Finset.Subset.antisymm hsub fun i hi => ?_
  by_contra hnot
  have hlt := sum_lt_sum_of_subset hsub hi hnot (Nat.two_pow_pos i)
    (fun j _ _ => Nat.zero_le (2 ^ j))
  rw [List.sum_toFinset _ hd] at hlt
  have hS := sum_range_pow_two n
  omega

private theorem powers_length {l : List ℕ} {n : ℕ}
    (hs : (l.map fun i => (2 : ℕ) ^ i).sum + 1 = 2 ^ n) : n ≤ l.length := by
  induction hk : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    by_cases hd : l.Nodup
    · have hcard := congrArg Finset.card (distinct_powers_range hd hs)
      simpa [List.toFinset_card_of_nodup hd, hk] using hcard.ge
    · obtain ⟨m, hm, hs'⟩ := merge_repeated_power hd
      have h := ih m.length (by omega) (l := m) (by rw [hs']; exact hs) rfl
      omega

/-- The checked count and binary weight force the function indices to form the whole range. -/
theorem storedFunctions_range {l : List ℕ} {n : ℕ} (hl : l.length = n)
    (hs : (l.map fun i => (2 : ℕ) ^ i).sum + 1 = 2 ^ n) :
    l.Nodup ∧ l.toFinset = range n := by
  have hd : l.Nodup := by
    by_contra hn
    obtain ⟨m, hm, hs'⟩ := merge_repeated_power hn
    have := powers_length (n := n) (l := m) (by rw [hs']; exact hs)
    omega
  exact ⟨hd, distinct_powers_range hd hs⟩

/-! ### The value of a stored label -/

/-- A successful local box check applies to the first matching label entry. -/
private theorem smallG_lookup {R : PackParams} {vs : GroupValues} {g h v : ℕ} {s : Bool}
    (hs : smallInGroup R g vs = true) (hl : groupValue vs g = some (h, s, v)) :
    smallNumber R h v = true := by
  induction vs with
  | z => simp [groupValue] at hl
  | c k j sign value l ih =>
    change Bool.rec (smallInGroup R g l) (lazyAnd (smallNumber R j value) (smallInGroup R g l))
        (Nat.beq k g) = true at hs
    by_cases hk : k = g
    · subst k
      rw [Nat.beq_refl] at hs
      change lazyAnd (smallNumber R j value) (smallInGroup R g l) = true at hs
      rw [lazyAnd_eq, Bool.and_eq_true] at hs
      rw [groupValue, ite_eq_left rfl, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      exact hs.1
    · have hk' : Nat.beq k g = false := by
        rw [← Bool.not_eq_true]
        exact fun hm => hk (Nat.eq_of_beq_eq_true hm)
      rw [hk'] at hs
      simp only [groupValue, hk, ite_false] at hl
      exact ih hs hl

/-- The existing value soundness lemma also applies with a box check for just one group. -/
private theorem val_sound_at {R : PackParams} {L : Label} {g : ℕ} (h : smallLabelInGroup R g L =
    true) (hR : ParamsFit R) :
    labelNumber L g = ∑ i ∈ range R.ts, ev ((2 : ℤ) ^ R.w) (2 ^ (R.w * R.nz)) (labelPoly R L g i) *
      2 ^ (R.w * R.nz * R.nh * i) ∧ ∀ i, Bd (labelPoly R L g i) (2 ^ R.ht) R.zm R.em := by
  change smallInGroup R g L.vs = true at h
  rcases hl : groupValue L.vs g with _ | ⟨k, s, v⟩
  · exact ⟨by simp [labelNumber, labelPoly, hl], fun i => by
      simpa only [labelPoly, hl] using Bd.zero _ _ _⟩
  · let L' : Label := ⟨L.id, L.key, .c g k s v .z⟩
    have hl' : groupValue L'.vs g = some (k, s, v) := by simp [L', groupValue]
    have hs : smallLabel (fun _ => R) L' = true := by
      change lazyAnd (smallNumber R k v) true = true
      rw [lazyAnd_eq, smallG_lookup h hl]
      rfl
    simpa only [labelNumber, labelPoly, hl, hl'] using labelNumber_sound (g := g) hs rfl hR

/-- The signed group value is the difference of the two unsigned lookups. -/
private theorem valI_eq_app (L : Label) (g : ℕ) :
    labelNumber L g = (withGroupValue L g true id 0 : ℤ) - (withGroupValue L g false id 0 : ℤ) := by
  simp only [labelNumber, withGroupValue_eq]
  rcases groupValue L.vs g with _ | ⟨_, s, _⟩
  · simp
  · cases s <;> simp

/-- The allowed coefficient bound for the difference fits in a signed digit. -/
private theorem stored_diff_bound {R : PackParams} (h : checkParams R = true) :
    2 * (2 ^ R.ht + 2 ^ (R.w - 2)) < 2 ^ R.w := by
  obtain ⟨hp, hn, _, _, _⟩ := stored_params h
  have hraw : R.nr * 2 ^ R.ht < 2 ^ (R.w - 1) := by
    change lazyAnd (Nat.ble (R.ht + 1) R.w) (lazyAnd
      (Nat.blt (R.nr * 2 ^ R.ht) (2 ^ (R.w - 1))) _) = true at hp
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.blt_eq] at hp
    exact hp.2.1
  have hh := (Nat.mul_le_mul_right (2 ^ R.ht) hn).trans_lt hraw
  have hw : 2 ≤ R.w := by
    by_contra! hw
    rw [show R.w - 1 = 0 by omega, pow_zero] at hh
    have := Nat.two_pow_pos R.ht
    omega
  have h₁ : (2 : ℕ) ^ (R.w - 1) = 2 ^ (R.w - 2) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have h₂ : (2 : ℕ) ^ R.w = 2 ^ (R.w - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  omega

/-- The matching packed integers force equality of every polynomial lane. -/
private theorem lanes_from_encoding {R : PackParams} {L : Label} {g : ℕ} {Q : ℕ → Pol2}
    (hP : checkParams R = true) (hL : smallLabelInGroup R g L = true)
    (hQ : ∀ i, Bd (Q i) (2 ^ (R.w - 2)) R.nz R.nh)
    (hnum : labelNumber L g = ∑ i ∈ range R.ts, ev ((2 : ℤ) ^ R.w) (2 ^ (R.w * R.nz)) (Q i) *
      2 ^ (C R * i)) :
    ∀ i < R.ts, labelPoly R L g i = Q i := by
  have hf := paramsFit_of_admissible (stored_params hP).1
  have hv := val_sound_at hL hf
  have hC : C R = R.w * R.nz * R.nh := rfl
  rw [hC] at hnum
  have hd (i : ℕ) : Bd (labelPoly R L g i - Q i) (2 ^ R.ht + 2 ^ (R.w - 2)) R.nz R.nh := by
    have hp := (hv.2 i).mono le_rfl hf.2.1 hf.2.2
    have hm : Bd (-Q i) (2 ^ (R.w - 2)) R.nz R.nh := by
      refine ⟨fun j k => ?_, fun j k hj => ?_, fun j k hk => ?_⟩
      · rw [RowCert.co_neg, abs_neg]
        exact (hQ i).abs j k
      · rw [RowCert.co_neg, (hQ i).degx j k hj, neg_zero]
      · rw [RowCert.co_neg, (hQ i).degy j k hk, neg_zero]
    simpa only [sub_eq_add_neg] using hp.add hm
  have he := lanes_eq_zero ({()} : Finset Unit) (c := fun _ => 1) (q := fun _ => 1)
    (N := fun _ i => labelPoly R L g i - Q i) (H := 2 ^ R.ht + 2 ^ (R.w - 2))
    (w := R.w) (nz := R.nz) (nh := R.nh) (zm := R.nz) (em := R.nh) (ts := R.ts)
    (dz := 0) (de := 0) (b := (2 : ℤ) ^ (R.w * R.nz * R.nh * R.ts)) (k := 0)
    (fun _ _ => Fac.one) (fun _ _ => hd) (by simpa using stored_diff_bound hP)
    (by simp) (by simp) le_rfl (by
      change ∑ _ ∈ ({()} : Finset Unit), ev ((2 : ℤ) ^ R.w) (2 ^ (R.w * R.nz)) (1 : Pol2) *
        ∑ i ∈ range R.ts, ev ((2 : ℤ) ^ R.w) (2 ^ (R.w * R.nz)) (labelPoly R L g i - Q i) *
          2 ^ (C R * i) = _
      simp only [sum_singleton, map_one, one_mul, map_sub, sub_mul, sum_sub_distrib, mul_zero, hC]
      exact sub_eq_zero.mpr (hv.1.symm.trans hnum))
  intro i hi
  exact sub_eq_zero.mp (by simpa using he i hi)

/-- Place the polynomial of each listed entry at its index, with zero in unlisted lanes. -/
private def laneAt (A : LaneEntry → Pol2) : List LaneEntry → ℕ → Pol2
  | [], _ => 0
  | a :: l, i => if a.index = i then A a else laneAt A l i

private theorem laneAt_mem (A : LaneEntry → Pol2) {l : List LaneEntry} {a : LaneEntry}
    (hd : (l.map LaneEntry.index).Nodup) (ha : a ∈ l) : laneAt A l a.index = A a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [laneAt]
    · have hb : b.index ≠ a.index := by
        intro hh
        exact hd.1 (hh ▸ List.mem_map_of_mem ha)
      simp only [laneAt, hb, ite_false]
      exact ih hd.2 ha

private theorem laneAt_absent (A : LaneEntry → Pol2) {l : List LaneEntry} {i : ℕ}
    (hi : i ∉ l.map LaneEntry.index) : laneAt A l i = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : i ≠ a.index ∧ i ∉ l.map LaneEntry.index := by
      simpa only [List.map_cons, List.mem_cons, not_or] using hi
    simp only [laneAt, h.1.symm, ite_false]
    exact ih h.2

/-- A lane lookup inherits the bounds of the listed polynomials. -/
private theorem laneAt_bd (A : LaneEntry → Pol2) {l : List LaneEntry} {B z e : ℕ}
    (hd : (l.map LaneEntry.index).Nodup) (hA : ∀ a ∈ l, Bd (A a) B z e) (i : ℕ) :
    Bd (laneAt A l i) B z e := by
  classical
  by_cases hi : i ∈ l.map LaneEntry.index
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    rw [laneAt_mem A hd ha]
    exact hA a ha
  · rw [laneAt_absent A hi]
    exact Bd.zero _ _ _

/-- Expanding the signed lane lists gives the checked group integer. -/
private theorem group_encoded {Fs : ℕ → Factor} {R : PackParams} {t : PlainLabel} {a : GroupEntry}
    (ht : ∀ u ∈ a.lanes, u.index < R.ts)
    (hd : (a.lanes.map LaneEntry.index).Nodup)
    (hb : plainLanesBounded Fs t.V a.cls (storedLimits R) true a.pos = true)
    (hm : plainLanesBounded Fs t.V a.cls (storedLimits R) false a.neg = true)
    (he : plainLanesValue t.V a.cls (C R) true a.pos + withGroupValue t.L a.index false id 0 =
      plainLanesValue t.V a.cls (C R) false a.neg + withGroupValue t.L a.index true id 0)
    (A : LaneEntry → Pol2)
    (hA : ∀ u ∈ a.lanes, ev ((2 : ℤ) ^ R.w) (2 ^ (R.w * R.nz)) (A u) =
      ((numeratorDigits a.cls t.V u.fn : ℤ) - numeratorBias a.cls t.V u.fn) * (cofactorValue u.cof :
          ℤ)) :
    labelNumber t.L a.index = ∑ i ∈ range R.ts, ev ((2 : ℤ) ^ R.w) (2 ^ (R.w * R.nz))
        (laneAt A a.lanes i) *
      2 ^ (C R * i) := by
  symm
  calc
    _ = (a.lanes.map fun u => ev ((2 : ℤ) ^ R.w) (2 ^ (R.w * R.nz)) (laneAt A a.lanes u.index) *
          2 ^ (C R * u.index)).sum := by
      apply sum_stored_keys _ LaneEntry.index _ hd ht
      intro i _ hi
      simp [laneAt_absent A hi]
    _ = (a.lanes.map fun u => ((numeratorDigits a.cls t.V u.fn : ℤ) - numeratorBias a.cls t.V u.fn)
        *
          (cofactorValue u.cof : ℤ) * 2 ^ (C R * u.index)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro u hu
      rw [laneAt_mem A hd hu, hA u hu]
    _ = (plainLanesValue t.V a.cls (C R) true a.pos : ℤ) - (plainLanesValue t.V a.cls (C R) false
        a.neg : ℤ) := by
      rw [GroupEntry.lanes, List.map_append, List.sum_append,
        plainLanesValue_signed (C' := C R) hb, plainLanesValue_signed (C' := C R) hm]
      simp [sub_eq_add_neg]
    _ = labelNumber t.L a.index := by
      rw [valI_eq_app]
      have heZ := congrArg (fun n : ℕ => (n : ℤ)) he
      push_cast at heZ
      linarith only [heZ]

/-- In either sign list, each lane has both a function match and checked numerical bounds. -/
private theorem group_lane_checks {Fs : ℕ → Factor} {T : ℕ → ℕ} {R : PackParams} {V : StoredValue}
    {a : GroupEntry}
    (hp : plainLanesMatch V.x (T a.index) a.pos 0 = true) (hm : plainLanesMatch V.x (T a.index)
        a.neg 0 = true)
    (hbp : plainLanesBounded Fs V a.cls (storedLimits R) true a.pos = true)
    (hbm : plainLanesBounded Fs V a.cls (storedLimits R) false a.neg = true) {u : LaneEntry}
        (hu : u ∈ a.lanes) :
    checkFunction V.x (T a.index) u.fn u.index u.cof = true ∧ checkCofactor Fs a.cls u.cof = true ∧
      boundsLe (storedLimits R) (numeratorBounds V u.fn + cofactorBounds Fs u.cof) = true := by
  rcases List.mem_append.1 hu with hu | hu
  · exact ⟨plainLanesMatch_mem hp hu, (plainLanesBounded_mem hbp hu).2⟩
  · exact ⟨plainLanesMatch_mem hm hu, (plainLanesBounded_mem hbm hu).2⟩

/-- The lanes of a listed group contribute exactly their functions to the table value. -/
private theorem group_table (hblock : BlockSound) (hcof : CofactorSound)
    {Fs : ℕ → Factor} {P : ℕ → PackParams} {T : ℕ → ℕ} {t : PlainLabel} {a : GroupEntry}
    (ha : a ∈ groupEntries t.l) (hP : checkParams (P a.index) = true)
    (hBs : checkBlocks t.V.B = true) (hx : smallPowers t.V.n t.V.x = true)
    (hfn : ∀ u ∈ a.lanes, u.fn < t.V.n)
    (hA : plainLanesMatch t.V.x (T a.index) a.pos 0 = true ∧ plainLanesMatch t.V.x (T a.index) a.neg
        0 = true ∧
      plainLanesSorted a.pos = true ∧ plainLanesSorted a.neg = true ∧ plainLaneSet a.pos &&&
          plainLaneSet a.neg = 0)
    (hSG : checkPlainInGroup Fs P a.index t = true)
    (J : ℕ → ℂ) (z e : ℂ) (hFs : ∀ j < 64, ev z e (Fs j).pol ≠ 0) :
    ∑ i ∈ range (P a.index).ts, ev z e (labelPoly (P a.index) t.L a.index i) *
      laneValue Fs J z e T a.index i = (a.lanes.map fun u => storedFunctionValue Fs J z e t.V
          u.fn).sum := by
  classical
  let R := P a.index
  change checkParams R = true at hP
  obtain ⟨hL, hcls, htp, htm, hbp, hbm, he⟩ := checkPlainInGroup_parts hSG ha
  obtain ⟨hap, ham, hdp, hdm, hmask⟩ := hA
  have hd := groupEntry_lanes_nodup a hdp hdm hmask
  have hr (u : LaneEntry) (hu : u ∈ a.lanes) : u.index < R.ts := by
    rcases List.mem_append.1 hu with hu | hu
    · have h := (laneEntries_bounds (i := 0) hu).2
      exact lt_of_le_of_lt (by simpa using h) htp
    · have h := (laneEntries_bounds (i := 0) hu).2
      exact lt_of_le_of_lt (by simpa using h) htm
  have hEntry (u : LaneEntry) :
      ∃ q : Pol2, u ∈ a.lanes →
        Bd q (2 ^ (R.w - 2)) R.nz R.nh ∧
        ev ((2 : ℤ) ^ R.w) (2 ^ (R.w * R.nz)) q =
          ((numeratorDigits a.cls t.V u.fn : ℤ) - numeratorBias a.cls t.V u.fn) * (cofactorValue
              u.cof : ℤ) ∧
        ev z e q * laneValue Fs J z e T a.index u.index = storedFunctionValue Fs J z e t.V u.fn :=
            by
    by_cases hu : u ∈ a.lanes
    · obtain ⟨hf, hc, hb⟩ := group_lane_checks hap ham hbp hbm hu
      rw [hcls] at hc
      obtain ⟨q, hq, hqv, hqC⟩ := storedEntry_sound hblock hcof hP hBs hx (hfn u hu) hf hc hb
      rw [← hcls] at hqv
      exact ⟨q, fun _ => ⟨hq, hqv, hqC J z e hFs⟩⟩
    · exact ⟨0, fun hn => (hu hn).elim⟩
  choose A hA using hEntry
  have henc := group_encoded hr hd hbp hbm he A (fun u hu => (hA u hu).2.1)
  have hlanes := lanes_from_encoding hP hL (laneAt_bd A hd (fun u hu => (hA u hu).1)) henc
  calc
    _ = ∑ i ∈ range R.ts, ev z e (laneAt A a.lanes i) * laneValue Fs J z e T a.index i := by
      exact sum_congr rfl fun i hi => by rw [hlanes i (mem_range.1 hi)]
    _ = (a.lanes.map fun u => ev z e (laneAt A a.lanes u.index) * laneValue Fs J z e T a.index
        u.index).sum := by
      apply sum_stored_keys _ LaneEntry.index _ hd hr
      intro i _ hi
      simp [laneAt_absent A hi]
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro u hu
      rw [laneAt_mem A hd hu, (hA u hu).2.2]

/-- A group missing from the checked list has zero polynomial in every lane. -/
private theorem valP_absent {l : PlainGroups} {L : Label} {g : ℕ} (hg : g ∉ (groupEntries l).map
    GroupEntry.index)
    (h : plainGroupSet l = labelGroups L) (R : PackParams) (i : ℕ) : labelPoly R L g i = 0 := by
  have hbit : (plainGroupSet l).testBit g = false := by
    rw [← Bool.not_eq_true, plainGroupSet_testBit]
    exact hg
  rw [h] at hbit
  change (valueGroups L.vs).testBit g = false at hbit
  rw [valueGroups_testBit] at hbit
  have hl : groupValue L.vs g = none := by simpa using hbit
  simp [labelPoly, hl]

/-- Flattening the group and lane sums follows the list of function indices. -/
private theorem sum_stored_functions {M : Type*} [AddMonoid M] (l : PlainGroups) (f : ℕ → M) :
    ((groupEntries l).map fun a => (a.lanes.map fun u => f u.fn).sum).sum =
      ((storedFunctions l).map f).sum := by
  rw [storedFunctions, List.map_map]
  generalize groupEntries l = valueGroups
  induction valueGroups with
  | nil => rfl
  | cons a valueGroups ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      Function.comp_def, ih]

/-- The block and cofactor soundness statements imply soundness of the stored label. -/
theorem storedFromParts : StoredFromParts := by
  intro hblock hcof Fs P G T t hP hSA hSG J z e hFs
  obtain ⟨hGs, hmask, hBs, hx, hA, hlen, hweight⟩ := checkPlainShape_parts hSA
  obtain ⟨hgr, hgNd⟩ := groupEntries_sorted hGs
  obtain ⟨hfNd, hfRange⟩ := storedFunctions_range hlen hweight
  have hf (a : GroupEntry) (ha : a ∈ groupEntries t.l) (u : LaneEntry) (hu : u ∈ a.lanes) :
      u.fn < t.V.n := by
    have hu' : u.fn ∈ storedFunctions t.l := List.mem_map_of_mem (List.mem_flatMap.2 ⟨a, ha, hu⟩)
    exact mem_range.1 (hfRange ▸ List.mem_toFinset.2 hu')
  let F := fun g => ∑ i ∈ range (P g).ts, ev z e (labelPoly (P g) t.L g i) * laneValue Fs J z e T g
      i
  have hzero (g : ℕ) (_ : g < G) (hg : g ∉ (groupEntries t.l).map GroupEntry.index) : F g = 0 := by
    simp [F, valP_absent hg hmask]
  calc
    tableValue P G (laneValue Fs J z e T) z e t.L = ((groupEntries t.l).map fun a =>
        F a.index).sum :=
      sum_stored_keys _ GroupEntry.index F hgNd (fun a ha => (hgr a ha).2) hzero
    _ = ((groupEntries t.l).map fun a => (a.lanes.map fun u => storedFunctionValue Fs J z e t.V
        u.fn).sum).sum := by
      apply congrArg List.sum
      refine List.map_congr_left fun a ha => ?_
      have hg := (hgr a ha).2
      exact group_table hblock hcof ha (hP _ hg) hBs hx (hf a ha) (hA a ha) (hSG _ hg) J z e hFs
    _ = ((storedFunctions t.l).map (storedFunctionValue Fs J z e t.V)).sum :=
      sum_stored_functions _ _
    _ = t.V.val Fs J z e := by
      rw [← List.sum_toFinset _ hfNd, hfRange]
      rfl

/-- **An accepted stored label has the value of its functions.** -/
theorem storedSound : StoredSound := storedFromParts blockSound cofactorSound


end

end QED.Algebra.RatCert.Replay

end

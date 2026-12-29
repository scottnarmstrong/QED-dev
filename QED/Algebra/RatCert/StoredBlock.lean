/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Stored

/-!
# Stored labels: the blocks of the numerators
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset
open QED.Algebra.RowCert (ev)

noncomputable section

/-! ## Packed natural numbers -/

/-- Pack the first `n` digits, with `w` bits allocated to each digit. -/
private def packDigits (w n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * 2 ^ (w * i)

/-- Read the digit at index `i` in base `2 ^ w`. -/
private def readDigit (w x i : ℕ) : ℕ :=
  x / 2 ^ (w * i) % 2 ^ w

/-- Only the digits within the pack affect its value. -/
private theorem pack_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    packDigits w n f = packDigits w n g := by
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

/-- The first `m` digits precede the remaining `n` digits. -/
private theorem pack_append (w m n : ℕ) (f : ℕ → ℕ) :
    packDigits w (m + n) f =
      packDigits w m f + packDigits w n (fun i => f (m + i)) * 2 ^ (w * m) := by
  simp only [packDigits, sum_range_add, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_add, pow_add]
  ac_rfl

/-- A pack of one digit has the value of that digit. -/
private theorem pack_one (w : ℕ) (f : ℕ → ℕ) : packDigits w 1 f = f 0 := by
  simp [packDigits]

/-- The first digit sits below all the digits in the tail. -/
private theorem pack_succ (w n : ℕ) (f : ℕ → ℕ) :
    packDigits w (n + 1) f = f 0 + packDigits w n (fun i => f (i + 1)) * 2 ^ w := by
  rw [Nat.add_comm n 1, pack_append, pack_one, Nat.mul_one]
  simp only [Nat.add_comm 1]

/-- Digits that fit in their allotted bits give a pack that fits in `w * n` bits. -/
private theorem pack_lt {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) :
    packDigits w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [packDigits]
  | succ n ih =>
    have hprev := ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have hlast := hf n (Nat.lt_succ_self n)
    unfold packDigits at hprev ⊢
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    calc
      _ < 2 ^ (w * n) + f n * 2 ^ (w * n) := Nat.add_lt_add_right hprev _
      _ = (f n + 1) * 2 ^ (w * n) := by rw [add_mul, one_mul, Nat.add_comm]
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlast)
      _ = _ := Nat.mul_comm _ _

/-- Padding a pack with zero digits leaves its value unchanged. -/
private theorem pack_pad {w n m : ℕ} {f : ℕ → ℕ} (hn : n ≤ m)
    (hf : ∀ i, n ≤ i → f i = 0) : packDigits w m f = packDigits w n f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pack_append]
  have hz : packDigits w k (fun i => f (n + i)) = 0 := by
    apply sum_eq_zero
    intro i _
    simp only [hf (n + i) (Nat.le_add_right _ _), zero_mul]
  rw [hz, zero_mul, add_zero]

/-- A window of a pack contains the requested digits, using zero padding above its end. -/
private theorem pack_window {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i < 2 ^ w)
    (hz : ∀ i, n ≤ i → f i = 0) (o a : ℕ) :
    packDigits w n f / 2 ^ (w * o) % 2 ^ (w * a) =
      packDigits w a (fun i => f (o + i)) := by
  have headFits : packDigits w o f < 2 ^ (w * o) := pack_lt fun i _ => hf i
  have fieldFits : packDigits w a (fun i => f (o + i)) < 2 ^ (w * a) :=
    pack_lt fun i _ => hf (o + i)
  rw [← pack_pad (w := w) (m := o + (a + n)) (by omega) hz, pack_append w o,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt headFits, zero_add,
    pack_append w a, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt fieldFits]

/-- A digit always fits in its own width. -/
private theorem readDigit_lt (w x i : ℕ) : readDigit w x i < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Digits past the bit bound of a number are zero. -/
private theorem readDigit_zero {w x n i : ℕ} (hx : x < 2 ^ (w * n)) (hi : n ≤ i) :
    readDigit w x i = 0 := by
  unfold readDigit
  rw [Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
    (Nat.mul_le_mul_left w hi))), Nat.zero_mod]

/-- Packing preserves pointwise addition. -/
private theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    packDigits w n (fun i => f i + g i) = packDigits w n f + packDigits w n g := by
  simp only [packDigits, add_mul, sum_add_distrib]

/-- A common factor of all the digits factors out of the pack. -/
private theorem pack_mul (w n : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    packDigits w n (fun i => f i * c) = packDigits w n f * c := by
  simp only [packDigits, sum_mul, Nat.mul_right_comm]

/-- AND operates separately on the low `w` bits and the remaining bits. -/
private theorem land_halves {w a b : ℕ} (x y : ℕ) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    ((a + x * 2 ^ w) &&& (b + y * 2 ^ w)) = (a &&& b) + (x &&& y) * 2 ^ w := by
  rw (occs := [1]) [← Nat.mod_add_div' ((a + x * 2 ^ w) &&& (b + y * 2 ^ w)) (2 ^ w)]
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow]
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    zero_add]

/-- AND of two packs applies AND at each digit position. -/
private theorem land_pack {w n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    packDigits w n f &&& packDigits w n g = packDigits w n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [packDigits]
  | succ n ih =>
    simp only [pack_succ]
    rw [land_halves _ _ (hf 0 (Nat.zero_lt_succ n)) (hg 0 (Nat.zero_lt_succ n)),
      ih (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))
         (fun i hi => hg (i + 1) (Nat.succ_lt_succ hi))]

/-- Regroup adjacent digits into double-width digits. -/
private theorem pack_pairs (w n : ℕ) (f : ℕ → ℕ) :
    packDigits w (2 * n) f =
      packDigits (w * 2) n (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w) := by
  induction n with
  | zero => simp [packDigits]
  | succ n ih =>
    rw [Nat.mul_succ, pack_append, ih, pack_append (w * 2) n 1, pack_one,
      pack_succ w 1, pack_one]
    simp only [Nat.add_zero, ← Nat.mul_assoc]

/-- The low and high halves of a double-width digit are the corresponding single digits. -/
private theorem readDigit_pair (w x i : ℕ) :
    readDigit (w * 2) x i % 2 ^ w = readDigit w x (2 * i) ∧
    readDigit (w * 2) x i / 2 ^ w = readDigit w x (2 * i + 1) := by
  unfold readDigit
  rw [Nat.mul_assoc w 2 i]
  constructor <;> simp only [Nat.mul_two w, pow_add, Nat.mul_succ,
    Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]

/-! ## Spreading digits -/

/-- Each step of `doubledCopies` doubles the number of copies. -/
private theorem dup_pack (x w k : ℕ) : doubledCopies x w k = packDigits w (2 ^ k) (fun _ => x) := by
  induction k with
  | zero => exact (pack_one w (fun _ => x)).symm
  | succ k ih =>
    change doubledCopies x w k + (doubledCopies x w k <<< (w * 2 ^ k)) = _
    rw [Nat.shiftLeft_eq, ih, pow_succ, Nat.mul_two, pack_append]

/-- The move widens the gap between the halves in each packed digit. -/
private theorem move_packed (r s n : ℕ) (f : ℕ → ℕ) (hrs : r ≤ s)
    (hf : ∀ i < n, f i < 2 ^ (r * 2)) :
    moveUp (packDigits (s * 2) n f)
        (packDigits (s * 2) n f &&& packDigits (s * 2) n (fun _ => ones r)) (s - r) =
      packDigits (s * 2) n (fun i => f i % 2 ^ r + f i / 2 ^ r * 2 ^ s) := by
  have hmaskFit : ones r < 2 ^ (s * 2) := by
    change 2 ^ r - 1 < _
    exact (Nat.sub_lt (Nat.two_pow_pos r) Nat.zero_lt_one).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (hrs.trans (by omega)))
  have hmask : packDigits (s * 2) n f &&& packDigits (s * 2) n (fun _ => ones r) =
      packDigits (s * 2) n (fun i => f i % 2 ^ r) := by
    rw [land_pack (fun i hi => (hf i hi).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.mul_le_mul_right 2 hrs))) (fun _ _ => hmaskFit)]
    apply pack_congr
    intro i _
    exact Nat.and_two_pow_sub_one_eq_mod (f i) r
  have hsplit : packDigits (s * 2) n f =
      packDigits (s * 2) n (fun i => f i % 2 ^ r) +
        packDigits (s * 2) n (fun i => f i / 2 ^ r) * 2 ^ r := by
    rw [← pack_mul, ← pack_add]
    exact pack_congr fun i _ => (Nat.mod_add_div' (f i) (2 ^ r)).symm
  rw [hmask, hsplit]
  change packDigits (s * 2) n (fun i => f i % 2 ^ r) +
    ((packDigits (s * 2) n (fun i => f i % 2 ^ r) +
      packDigits (s * 2) n (fun i => f i / 2 ^ r) * 2 ^ r -
      packDigits (s * 2) n (fun i => f i % 2 ^ r)) <<< (s - r)) = _
  rw [Nat.add_sub_cancel_left, Nat.shiftLeft_eq, Nat.mul_assoc, ← pow_add,
    Nat.add_sub_of_le hrs, ← pack_mul, ← pack_add]

/-- The last `k` steps of the `spread` recursion with its original depth held fixed. -/
private def spreadCore (p q L k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun x => x) (fun j next x =>
    next (moveUp x (x &&& doubledCopies (ones (p * 2 ^ j)) (q * 2 ^ (j + 1)) (L - (j + 1)))
      (2 ^ j * (q - p)))) k

/-- Before the last `k` steps, each pack digit contains `2 ^ k` original digits. -/
private def spreadStage (p q L k x : ℕ) : ℕ :=
  packDigits (q * 2 ^ k) (2 ^ (L - k)) (readDigit (p * 2 ^ k) x)

/-- One step replaces each double block with its two halves at the new spacing. -/
private theorem spread_step {p q L k : ℕ} (hpq : p ≤ q) (hk : k + 1 ≤ L) (x : ℕ) :
    moveUp (spreadStage p q L (k + 1) x)
      (spreadStage p q L (k + 1) x &&&
        doubledCopies (ones (p * 2 ^ k)) (q * 2 ^ (k + 1)) (L - (k + 1))) (2 ^ k * (q - p)) =
      spreadStage p q L k x := by
  have hcount : 2 ^ (L - k) = 2 * 2 ^ (L - (k + 1)) := by
    rw [show L - k = (L - (k + 1)) + 1 by omega, pow_succ']
  have hshift : 2 ^ k * (q - p) = q * 2 ^ k - p * 2 ^ k := by
    rw [Nat.mul_comm (2 ^ k), Nat.sub_mul]
  simp only [spreadStage, pow_succ (2 : ℕ) k, ← Nat.mul_assoc, hcount, hshift, dup_pack]
  rw [move_packed _ _ _ _ (Nat.mul_le_mul_right (2 ^ k) hpq) (fun i _ => readDigit_lt _ _ i),
    pack_pairs (q * 2 ^ k)]
  exact pack_congr fun i _ => by
    rw [(readDigit_pair (p * 2 ^ k) x i).1, (readDigit_pair (p * 2 ^ k) x i).2]

/-- The remaining steps carry any intermediate stage to the fully spread digits. -/
private theorem spreadCore_eq {p q : ℕ} (hpq : p ≤ q) (L x k : ℕ) (hk : k ≤ L) :
    spreadCore p q L k (spreadStage p q L k x) = spreadStage p q L 0 x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let y := spreadStage p q L (k + 1) x
    change spreadCore p q L k
      (moveUp y (y &&& doubledCopies (ones (p * 2 ^ k)) (q * 2 ^ (k + 1)) (L - (k + 1)))
        (2 ^ k * (q - p))) = _
    rw [spread_step hpq hk x]
    exact ih (Nat.le_of_succ_le hk)

/-- `spread` retains each digit and gives it the wider stride `q`. -/
private theorem spread_eq {p q L x : ℕ} (hpq : p ≤ q) (hx : x < 2 ^ (p * 2 ^ L)) :
    spread p q L x = packDigits q (2 ^ L) (readDigit p x) := by
  have hstart : spreadStage p q L L x = x := by
    simp only [spreadStage, Nat.sub_self, pow_zero, pack_one, readDigit, Nat.mul_zero,
      Nat.div_one, Nat.mod_eq_of_lt hx]
  have h := spreadCore_eq hpq L x L (Nat.le_refl L)
  rw [hstart] at h
  change spreadCore p q L L x = _
  simpa only [spreadStage, pow_zero, Nat.mul_one, Nat.sub_zero] using h

/-! ## Rows and polynomial evaluation -/

/-- An accepted block has positive digit width, room for its rows, and a bounded payload. -/
private theorem okBk_bounds {B : DigitBlock} (h : checkBlock B = true) :
    1 ≤ B.b ∧ B.z * 2 ^ B.l2 ≤ 2 ^ B.l1 ∧ B.x < 2 ^ (B.b * (B.z * 2 ^ B.l2)) := by
  rcases B with ⟨b, z, l1, l2, x⟩
  simp only [checkBlock, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, twoPow] at h
  refine ⟨h.1.1, h.2.1, ?_⟩
  change x < 2 ^ (b * (z * 2 ^ l2))
  have h1 : x / 2 ^ (b * z * 2 ^ l2) = 0 := by
    have h2 := Nat.eq_of_beq_eq_true h.2.2
    rwa [← Nat.shiftRight_eq_div_pow]
  rw [← Nat.mul_assoc]
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 h1

/-- The unsigned digits of row `j`, packed at stride `w`. -/
private def unsignedRow (w : ℕ) (B : DigitBlock) (j : ℕ) : ℕ :=
  packDigits w B.z (fun i => readDigit B.b B.x (B.z * j + i))

/-- A row fits in the width of its class when both dimensions fit. -/
private theorem unsignedRow_lt {w nz : ℕ} {B : DigitBlock} (hb : B.b ≤ w) (hz : B.z ≤ nz)
    (j : ℕ) : unsignedRow w B j < 2 ^ (w * nz) := by
  have hrow : unsignedRow w B j < 2 ^ (w * B.z) := by
    apply pack_lt
    intro i _
    exact (readDigit_lt _ _ _).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hb)
  exact hrow.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left w hz))

/-- Every unsigned row past the block's capacity is zero. -/
private theorem unsignedRow_zero {w : ℕ} {B : DigitBlock} (hx : B.x < 2 ^ (B.b * (B.z * 2 ^ B.l2)))
    {j : ℕ} (hj : 2 ^ B.l2 ≤ j) : unsignedRow w B j = 0 := by
  unfold unsignedRow packDigits
  apply sum_eq_zero
  intro i _
  have hi : B.z * 2 ^ B.l2 ≤ B.z * j + i :=
    (Nat.mul_le_mul_left B.z hj).trans (Nat.le_add_right _ _)
  simp only [readDigit_zero hx hi, zero_mul]

/-- The first spread widens the digits and the second spread widens the rows. -/
private theorem blk_pack {c : DigitClass} {B : DigitBlock} (hb : B.b ≤ c.w) (hz : B.z ≤ c.nz)
    (hn : B.z * 2 ^ B.l2 ≤ 2 ^ B.l1) (hx : B.x < 2 ^ (B.b * (B.z * 2 ^ B.l2))) :
    spreadBlock c B = packDigits (c.w * c.nz) (2 ^ B.l2) (unsignedRow c.w B) := by
  let d := readDigit B.b B.x
  let n := B.z * 2 ^ B.l2
  have hd (i : ℕ) : d i < 2 ^ c.w :=
    (readDigit_lt _ _ i).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hb)
  have hzero (i : ℕ) (hi : n ≤ i) : d i = 0 := readDigit_zero hx hi
  have hp : spread B.b c.w B.l1 B.x = packDigits c.w n d :=
    (spread_eq hb (hx.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.mul_le_mul_left B.b hn)))).trans (pack_pad hn hzero)
  have hsize : packDigits c.w n d < 2 ^ ((c.w * B.z) * 2 ^ B.l2) := by
    simpa only [n, Nat.mul_assoc] using (pack_lt (n := n) fun i _ => hd i)
  have hblk : spreadBlock c B = spread (c.w * B.z) (c.w * c.nz) B.l2
      (spread B.b c.w B.l1 B.x) := by
    cases c
    cases B
    rfl
  rw [hblk, hp, spread_eq (Nat.mul_le_mul_left c.w hz) hsize]
  refine pack_congr fun j _ => ?_
  simpa only [d, readDigit, unsignedRow, Nat.mul_assoc] using
    pack_window hd hzero (B.z * j) B.z

/-- Extracting a field of the widened block keeps precisely its requested rows. -/
private theorem fld_blk_eq {c : DigitClass} {B : DigitBlock} (hok : checkBlock B = true) (hb : B.b ≤
    c.w)
    (hz : B.z ≤ c.nz) (o a : ℕ) :
    bitField (spreadBlock c B) (rows c o) (rows c a) =
      packDigits (c.w * c.nz) a (fun j => unsignedRow c.w B (o + j)) := by
  obtain ⟨_, hn, hx⟩ := okBk_bounds hok
  have hrows (t : ℕ) : rows c t = (c.w * c.nz) * t := by cases c; rfl
  simp only [bitField, hrows, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, twoPow, blk_pack hb hz
      hn hx]
  exact pack_window (unsignedRow_lt hb hz) (fun _ hj => unsignedRow_zero hx hj) o a

/-- The stored offset repeats the same bias in each position of each requested row. -/
private theorem bs_eq_pack {c : DigitClass} {B : DigitBlock} (hb0 : 1 ≤ B.b) (hb : B.b ≤ c.w)
    (hz : B.z ≤ c.nz) (a : ℕ) :
    blockBias c B.b B.z a =
      packDigits (c.w * c.nz) a (fun _ => packDigits c.w B.z (fun _ => 2 ^ (B.b - 1))) := by
  have hbias : 2 ^ (B.b - 1) < 2 ^ c.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hrow : copies (2 ^ (B.b - 1)) c.w B.z < 2 ^ (c.w * c.nz) := by
    rw [repEq _ _ _ hbias]
    exact (pack_lt (w := c.w) (n := B.z) (f := fun _ => 2 ^ (B.b - 1))
      (fun _ _ => hbias)).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
        (Nat.mul_le_mul_left c.w hz))
  have hbs : blockBias c B.b B.z a = copies (copies (2 ^ (B.b - 1)) c.w B.z) (c.w * c.nz) a := by
    cases c
    rfl
  rw [hbs, repEq _ _ _ hrow, repEq _ _ _ hbias]
  rfl

/-- Subtracting the biases gives the signed digits used in `DigitBlock.pol`. -/
private theorem block_value {c : DigitClass} {B : DigitBlock} (hok : checkBlock B = true)
    (hb : B.b ≤ c.w)
    (hz : B.z ≤ c.nz) (o a : ℕ) :
    (bitField (spreadBlock c B) (rows c o) (rows c a) : ℤ) - blockBias c B.b B.z a =
      ev ((2 : ℤ) ^ c.w) (2 ^ (c.w * c.nz)) (B.pol o a) := by
  rw [fld_blk_eq hok hb hz, bs_eq_pack (okBk_bounds hok).1 hb hz, DigitBlock.pol, ev_ofDigits]
  simp only [unsignedRow, packDigits, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    DigitBlock.dig, readDigit, Int.cast_id, ← pow_mul, sum_mul, ← sum_sub_distrib, ← sub_mul]

/-! ## Selection of a block -/

/-- A selection applies `f` to the block found by the optional lookup. -/
private theorem sel_via_option {α : Type} (B : DigitBlocks) (i : ℕ) (f : DigitBlock → α) (r : α) :
    withBlock B i f r = (withBlock B i some none).elim r f := by
  induction B generalizing i with
  | z => rfl
  | c b tl ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- Every block found in an accepted list passes the block check. -/
private theorem selected_ok {B : DigitBlocks} (i : ℕ) {b : DigitBlock} (h : checkBlocks B = true)
    (hs : withBlock B i some none = some b) : checkBlock b = true := by
  induction B generalizing i with
  | z => cases hs
  | c head tail ih =>
    have hh : checkBlock head = true ∧ checkBlocks tail = true := by
      simpa only [checkBlocks, lazyAnd_eq, Bool.and_eq_true] using h
    cases i with
    | zero =>
      have he : head = b := Option.some.inj hs
      exact he ▸ hh.1
    | succ i => exact ih i hh.2 hs

/-- `numeratorDigits` extracts a field from the selected block. -/
private theorem fst'_sel (c : DigitClass) (V : StoredValue) (p : ℕ) :
    numeratorDigits c V p = withBlock V.B (shortField V.x p 448)
      (fun b => bitField (spreadBlock c b) (rows c (shortField V.x p 464)) (rows c (shortField V.x p
          480))) 0 := by
  cases V
  rfl

/-- `numeratorBias` supplies the bias field for the same selected block. -/
private theorem fsb_sel (c : DigitClass) (V : StoredValue) (p : ℕ) :
    numeratorBias c V p = withBlock V.B (shortField V.x p 448) (fun b => blockBias c b.b b.z
        (shortField V.x p 480)) 0 := by
  have hforc (a : ℕ) (b : DigitBlock) :
      (evalFirst a fun j => DigitBlock.rec (fun n z _ _ _ => blockBias c n z j + 0) b) = blockBias c
          b.b b.z a := by
    cases a <;> cases b <;> rfl
  cases V
  simp only [numeratorBias, hforc]

/-- A digit of a window is a digit of the whole number. -/
private theorem readDigit_window (w x k n i : ℕ) (hi : i < n) :
    readDigit w (x / 2 ^ (w * k) % 2 ^ (w * n)) i = readDigit w x (k + i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  unfold readDigit
  rw [show w * (i + m + 1) = w * i + (w + w * m) by ring, pow_add 2 (w * i),
    Nat.mod_mul_right_div_self, pow_add 2 w, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul,
    ← pow_add, Nat.mul_add]

/-- **A block inside a larger one**: if the digits of `B` are the digits of `S` from the row `r` on,
then rows of `B` can be read in `S`. -/
theorem block_window {c : DigitClass} {S B : DigitBlock} (hS : checkBlock S = true) (hB : checkBlock
    B = true) (hb : B.b = S.b)
    (hz : B.z = S.z) {r : ℕ} (hx : S.x / 2 ^ (S.b * S.z * r) % 2 ^ (S.b * S.z * 2 ^ B.l2) = B.x)
    (hbw : B.b ≤ c.w) (hzw : B.z ≤ c.nz) {o a : ℕ} (ho : o + a ≤ 2 ^ B.l2) :
    bitField (spreadBlock c S) (rows c (r + o)) (rows c a) = bitField (spreadBlock c B) (rows c o)
        (rows c a) := by
  rw [fld_blk_eq hS (hb ▸ hbw) (hz ▸ hzw), fld_blk_eq hB hbw hzw]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  congr 1
  unfold unsignedRow
  rw [hz]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  congr 1
  have h1 : S.z * (o + j) + i < S.z * 2 ^ B.l2 := by
    have h2 : S.z * (o + j + 1) ≤ S.z * 2 ^ B.l2 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at h2
    omega
  have h2 := readDigit_window S.b S.x (S.z * r) _ _ h1
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, hx] at h2
  change readDigit S.b S.x (S.z * (r + o + j) + i) = readDigit B.b B.x (S.z * (o + j) + i)
  rw [hb, h2]
  congr 1
  ring

/-- The selected numerator field, with its bias removed, evaluates the stored polynomial. -/
theorem blockSound : BlockSound := by
  intro c V p hok hfit
  let selected := withBlock V.B (shortField V.x p 448) some none
  have hsel {α : Type} (f : DigitBlock → α) (r : α) :
      withBlock V.B (shortField V.x p 448) f r = selected.elim r f := sel_via_option _ _ _ _
  simp only [fst'_sel, fsb_sel, StoredValue.num, hsel]
  cases hs : selected with
  | none => simp
  | some b =>
    obtain ⟨hb, hz⟩ := hfit b hs
    exact block_value (selected_ok _ hok hs) hb hz _ _

end

end QED.Algebra.RatCert.Replay

end

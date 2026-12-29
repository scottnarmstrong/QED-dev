/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.CutDigits
import QED.Algebra.CompactCert.Arith
import QED.Algebra.RatCert.ReplayBox
import QED.Algebra.RatCert.StoredBlock
import Mathlib.Tactic.Ring

/-!
# Stored labels: the cut digits are the digits of the widened block

* `cutDigits_eq`: for a block that passes `checkBlock`, `cutDigits` and `blockDigits` agree.

Both sides are the sum of the digits of the rows, each at its place in the class. For `blockDigits`
this follows from `blockSound` and `block_window`; for `cutDigits` it is the statement that a
multiplication by equally spaced ones, followed by a mask, moves digits to a larger distance.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset
open QED.Algebra.CompactCert (force force_eq)
open QED.Algebra.RowCert (ev)

noncomputable section

/-! ### Digits of sums -/

/-- The sum of `n` numbers at the distance `q`. -/
private def spaced (q n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * 2 ^ (q * i)

private theorem spaced_congr {q n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    spaced q n f = spaced q n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

private theorem spaced_lt {q n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2 ^ q) :
    spaced q n f < 2 ^ (q * n) := by
  induction n with
  | zero => simp [spaced]
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 : (f n + 1) * 2 ^ (q * n) ≤ 2 ^ q * 2 ^ (q * n) :=
      Nat.mul_le_mul_right _ (h n (by omega))
    rw [spaced, sum_range_succ, ← spaced, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (q * n))]
    linarith

/-- The lowest summand and the rest. -/
private theorem spaced_succ (q n : ℕ) (f : ℕ → ℕ) :
    spaced q (n + 1) f = f 0 + 2 ^ q * spaced q n fun i => f (i + 1) := by
  rw [spaced, sum_range_succ', spaced, mul_sum, Nat.mul_zero, pow_zero, Nat.mul_one, add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- A summand is a digit of the sum. -/
private theorem spaced_digit {q n k : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2 ^ q) (hk : k < n) :
    spaced q n f / 2 ^ (q * k) % 2 ^ q = f k := by
  induction k generalizing n f with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [spaced_succ, Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (h 0 hk)]
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [spaced_succ, show q * (k + 1) = q + q * k by ring, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos q), Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]
    exact ih (fun i hi => h (i + 1) (by omega)) (by omega)

/-- The digits of a number make up its lowest bits. -/
private theorem spaced_digits (q n v : ℕ) :
    spaced q n (fun i => v / 2 ^ (q * i) % 2 ^ q) = v % 2 ^ (q * n) := by
  induction n with
  | zero => simp [spaced, Nat.mod_one]
  | succ n ih =>
    rw [spaced, sum_range_succ, ← spaced, ih, Nat.mul_succ, pow_add, Nat.mod_mul,
      Nat.mul_comm (2 ^ (q * n))]

private theorem spaced_mul (q n : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    spaced q n f * c = spaced q n fun i => f i * c := by
  rw [spaced, sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- A digit of a digit. -/
private theorem digit_digit {x p m i o n : ℕ} (h : p * (i + 1) ≤ n) (hm : m = o + p * i) :
    x / 2 ^ o % 2 ^ n / 2 ^ (p * i) % 2 ^ p = x / 2 ^ m % 2 ^ p := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show p * (i + 1) + t = p * i + (p + t) by ring, pow_add 2 (p * i),
    Nat.mod_mul_right_div_self, pow_add 2 p, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul,
    ← pow_add, hm]

/-! ### A multiplication and a mask -/

private theorem copies_eq {x q : ℕ} (h : x < 2 ^ q) (n : ℕ) :
    copies x q n = spaced q n fun _ => x :=
  repEq _ _ _ h

/-- A mask with equal parts acts on each part. -/
private theorem land_spaced {q n m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ q) (hm : m < 2 ^ q) :
    Nat.land (spaced q n f) (copies m q n) = spaced q n fun i => Nat.land (f i) m := by
  have h1 : Nat.land (spaced q n f) (copies m q n) < 2 ^ (q * n) :=
    lt_of_le_of_lt Nat.and_le_left (spaced_lt hf)
  rw [← Nat.mod_eq_of_lt h1, ← spaced_digits]
  refine spaced_congr fun i hi => ?_
  change (spaced q n f &&& copies m q n) / _ % _ = _
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, spaced_digit hf hi, copies_eq hm,
    spaced_digit (fun _ _ => hm) hi]
  rfl

/-- The multiplication and the mask act on each of `a` parts. -/
private theorem land_mul_spaced {q a m M : ℕ} {y : ℕ → ℕ} (hy : ∀ j < a, y j * M < 2 ^ q)
    (hm : m < 2 ^ q) : Nat.land (Nat.mul (spaced q a y) M) (copies m q a) =
      spaced q a fun j => Nat.land (Nat.mul (y j) M) m := by
  change Nat.land (spaced q a y * M) _ = _
  rw [spaced_mul, land_spaced hy hm]
  rfl

/-- The copies of `y` do not overlap. -/
private theorem mul_copies_lt {p q n y : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hq : p * (n + 1) ≤ q)
    (hy : y < 2 ^ (p * n)) :
    y * copies (nat_lit 1) (Nat.sub q p) n < 2 ^ ((q - p) * n) ∧
      y * copies (nat_lit 1) (Nat.sub q p) n = spaced (q - p) n fun _ => y := by
  have h1 : p * (n + 1) = p * n + p := by ring
  have h2 : 1 ≤ p * n := Nat.mul_pos hp hn
  have h3 : y * copies (nat_lit 1) (Nat.sub q p) n = spaced (q - p) n fun _ => y := by
    change y * copies 1 (q - p) n = _
    rw [copies_eq (Nat.one_lt_two_pow (by omega)), Nat.mul_comm, spaced_mul]
    simp only [Nat.one_mul]
  refine ⟨h3 ▸ spaced_lt fun _ _ => hy.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)),
    h3⟩

/-- **A multiplication and a mask**: `n` digits of `p` bits get the distance `q`. -/
private theorem land_mul_copies {p q n y : ℕ} (hq : p * (n + 1) ≤ q) (hy : y < 2 ^ (p * n)) :
    Nat.land (Nat.mul y (copies (nat_lit 1) (Nat.sub q p) n)) (copies (ones p) q n) =
      spaced q n fun k => y / 2 ^ (p * k) % 2 ^ p := by
  have hmask : ones p < 2 ^ q := by
    have h1 : p ≤ q := (Nat.le_mul_of_pos_right p (Nat.succ_pos n)).trans hq
    exact (Nat.sub_lt (Nat.two_pow_pos p) Nat.zero_lt_one).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two h1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : copies (ones p) q 0 = 0 := by rw [copies_eq hmask]; rfl
    rw [h1]
    exact Nat.and_zero _
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain rfl : y = 0 := by simpa using hy
    change (0 * _ &&& _) = _
    rw [Nat.zero_mul, Nat.zero_and]
    simp [spaced]
  obtain ⟨h1, h2⟩ := mul_copies_lt hp hn hq hy
  have h3 : y * copies (nat_lit 1) (Nat.sub q p) n < 2 ^ (q * n) :=
    h1.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right n (Nat.sub_le q p)))
  change Nat.land (y * _) _ = _
  rw [← Nat.mod_eq_of_lt h3, ← spaced_digits, land_spaced (fun _ _ => Nat.mod_lt _
    (Nat.two_pow_pos q)) hmask]
  refine spaced_congr fun k hk => ?_
  have hpq : p ≤ q := (Nat.le_mul_of_pos_right p (Nat.succ_pos n)).trans hq
  change (_ &&& (2 ^ p - 1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hpq), h2]
  -- the copies below `k`, the copy `k`, and the copies above it
  obtain ⟨t, rfl⟩ : ∃ t, n = k + (t + 1) := ⟨n - k - 1, by omega⟩
  have hX : y < 2 ^ (q - p) := hy.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (by
    have : p * (k + (t + 1) + 1) = p * (k + (t + 1)) + p := by ring
    omega))
  have h4 : spaced (q - p) (k + (t + 1)) (fun _ => y) = spaced (q - p) k (fun _ => y) +
      2 ^ ((q - p) * k) * (y + 2 ^ (q - p) * spaced (q - p) t fun _ => y) := by
    simp only [spaced, sum_range_add, sum_range_succ', mul_add, mul_sum, Nat.mul_zero,
      Nat.mul_one]
    congr 1
    rw [Nat.add_comm]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  have h5 : q * k = (q - p) * k + p * k := by rw [← Nat.add_mul, Nat.sub_add_cancel hpq]
  have h6 : q - p = p * k + (p + (q - p - p * k - p)) := by
    have h7 : p * (k + (t + 1) + 1) = p * k + p + p + p * t := by ring
    omega
  rw [h4, h5, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (spaced_lt fun _ _ => hX), Nat.zero_add]
  rw [h6, pow_add 2 (p * k), Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), pow_add,
    Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-! ### The digits of a block -/

/-- The digits of `a` rows of `z` digits with `b` bits from the row `r` of `x` on, each at its place
in the class. -/
private def placed (w nz b z r a x : ℕ) : ℕ :=
  spaced (w * nz) a fun j => spaced w z fun i => x / 2 ^ (b * (z * (r + j) + i)) % 2 ^ b

private theorem block_bounds {S : DigitBlock} (h : checkBlock S = true) :
    1 ≤ S.b ∧ S.b ≤ 65536 ∧ S.z ≤ 65536 := by
  rcases S with ⟨b, z, l1, l2, x⟩
  simp only [checkBlock, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2⟩

/-- The rows from `r` on, as a block, pass the test of a block. -/
private theorem checkBlock_cut {S : DigitBlock} (h : checkBlock S = true) (r l : ℕ) :
    checkBlock (cutBlock S r l) = true := by
  obtain ⟨h1, h2, h3⟩ := block_bounds h
  rcases S with ⟨b, z, l1, l2, x⟩
  simp only [checkBlock, cutBlock, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq]
  refine ⟨⟨h1, h2, h3⟩, Nat.lt_log2_self.le, ?_⟩
  change ((x >>> _ % 2 ^ (b * z * 2 ^ l)) >>> (b * z * 2 ^ l)).beq 0 = true
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rfl

/-- The rows of a block can be read in the block that is cut out. -/
private theorem blockDigits_cut {c : DigitClass} {S : DigitBlock} (h : checkBlock S = true)
    (hb : S.b ≤ c.w) (hz : S.z ≤ c.nz) (r : ℕ) {a l : ℕ} (ha : a ≤ 2 ^ l) :
    blockDigits c S r a = blockDigits c (cutBlock S r l) 0 a := by
  refine block_window (r := r) (o := 0) h (checkBlock_cut h r l) ?_ ?_ ?_ ?_ ?_ (by
    rcases S with ⟨b, z, l1, l2, x⟩
    simpa [cutBlock] using ha) <;> rcases S with ⟨b, z, l1, l2, x⟩
  · rfl
  · rfl
  · change _ = x >>> (b * z * r) % 2 ^ (b * z * 2 ^ l)
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  · exact hb
  · exact hz

/-- The first rows of a block, at their places in the class. -/
private theorem blockDigits_first {c : DigitClass} {S : DigitBlock} (h : checkBlock S = true)
    (hb : S.b ≤ c.w) (hz : S.z ≤ c.nz) {a : ℕ} (ha : a < 65536) :
    blockDigits c S 0 a = placed c.w c.nz S.b S.z 0 a S.x := by
  have hb0 := (block_bounds h).1
  -- a value with one function, whose numerator is made of these rows
  let V : StoredValue := ⟨1, .c S .z, a * 2 ^ 480⟩
  have hx (o : ℕ) (ho : o ≤ 480) : shortField V.x 0 o = a * 2 ^ (480 - o) % 65536 := by
    change (a * 2 ^ 480) >>> 0 >>> o % 65536 = _
    rw [Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow, ← Nat.sub_add_cancel ho, pow_add,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.sub_add_cancel ho]
  have h1 : shortField V.x 0 448 = 0 := by rw [hx _ (by omega)]; omega
  have h2 : shortField V.x 0 464 = 0 := by rw [hx _ (by omega)]; omega
  have h3 : shortField V.x 0 480 = a := by rw [hx _ (by omega)]; omega
  have h4 := blockSound c V 0
    (by change lazyAnd (checkBlock S) true = true; rw [lazyAnd_eq, h]; rfl)
    (by
      intro b
      rw [h1]
      rintro ⟨⟩
      exact ⟨hb, hz⟩)
  have h5 : numeratorDigits c V 0 = blockDigits c S 0 a := by
    change withBlock (.c S .z) (shortField V.x 0 448) (fun b => bitField (spreadBlock c b)
      (rows c (shortField V.x 0 464)) (rows c (shortField V.x 0 480))) 0 = _
    rw [h1, h2, h3]
    rfl
  have h6 : numeratorBias c V 0 = blockBias c S.b S.z a := by
    change withBlock (.c S .z) (shortField V.x 0 448) (fun b => evalFirst (shortField V.x 0 480)
      fun a => DigitBlock.rec (fun b z _ _ _ => blockBias c b z a + 0) b) 0 = _
    rw [h1, h3]
    cases S
    cases a <;> rfl
  have h7 : V.num 0 = S.pol 0 a := by
    change withBlock (.c S .z) (shortField V.x 0 448) (fun b => b.pol (shortField V.x 0 464)
      (shortField V.x 0 480)) 0 = _
    rw [h1, h2, h3]
    rfl
  have hbias : 2 ^ (S.b - 1) < 2 ^ c.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have hrow : copies (2 ^ (S.b - 1)) c.w S.z < 2 ^ (c.w * c.nz) := by
    rw [copies_eq hbias]
    exact (spaced_lt fun _ _ => hbias).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left c.w hz))
  have h8 : blockBias c S.b S.z a =
      spaced (c.w * c.nz) a fun _ => spaced c.w S.z fun _ => 2 ^ (S.b - 1) := by
    have h9 : blockBias c S.b S.z a = copies (copies (2 ^ (S.b - 1)) c.w S.z) (c.w * c.nz) a := by
      cases c
      rfl
    rw [h9, copies_eq hrow, copies_eq hbias]
  rw [h5, h6, h7, h8, DigitBlock.pol, ev_ofDigits, sub_eq_iff_eq_add] at h4
  refine Int.natCast_inj.1 (h4.trans ?_)
  simp only [placed, spaced, DigitBlock.dig, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Int.cast_id, ← pow_mul, sum_mul, ← sum_add_distrib, Nat.zero_add]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-! ### The cut digits -/

/-- The first rows of a number, moved to the distance of the rows of a class. -/
private theorem widenRows_eq {w nz b z a y : ℕ} (h : b * z * (a + 1) ≤ w * nz)
    (hy : y < 2 ^ (b * z * a)) :
    widenRows w nz b z a y = spaced (w * nz) a fun j => y / 2 ^ (b * z * j) % 2 ^ (b * z) :=
  land_mul_copies h hy

private theorem mul_copies_lt' {p q Q n y : ℕ} (hq : p * (n + 1) ≤ q) (hQ : q * n ≤ Q)
    (hy : y < 2 ^ (p * n)) : y * copies (nat_lit 1) (Nat.sub q p) n < 2 ^ Q := by
  rcases Nat.eq_zero_or_pos (p * n) with h | h
  · obtain rfl : y = 0 := by simpa [h] using hy
    rw [Nat.zero_mul]
    exact Nat.two_pow_pos _
  · exact (mul_copies_lt (Nat.pos_of_mul_pos_right h) (Nat.pos_of_mul_pos_left h) hq hy).1.trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two
        ((Nat.mul_le_mul_right n (Nat.sub_le q p)).trans hQ))

private theorem mask_lt {p q Q n : ℕ} (hq : p ≤ q) (hQ : q * n ≤ Q) :
    copies (ones p) q n < 2 ^ Q := by
  have h1 : ones p < 2 ^ q := (Nat.sub_lt (Nat.two_pow_pos p) Nat.zero_lt_one).trans_le
    (Nat.pow_le_pow_right Nat.zero_lt_two hq)
  rw [copies_eq h1]
  exact (spaced_lt fun _ _ => h1).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hQ)

private theorem widenGroups_eq {w nz b h n a : ℕ} {y : ℕ → ℕ} (hq : b * h * (n + 1) ≤ w * h)
    (hQ : w * h * n ≤ w * nz) (hy : ∀ j < a, y j < 2 ^ (b * h * n)) :
    widenGroups w nz b h n a (spaced (w * nz) a y) = spaced (w * nz) a fun j =>
      spaced (w * h) n fun g => y j / 2 ^ (b * h * g) % 2 ^ (b * h) := by
  have h1 : b * h ≤ w * h := (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans hq
  refine (land_mul_spaced (fun j hj => mul_copies_lt' hq hQ (hy j hj)) (mask_lt h1 hQ)).trans ?_
  exact spaced_congr fun j hj => land_mul_copies hq (hy j hj)

private theorem widenDigits_eq {w nz b h n a : ℕ} {y : ℕ → ℕ → ℕ} (hq : b * (h + 1) ≤ w)
    (hQ : w * h * n ≤ w * nz) (hy : ∀ j < a, ∀ g < n, y j g < 2 ^ (b * h)) :
    widenDigits w nz b h n a (spaced (w * nz) a fun j => spaced (w * h) n (y j)) =
      spaced (w * nz) a fun j => spaced (w * h) n fun g => spaced w h fun i =>
        y j g / 2 ^ (b * i) % 2 ^ b := by
  have h1 : b ≤ w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos h)).trans hq
  have h2 : copies (ones b) w h < 2 ^ (w * h) := mask_lt h1 le_rfl
  have h3 : ∀ j < a, ∀ g < n, y j g * copies (nat_lit 1) (Nat.sub w b) h < 2 ^ (w * h) :=
    fun j hj g hg => mul_copies_lt' hq le_rfl (hy j hj g hg)
  refine (land_mul_spaced (fun j hj => ?_) ?_).trans ?_
  · rw [spaced_mul]
    exact (spaced_lt (h3 j hj)).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hQ)
  · refine (copies_eq h2 n).trans_lt ?_
    exact (spaced_lt fun _ _ => h2).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hQ)
  · refine spaced_congr fun j hj => (land_mul_spaced (h3 j hj) h2).trans ?_
    exact spaced_congr fun g hg => land_mul_copies hq (hy j hj g hg)

/-- Groups of `h` digits, and digits in each group. -/
private theorem spaced_groups (w h n : ℕ) (f : ℕ → ℕ) :
    (spaced (w * h) n fun g => spaced w h fun i => f (h * g + i)) = spaced w (h * n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spaced, sum_range_succ, ← spaced, ih, Nat.mul_succ, spaced, spaced, spaced, sum_range_add,
      sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- Zero digits at the end can be left out. -/
private theorem spaced_pad {w n m : ℕ} {f : ℕ → ℕ} (h : n ≤ m) (hf : ∀ i, n ≤ i → f i = 0) :
    spaced w m f = spaced w n f := by
  refine (sum_subset (range_subset_range.2 h) fun i _ hi => ?_).symm
  rw [hf i (by simpa using hi), Nat.zero_mul]

/-- What `widenFits` says. -/
private theorem widenFits_spec {w nz b z a : ℕ} (h : widenFits w nz b z a = true) :
    b * z * (a + 1) ≤ w * nz ∧ a < 65536 ∧ 1 ≤ widenCount w b ∧
      ((z ≤ widenCount w b ∧ z ≤ nz) ∨ (¬z ≤ widenCount w b ∧
        groupCount z (widenCount w b) ≤ widenCount w b ∧
          widenCount w b * groupCount z (widenCount w b) ≤ nz)) := by
  simp only [widenFits, force_eq, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  by_cases h5 : z ≤ widenCount w b
  · rw [Nat.ble_eq_true_of_le h5] at h4
    exact .inl ⟨h5, Nat.le_of_ble_eq_true h4⟩
  · rw [Bool.eq_false_iff.2 fun h => h5 (Nat.le_of_ble_eq_true h)] at h4
    have h6 : (groupCount z (widenCount w b)).ble (widenCount w b) = true ∧
        ((widenCount w b).mul (groupCount z (widenCount w b))).ble nz = true := by
      simpa only [lazyAnd_eq, Bool.and_eq_true] using h4
    exact .inr ⟨h5, Nat.le_of_ble_eq_true h6.1, Nat.le_of_ble_eq_true h6.2⟩

private theorem mul_widenCount_le {w b : ℕ} (h : 1 ≤ widenCount w b) :
    b * (widenCount w b + 1) ≤ w := by
  have h1 : widenCount w b + 1 = w / b := by
    change (w / b).pred + 1 = _
    change 1 ≤ (w / b).pred at h
    rw [Nat.pred_eq_sub_one] at h ⊢
    omega
  rw [h1]
  exact Nat.mul_div_le w b

private theorem le_mul_groupCount {z h : ℕ} (hh : 1 ≤ h) : z ≤ h * groupCount z h := by
  change z ≤ h * ((z + h).pred / h)
  have h1 := Nat.div_add_mod (z + h).pred h
  have h2 := Nat.mod_lt (z + h).pred hh
  rw [Nat.pred_eq_sub_one] at h1 h2 ⊢
  omega

/-- **The widened rows**: each digit is at its place in the class. -/
private theorem widen_eq {w nz b z a : ℕ} (h : widenFits w nz b z a = true) (r x : ℕ) :
    widen w nz b z a (bitField x (Nat.mul (Nat.mul b z) r) (Nat.mul (Nat.mul b z) a)) =
      placed w nz b z r a x := by
  obtain ⟨h1, -, h2, h3⟩ := widenFits_spec h
  have hb := mul_widenCount_le h2
  have hbw : b ≤ w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hb
  have hrows : widenRows w nz b z a (bitField x (Nat.mul (Nat.mul b z) r)
      (Nat.mul (Nat.mul b z) a)) =
        spaced (w * nz) a fun j => x / 2 ^ (b * z * (r + j)) % 2 ^ (b * z) := by
    have h4 : bitField x (Nat.mul (Nat.mul b z) r) (Nat.mul (Nat.mul b z) a) =
        x / 2 ^ (b * z * r) % 2 ^ (b * z * a) := by
      change x >>> _ % _ = _
      rw [Nat.shiftRight_eq_div_pow]
      rfl
    rw [h4, widenRows_eq h1 (Nat.mod_lt _ (Nat.two_pow_pos _))]
    exact spaced_congr fun j hj => digit_digit (Nat.mul_le_mul_left _ hj) (Nat.mul_add _ _ _)
  have hlt (j : ℕ) : x / 2 ^ (b * z * (r + j)) % 2 ^ (b * z) < 2 ^ (b * z) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  -- a digit of a row
  have hdigit (j i : ℕ) (hi : i < z) :
      x / 2 ^ (b * z * (r + j)) % 2 ^ (b * z) / 2 ^ (b * i) % 2 ^ b =
        x / 2 ^ (b * (z * (r + j) + i)) % 2 ^ b :=
    digit_digit (Nat.mul_le_mul_left _ hi) (by ring)
  rw [widen, force_eq]
  rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
  · rw [Nat.ble_eq_true_of_le h3]
    change widenDigits w nz b z 1 a (widenRows w nz b z a _) = _
    -- each row is one group
    have hone (t : ℕ) : (spaced (w * z) 1 fun _ => t) = t := by simp [spaced]
    have h5 : w * z * 1 ≤ w * nz := by rw [Nat.mul_one]; exact Nat.mul_le_mul_left w h4
    have h6 := widenDigits_eq (a := a) (y := fun j _ => x / 2 ^ (b * z * (r + j)) % 2 ^ (b * z))
      ((Nat.mul_le_mul_left b (Nat.succ_le_succ h3)).trans hb) h5 fun j _ _ _ => hlt j
    simp only [hone] at h6
    rw [hrows, h6, placed]
    exact spaced_congr fun j _ => spaced_congr fun i hi => hdigit j i hi
  · rw [Bool.eq_false_iff.2 fun h => h3 (Nat.le_of_ble_eq_true h)]
    change force (groupCount z (widenCount w b)) _ = _
    rw [force_eq, hrows, placed]
    set k := widenCount w b
    set n := groupCount z k
    have h6 : z ≤ k * n := le_mul_groupCount h2
    have h7 : w * k * n ≤ w * nz := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left w h5
    have h8 : b * z ≤ b * k * n := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left b h6
    have h9 : b * k * (n + 1) ≤ w * k := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right k ((Nat.mul_le_mul_left b (Nat.succ_le_succ h4)).trans hb)
    rw [widenGroups_eq h9 h7 fun j _ => (hlt j).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two h8),
      widenDigits_eq hb h7 fun j _ g _ => Nat.mod_lt _ (Nat.two_pow_pos _)]
    refine spaced_congr fun j _ => ?_
    -- the groups of digits are the digits of the row, with zeros at the end
    let D (i : ℕ) : ℕ := x / 2 ^ (b * z * (r + j)) % 2 ^ (b * z) / 2 ^ (b * i) % 2 ^ b
    have hD (i : ℕ) (hi : z ≤ i) : D i = 0 := by
      change _ / _ % _ = 0
      rw [Nat.div_eq_of_lt ((hlt j).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two
        (Nat.mul_le_mul_left b hi))), Nat.zero_mod]
    refine Eq.trans ?_ ((spaced_groups w k n D).trans ((spaced_pad h6 hD).trans
      (spaced_congr fun i hi => hdigit j i hi)))
    refine spaced_congr fun g _ => spaced_congr fun i hi => ?_
    exact digit_digit (Nat.mul_le_mul_left b hi) (by ring)

/-- **The cut digits are the digits of the widened block.** -/
theorem cutDigits_eq {S : DigitBlock} (hS : checkBlock S = true) (c : DigitClass) (r a : ℕ) :
    cutDigits c S r a = blockDigits c S r a := by
  have h1 : cutDigits c S r a = Bool.rec
      (Bool.rec (blockDigits c S r a)
        (blockDigits c (cutBlock S r (Nat.succ (Nat.log2 a))) 0 a)
        (lazyAnd (Nat.ble S.b c.w) (Nat.ble S.z c.nz)))
      (widen c.w c.nz S.b S.z a (bitField S.x (Nat.mul (Nat.mul S.b S.z) r)
        (Nat.mul (Nat.mul S.b S.z) a))) (widenFits c.w c.nz S.b S.z a) := by
    rw [cutDigits, force_eq, force_eq]
    cases c
    cases S
    rfl
  rw [h1]
  cases h2 : widenFits c.w c.nz S.b S.z a with
  | false =>
    cases h3 : lazyAnd (Nat.ble S.b c.w) (Nat.ble S.z c.nz) with
    | false => rfl
    | true =>
      rw [lazyAnd_eq, Bool.and_eq_true] at h3
      exact (blockDigits_cut hS (Nat.le_of_ble_eq_true h3.1) (Nat.le_of_ble_eq_true h3.2) r
        Nat.lt_log2_self.le).symm
  | true =>
    obtain ⟨-, ha, hb, hz⟩ := widenFits_spec h2
    have hbw : S.b ≤ c.w :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (mul_widenCount_le hb)
    have hzn : S.z ≤ c.nz := hz.elim (fun h => h.2) fun h => (le_mul_groupCount hb).trans h.2.2
    refine (widen_eq h2 r S.x).trans ?_
    -- the block that is cut out has the same digits
    have hl : a ≤ 2 ^ Nat.succ (Nat.log2 a) := Nat.lt_log2_self.le
    rw [blockDigits_cut hS hbw hzn r hl, blockDigits_first (checkBlock_cut hS r _) hbw hzn ha]
    have hx : (cutBlock S r (Nat.succ (Nat.log2 a))).x =
        S.x / 2 ^ (S.b * S.z * r) % 2 ^ (S.b * S.z * 2 ^ Nat.succ (Nat.log2 a)) := by
      change S.x >>> _ % _ = _
      rw [Nat.shiftRight_eq_div_pow]
      rfl
    rw [hx]
    refine spaced_congr fun j hj => spaced_congr fun i hi => ?_
    refine (digit_digit ?_ ?_).symm
    · rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      have h5 : S.z * (j + 1) ≤ S.z * 2 ^ Nat.succ (Nat.log2 a) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h5
      change S.z * (0 + j) + i + 1 ≤ _
      rw [Nat.zero_add]
      omega
    · change _ = _ + S.b * (S.z * (0 + j) + i)
      ring

end

end QED.Algebra.RatCert.Replay

end

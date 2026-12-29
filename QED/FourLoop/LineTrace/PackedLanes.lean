/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveBitPacking

/-! # Lanes of a long number, for every width

`digit w x i` is the lane `i` of width `w` of the number `x`. If no lane runs over, then sums,
differences and products with a constant are computed lane by lane.

* `ones w N`: a one in each of the first `2 ^ N` lanes; `full n w`: `n` lanes full of ones;
* `pat w N e`: a one in the lanes `i < 2 ^ N` for which the bit `e` of `i` is zero. -/

@[expose] public section

open Finset QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.LineTrace.Packed

section Generic
variable {w : ℕ}

theorem digit_lt (x i : ℕ) : digit w x i < 2 ^ w := Nat.mod_lt _ (by positivity)

theorem testBit_digit (x i b : ℕ) : (digit w x i).testBit b =
    (decide (b < w) && x.testBit (w * i + b)) := by
  simp [digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]

theorem digit_zero (i : ℕ) : digit w 0 i = 0 := by simp [digit]

/-- A number is below `2 ^ (w * n)` if and only if its lanes from `n` on are zero. -/
theorem lt_iff_lanes (hw : 0 < w) {x n : ℕ} : x < 2 ^ (w * n) ↔ ∀ i, n ≤ i → digit w x i = 0 := by
  constructor
  · intro h i hi
    have h1 : x < 2 ^ (w * i) := h.trans_le (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ hi))
    rw [digit, Nat.div_eq_of_lt h1, Nat.zero_mod]
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro b hb
    have h1 : n ≤ b / w := (Nat.le_div_iff_mul_le hw).mpr (by rwa [mul_comm])
    have h2 := congrArg (fun z => z.testBit (b % w)) (h _ h1)
    simpa [testBit_digit, Nat.mod_lt _ hw, Nat.div_add_mod] using h2

theorem exists_bound (hw : 0 < w) (x y : ℕ) : ∃ n, x < 2 ^ (w * n) ∧ y < 2 ^ (w * n) := by
  refine ⟨x + y, ?_, ?_⟩
  · exact (Nat.lt_two_pow_self (n := x)).trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))
  · exact (Nat.lt_two_pow_self (n := y)).trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))

/-- **Sums lane by lane.** -/
theorem digit_add (hw : 0 < w) {x y : ℕ} (h : ∀ i, digit w x i + digit w y i < 2 ^ w) (i : ℕ) :
    digit w (x + y) i = digit w x i + digit w y i := by
  obtain ⟨n, hx, hy⟩ := exists_bound hw x y
  conv_lhs => rw [← pack_unique w n x hx, ← pack_unique w n y hy, ← pack_add]
  rw [digit_pack w n _ (fun j _ => h j)]
  split_ifs with hi
  · rfl
  · rw [(lt_iff_lanes hw).mp hx i (by omega), (lt_iff_lanes hw).mp hy i (by omega)]

/-- **Differences lane by lane.** -/
theorem digit_sub (hw : 0 < w) {x y : ℕ} (h : ∀ i, digit w y i ≤ digit w x i) (i : ℕ) :
    digit w (x - y) i = digit w x i - digit w y i := by
  obtain ⟨n, hx, hy⟩ := exists_bound hw x y
  have h1 : pack w n (fun j => digit w x j - digit w y j) + y = x := by
    calc _ = pack w n (fun j => digit w x j - digit w y j) + pack w n (digit w y) := by
          rw [pack_unique w n y hy]
      _ = pack w n (digit w x) := by
          rw [← pack_add]
          exact pack_congr _ _ fun j _ => Nat.sub_add_cancel (h j)
      _ = x := pack_unique w n x hx
  have h2 : x - y = pack w n (fun j => digit w x j - digit w y j) := by omega
  rw [h2, digit_pack w n _ (fun j _ => (Nat.sub_le _ _).trans_lt (digit_lt x j))]
  split_ifs with hi
  · rfl
  · rw [(lt_iff_lanes hw).mp hx i (by omega), Nat.zero_sub]

/-- **Products with a constant lane by lane.** -/
theorem digit_mul (hw : 0 < w) {x c : ℕ} (h : ∀ i, digit w x i * c < 2 ^ w) (i : ℕ) :
    digit w (x * c) i = digit w x i * c := by
  obtain ⟨n, hx, -⟩ := exists_bound hw x x
  conv_lhs => rw [← pack_unique w n x hx, ← pack_mul]
  rw [digit_pack w n _ (fun j _ => h j)]
  split_ifs with hi
  · rfl
  · rw [(lt_iff_lanes hw).mp hx i (by omega), Nat.zero_mul]

theorem digit_xor (x y i : ℕ) : digit w (x ^^^ y) i = digit w x i ^^^ digit w y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w <;> simp [testBit_digit, hb]

theorem digit_shiftRight (x n i : ℕ) : digit w (x >>> (n * w)) i = digit w x (i + n) := by
  rw [digit, digit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3
  ring

theorem digit_shiftLeft (x n i : ℕ) :
    digit w (x <<< (n * w)) i = if i < n then 0 else digit w x (i - n) := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < w
  · split_ifs with hi
    · have : ¬ n * w ≤ w * i + b := by
        have : w * (i + 1) ≤ w * n := Nat.mul_le_mul_left _ hi
        nlinarith
      simp [testBit_digit, hb, Nat.testBit_shiftLeft, this]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
      have h1 : n * w ≤ w * (n + j) + b := by nlinarith
      have h2 : w * (n + j) + b - n * w = w * j + b := by
        rw [mul_add, mul_comm n w]; omega
      simp [testBit_digit, hb, Nat.testBit_shiftLeft, h1, h2]
  · split_ifs <;> simp [testBit_digit, hb]

/-! ### Masks -/

/-- `n` lanes full of ones. -/
def full (w n : ℕ) : ℕ := 2 ^ (n * w) - 1

theorem lane_land_full (x n i : ℕ) : digit w (x &&& full w n) i = if i <
    n then digit w x i else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_digit, Nat.testBit_land, full, Nat.testBit_two_pow_sub_one]
  by_cases hb : b < w
  · split_ifs with hi
    · have : w * i + b < n * w := by nlinarith
      simp [testBit_digit, hb, this]
    · have : ¬ w * i + b < n * w := by nlinarith
      simp [this]
  · split_ifs <;> simp [testBit_digit, hb]

/-- A one in each of the first `m` lanes. -/
def ones (w m : ℕ) : ℕ := (2 ^ (m * w) - 1) / (2 ^ w - 1)

theorem ones_eq (hw : 0 < w) (m : ℕ) : ones w m = pack w m (fun _ => 1) := by
  rw [ones, mul_comm]; exact ones_pack w m hw

theorem lane_ones (hw : 0 < w) (m i : ℕ) : digit w (ones w m) i = if i < m then 1 else 0 := by
  rw [ones_eq hw, digit_pack _ _ _ (fun _ _ => Nat.one_lt_two_pow hw.ne')]

/-- The constant `c` in each of the first `m` lanes. -/
theorem lane_ones_mul (hw : 0 < w) {c : ℕ} (hc : c < 2 ^ w) (m i : ℕ) :
    digit w (ones w m * c) i = if i < m then c else 0 := by
  rw [digit_mul hw fun j => ?_]
  · rw [lane_ones hw]; split_ifs
    · exact one_mul c
    · exact zero_mul c
  · rw [lane_ones hw]; split_ifs
    · rwa [one_mul]
    · rw [zero_mul]; positivity

/-- The same constant in the first `n` lanes, if there are ones enough. -/
theorem lane_mask (hw : 0 < w) {c : ℕ} (hc : c < 2 ^ w) {m n : ℕ} (hn : n ≤ m) (i : ℕ) :
    digit w ((ones w m &&& full w n) * c) i = if i < n then c else 0 := by
  have h (j : ℕ) : digit w (ones w m &&& full w n) j = if j < n then 1 else 0 := by
    rw [lane_land_full, lane_ones hw]
    split_ifs <;> first | rfl | omega
  rw [digit_mul hw fun j => ?_]
  · rw [h]; split_ifs
    · exact one_mul c
    · exact zero_mul c
  · rw [h]; split_ifs
    · rwa [one_mul]
    · rw [zero_mul]; positivity

/-! ### The switches of a stage -/

/-- The pattern of a stage: the lanes `i < m` for which the bit `e` of `i` is zero. -/
def pat (w m e : ℕ) : ℕ := (2 ^ (m * w) - 1) / (2 ^ (2 * (w * 2 ^ e)) - 1) *
    ((2 ^ (w * 2 ^ e) - 1) / (2 ^ w - 1))

theorem pack_blocks (w a b r : ℕ) (hab : a ≤ b) : pack (w * b) r (fun _ => 1) *
    pack w a (fun _ => 1) =
    pack w (b * r) (fun j => if j % b < a then 1 else 0) := by
  induction r with
  | zero => simp [pack]
  | succ r ih =>
    have h1 : pack (w * b) (r + 1) (fun _ => 1) = pack (w * b) r (fun _ => 1) + 2 ^ (w * b * r) :=
        by
      rw [pack, sum_range_succ, one_mul, pack]
    have h2 : pack w (b * (r + 1)) (fun j => if j % b < a then 1 else 0) =
        pack w (b * r) (fun j => if j % b < a then 1 else 0) + 2 ^ (w * b * r) *
            pack w a (fun _ => 1) := by
      rw [mul_add, mul_one, pack, sum_range_add, ← pack]
      congr 1
      rw [pack, mul_sum]
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [sum_range_add, add_eq_left.mpr]
      · refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.mp hi
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), ite_eq_left hi, one_mul, one_mul, mul_add,
            pow_add, mul_assoc]
      · refine sum_eq_zero fun i hi => ?_
        have hi := mem_range.mp hi
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), zero_mul]
    rw [h1, h2, add_mul, ih]

/-- The pattern is a product of two numbers with ones. -/
theorem pat_pack (hw : 0 < w) (e r : ℕ) : pat w (2 ^ (e + 1 + r)) e =
    pack (w * 2 ^ (e + 1)) (2 ^ r) (fun _ => 1) * pack w (2 ^ e) (fun _ => 1) := by
  have h2 : 2 * (w * 2 ^ e) = w * 2 ^ (e + 1) := by rw [pow_succ]; ring
  have h3 : 2 ^ (e + 1 + r) * w = w * 2 ^ (e + 1) * 2 ^ r := by rw [pow_add 2 (e + 1) r]; ring
  rw [← ones_pack (w * 2 ^ (e + 1)) (2 ^ r) (by positivity), ← ones_pack w (2 ^ e) hw, pat, h2, h3]
  rfl

theorem pat_zero (hw : 0 < w) {N e : ℕ} (he : ¬ e < N) : pat w (2 ^ N) e = 0 := by
  rw [pat, Nat.div_eq_of_lt, Nat.zero_mul]
  have h1 : 2 ^ N ≤ 2 ^ e := Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt he)
  have h0 : 0 < 2 ^ e := by positivity
  have h2 : 2 ^ N * w < 2 * (w * 2 ^ e) := by nlinarith
  have h3 := Nat.pow_lt_pow_right (a := 2) (by norm_num) h2
  have h4 : 0 < 2 ^ (2 ^ N * w) := by positivity
  omega

theorem pack_double (w m : ℕ) : pack w (m + m) (fun _ => 1) =
    pack w m (fun _ => 1) + pack w m (fun _ => 1) * 2 ^ (w * m) := by
  rw [pack, sum_range_add, ← pack]
  congr 1
  rw [pack, sum_mul]
  exact sum_congr rfl fun i _ => by rw [one_mul, one_mul, mul_add, pow_add, mul_comm]

/-- **The bits of the pattern**: at most one in each lane, no two at the distance `2 ^ e`, and both
ends of each pair are below `2 ^ N`. -/
theorem lane_pat (hw : 0 < w) (N e i : ℕ) : digit w (pat w (2 ^ N) e) i ≤ 1 ∧
    (digit w (pat w (2 ^ N) e) i = 1 →
    i + 2 ^ e < 2 ^ N ∧ digit w (pat w (2 ^ N) e) (i + 2 ^ e) = 0) := by
  by_cases he : e < N
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt he)
    have hp : pat w (2 ^ (e + 1 + r)) e =
        pack w (2 ^ (e + 1) * 2 ^ r) (fun j => if j % 2 ^ (e + 1) < 2 ^ e then 1 else 0) := by
      rw [← pack_blocks _ _ _ _ (Nat.pow_le_pow_right two_pos (Nat.le_succ e)), pat_pack hw]
    have hd (j : ℕ) : digit w (pat w (2 ^ (e + 1 + r)) e) j =
        if j < 2 ^ (e + 1) * 2 ^ r then if j % 2 ^ (e + 1) < 2 ^ e then 1 else 0 else 0 := by
      rw [hp, digit_pack]
      intro i _
      split_ifs
      · exact Nat.one_lt_two_pow hw.ne'
      · positivity
    rw [hd, hd]
    refine ⟨by split_ifs <;> omega, fun h => ?_⟩
    split_ifs at h with h3 h4
    have h5 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [pow_succ]; ring
    have h6 := Nat.div_add_mod i (2 ^ (e + 1))
    have h7 : i / 2 ^ (e + 1) < 2 ^ r := Nat.div_lt_of_lt_mul h3
    have h8 : (i + 2 ^ e) % 2 ^ (e + 1) = i % 2 ^ (e + 1) + 2 ^ e := by
      conv_lhs => rw [← h6, add_assoc, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    constructor
    · rw [pow_add]
      calc i + 2 ^ e = 2 ^ (e + 1) * (i / 2 ^ (e + 1)) + (i % 2 ^ (e + 1) + 2 ^ e) := by omega
        _ < 2 ^ (e + 1) * (i / 2 ^ (e + 1)) + 2 ^ (e + 1) := by omega
        _ = 2 ^ (e + 1) * (i / 2 ^ (e + 1) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h7
    · rw [h8, ite_eq_right (show ¬ i % 2 ^ (e + 1) + 2 ^ e < 2 ^ e by omega)]
      split_ifs <;> rfl
  · have h : pat w (2 ^ N) e = 0 := pat_zero hw he
    rw [h, digit_zero]
    exact ⟨Nat.zero_le _, fun h => absurd h (by norm_num)⟩

/-! ### The network -/

/-- Two numbers have the same lanes below `m`, in some order, and the same lanes from `m` on, in
some order. -/
def SameLanes (w m x y : ℕ) : Prop :=
  ∃ σ : Equiv.Perm ℕ, (∀ i, σ i < m ↔ i < m) ∧ ∀ i, digit w y i = digit w x (σ i)

theorem SameLanes.refl (w m x : ℕ) : SameLanes w m x x := ⟨1, fun _ => Iff.rfl, fun _ => rfl⟩

theorem SameLanes.trans {m x y z : ℕ} (h : SameLanes w m x y) (h' : SameLanes w m y z) : SameLanes w
    m x z := by
  obtain ⟨σ, h1, h2⟩ := h
  obtain ⟨τ, h3, h4⟩ := h'
  exact ⟨τ.trans σ, fun i => (h1 _).trans (h3 i), fun i => (h4 i).trans (h2 _)⟩

theorem SameLanes.sum {M : Type*} [AddCommMonoid M] {m x y : ℕ} (h : SameLanes w m x y) (G : ℕ → M)
    :
    ∑ i ∈ range m, G (digit w y i) = ∑ i ∈ range m, G (digit w x i) := by
  obtain ⟨σ, h1, h2⟩ := h
  simp only [h2]
  exact sum_equiv σ (fun i => by simp [h1]) fun _ _ => rfl

theorem SameLanes.lt (hw : 0 < w) {m x y : ℕ} (h : SameLanes w m x y) (hx : x < 2 ^ (w * m)) : y <
    2 ^ (w * m) := by
  obtain ⟨σ, h1, h2⟩ := h
  refine (lt_iff_lanes hw).mpr fun i hi => ?_
  rw [h2]
  exact (lt_iff_lanes hw).mp hx _ (Nat.le_of_not_lt fun h => absurd ((h1 i).mp h) (by omega))

theorem SameLanes.all {m x y : ℕ} (h : SameLanes w m x y) {Q : ℕ → Prop} (hx : ∀ i, Q (digit w x i))
    (i : ℕ) :
    Q (digit w y i) := by
  obtain ⟨σ, -, h2⟩ := h
  rw [h2]; exact hx _

/-- The place from which the lane `i` comes in a stage with the switches `f` and the gap `d`. -/
def swapAt (f : ℕ → ℕ) (d i : ℕ) : ℕ := if f i = 1 then i + d else if d ≤ i ∧ f (i - d) =
    1 then i - d else i

theorem swapAt_swapAt {f : ℕ → ℕ} {d : ℕ} (h : ∀ i, f i = 1 → f (i + d) = 0) (i : ℕ) :
    swapAt f d (swapAt f d i) = i := by
  unfold swapAt
  by_cases h1 : f i = 1
  · have h2 := h i h1
    simp [h1, h2]
  · by_cases h2 : d ≤ i ∧ f (i - d) = 1
    · simp [h1, h2, Nat.sub_add_cancel h2.1]
    · simp only [h1, h2, ite_false]

def swapPerm {f : ℕ → ℕ} {d : ℕ} (h : ∀ i, f i = 1 → f (i + d) = 0) : Equiv.Perm ℕ :=
  ⟨swapAt f d, swapAt f d, swapAt_swapAt h, swapAt_swapAt h⟩

/-- One stage: the lanes `i` and `i + d` change places if the lane `i` of `f` is one. -/
def stage (w d f x : ℕ) : ℕ :=
  let t := (x ^^^ x >>> (d * w)) &&& (f * (2 ^ w - 1))
  (x ^^^ t) ^^^ (t <<< (d * w))

theorem stage_lane (hw : 0 < w) {x f d : ℕ} (h1 : ∀ i, digit w f i ≤ 1)
    (h2 : ∀ i, digit w f i = 1 → digit w f (i + d) = 0) (i : ℕ) :
    digit w (stage w d f x) i = digit w x (swapAt (digit w f) d i) := by
  have h0 : 0 < 2 ^ w := by positivity
  have hm (j : ℕ) : digit w (f * (2 ^ w - 1)) j = if digit w f j = 1 then 2 ^ w - 1 else 0 := by
    rw [digit_mul hw fun k => ?_]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h1 j) with e | e <;> rw [e] <;> simp
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h1 k) with e | e <;> rw [e] <;> omega
  have ht (j : ℕ) : digit w ((x ^^^ x >>> (d * w)) &&& (f * (2 ^ w - 1))) j =
      if digit w f j = 1 then digit w x j ^^^ digit w x (j + d) else 0 := by
    rw [digit_land, digit_xor, digit_shiftRight, hm]
    split_ifs
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (digit_lt _ _)
          (digit_lt _ _))]
    · simp
  rw [stage, digit_xor, digit_xor, digit_shiftLeft, ht, ht, swapAt]
  by_cases a : digit w f i = 1
  · have b : ¬ (d ≤ i ∧ digit w f (i - d) = 1) := by
      rintro ⟨h3, h4⟩
      have := h2 _ h4
      rw [Nat.sub_add_cancel h3] at this
      omega
    by_cases c : i < d
    · simp [a, c]
    · have b' : ¬ digit w f (i - d) = 1 := fun h => b ⟨by omega, h⟩
      simp [a, c, b']
  · by_cases c : i < d
    · have : ¬ d ≤ i := by omega
      simp [a, c, this]
    · have c' : d ≤ i := by omega
      by_cases b : digit w f (i - d) = 1
      · simp only [a, c, b, c', ite_true, ite_false, and_self, Nat.xor_zero, Nat.sub_add_cancel c']
        rw [Nat.xor_comm (digit w x (i - d)), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      · simp [a, c, b]

/-- **A stage only changes the order of the lanes**, whatever the switches `a` are, if the pattern
`p` has at most one bit in each lane, never two at the distance `d`, and both ends of each pair are
below `m`. -/
theorem stage_same (hw : 0 < w) {m d p : ℕ} (hp : ∀ i, digit w p i ≤ 1 ∧
    (digit w p i = 1 → i + d < m ∧
    digit w p (i + d) = 0)) (a x : ℕ) : SameLanes w m x (stage w d (a &&& p) x) := by
  let f := a &&& p
  have hf (i : ℕ) : digit w f i = digit w a i &&& digit w p i := digit_land ..
  have hf0 {i : ℕ} (h : digit w p i = 0) : digit w f i = 0 := by rw [hf, h, Nat.and_zero]
  have hp1 {i : ℕ} (h : digit w f i = 1) : digit w p i = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hp i).1 with h0 | h0
    · rw [hf0 h0] at h; omega
    · exact h0
  have h1 (i : ℕ) : digit w f i ≤ 1 := by
    rw [hf]; exact Nat.and_le_right.trans (hp i).1
  have h2 (i : ℕ) (h : digit w f i = 1) : digit w f (i + d) = 0 := hf0 ((hp i).2 (hp1 h)).2
  have h5 (i : ℕ) (hi : i < m) : swapPerm h2 i < m := by
    change swapAt _ _ i < _
    unfold swapAt
    split_ifs with a b
    · exact ((hp i).2 (hp1 a)).1
    · exact (Nat.sub_le _ _).trans_lt hi
    · exact hi
  refine ⟨swapPerm h2, fun i => ⟨fun h => ?_, h5 i⟩, stage_lane hw h1 h2⟩
  have := h5 _ h
  rwa [show swapPerm h2 (swapPerm h2 i) = i from swapAt_swapAt h2 _] at this

end Generic
end QED.FourLoop.LineTrace.Packed

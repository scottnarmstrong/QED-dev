/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.NormNum
public import QED.Algebra.CompactCert.Arith
public import QED.Algebra.RowCert.Proj

/-!
# Tables with blocks

A table is a binary tree whose leaves are blocks of `256` entries, `32` groups of `8`. The
entry `j` is found by the binary digits of `j`: the eight lowest in the block, the others in the
tree. A table of depth `n` has `256 * 2 ^ n` entries, and larger numbers `j` are not valid: they
give the entry with the same lowest digits.

* `BT`, `BT.at`: the tables and the entry `j`;
* `BT.run`: a test of all entries, one after the other, with a running sum;
* `Ran`: what an accepted run over some entries proves; `Looks`: a lookup by the lowest digits;
* `BT.run_sound`: **an accepted test holds for each entry that the lookup can return**;
* `Part`, `BT.run_part`, `Part.nd`, `Part.all`: the same for a table in several parts;
* `BT.map`, `BT.at_map`: the lookup commutes with a map of the entries.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (force force_eq rec_eq)

/-! ### Tables -/

/-- Two entries. -/
structure Pr (α : Type) where
  /-- The entry for the digit `0`. -/
  l : α
  /-- The entry for the digit `1`. -/
  r : α

/-- Eight entries. -/
abbrev B8 (α : Type) := Pr (Pr (Pr α))

/-- Thirty-two entries. -/
abbrev B32 (α : Type) := Pr (Pr (Pr (Pr (Pr α))))

/-- A tree over blocks of `256` entries. -/
inductive BT (α : Type) where
  /-- No entries. -/
  | nil
  /-- A block. -/
  | lf (b : B32 (B8 α))
  /-- Two trees, for the digits `0` and `1`. -/
  | nd (l r : BT α)

/-- The half of a pair for the digit `b` of `j`, where `b` is a power of two. -/
macro "pick! " j:term:max b:term:max x:term:max : term =>
  `(Bool.rec (motive := fun _ => _) (prj! 1 $x) (prj! 0 $x) (Nat.beq (Nat.land $j $b) (nat_lit 0)))

variable {α β : Type}

/-- The entry for the lowest three digits. -/
noncomputable def low8 (j : Nat) (x : B8 α) : α :=
  pick! j (nat_lit 1) (pick! j (nat_lit 2) (pick! j (nat_lit 4) x))

/-- The entry for the lowest five digits. -/
noncomputable def low32 (j : Nat) (x : B32 α) : α :=
  pick! j (nat_lit 1) (pick! j (nat_lit 2) (pick! j (nat_lit 4) (pick! j (nat_lit 8)
    (pick! j (nat_lit 16) x))))

/-- The block for the number `j`, with the highest digit `b`. -/
noncomputable def BT.top (t : BT α) (d : B32 (B8 α)) : Nat → Nat → B32 (B8 α) :=
  BT.rec (motive := fun _ => Nat → Nat → B32 (B8 α)) (fun _ _ => d) (fun r _ _ => r)
    (fun _ _ il ir j b => cif Nat.beq (Nat.land j b) (nat_lit 0) then
      il j (Nat.shiftRight b (nat_lit 1)) else ir j (Nat.shiftRight b (nat_lit 1))) t

/-- The group of eight for the number `b`. -/
noncomputable def BT.mid (t : BT α) (d : B32 (B8 α)) (tp b : Nat) : B8 α :=
  force (Nat.shiftRight b (nat_lit 5)) fun u => low32 b (t.top d u tp)

/-- **The entry `j`.** `tp` is the highest digit of the numbers of the blocks, and `d` is the block
for the missing parts. -/
noncomputable def BT.at (t : BT α) (d : B32 (B8 α)) (tp j : Nat) : α :=
  force (Nat.shiftRight j (nat_lit 3)) fun b => low8 j (t.mid d tp b)

/-! ### A test of all entries -/

/-- What is done after a part of the entries, with the number of the next entry and the sum. -/
abbrev Kt : Type := Nat → Nat → Bool

/-- The two halves, one after the other. -/
noncomputable def Pr.run (f : α → Kt → Kt) (x : Pr α) (K : Kt) : Kt :=
  f (prj! 0 x) (f (prj! 1 x) K)

/-- A block. -/
noncomputable def blockRun (f : α → Kt → Kt) : B32 (B8 α) → Kt → Kt :=
  Pr.run (Pr.run (Pr.run (Pr.run (Pr.run (Pr.run (Pr.run (Pr.run f)))))))

/-- The entry number `j`: the test `e` below `nr`, and the test `z` for the entries after `nr`. -/
noncomputable def entryRun (e : α → Kt → Kt) (z : α → Bool) (nr : Nat) (x : α) (K : Kt) : Kt :=
  fun j s => cif Nat.blt j nr then e x K j s else cif z x then K (Nat.succ j) s else false

/-- **All entries of a table of depth `n`.** A missing part must be after `nr`. -/
noncomputable def BT.run (f : α → Kt → Kt) (nr : Nat) (t : BT α) : Nat → Kt → Kt :=
  BT.rec (motive := fun _ => Nat → Kt → Kt)
    (fun n K j s => cif Nat.ble nr j then
      force (Nat.add j (Nat.mul (nat_lit 256) (Nat.pow (nat_lit 2) n))) fun j => K j s else false)
    (fun b n K => cif Nat.beq n (nat_lit 0) then blockRun f b K else fun _ _ => false)
    (fun _ _ il ir n K => Nat.rec (motive := fun _ => Kt) (fun _ _ => false)
      (fun m _ => il m (ir m K)) n) t

/-! ### Soundness of the test -/

section Sound

variable {p : ℕ → α → Prop} {w : ℕ → α → ℕ} {z : α → Prop} {nr : ℕ}

/-- What is known of the entry `x` with the number `j`. -/
def EntryOk (p : ℕ → α → Prop) (z : α → Prop) (nr j : ℕ) (x : α) : Prop :=
  (j < nr → p j x) ∧ (nr ≤ j → z x)

/-- An accepted run over the `m` entries `e k` proves the test for each of them. -/
def Ran (p : ℕ → α → Prop) (w : ℕ → α → ℕ) (z : α → Prop) (nr m : ℕ) (e : ℕ → α)
    (F : Kt → Kt) : Prop :=
  ∀ K j s, F K j s = true → (∀ k < m, EntryOk p z nr (j + k) (e k)) ∧
    K (j + m) (s + ∑ k ∈ range m, if j + k < nr then w (j + k) (e k) else 0) = true

theorem Ran.congr {m : ℕ} {e e' : ℕ → α} {F : Kt → Kt} (h : Ran p w z nr m e F)
    (he : ∀ k < m, e k = e' k) : Ran p w z nr m e' F := by
  intro K j s hr
  obtain ⟨h1, h2⟩ := h K j s hr
  refine ⟨fun k hk => he k hk ▸ h1 k hk, ?_⟩
  have e1 : ∑ k ∈ range m, (if j + k < nr then w (j + k) (e k) else 0) =
      ∑ k ∈ range m, if j + k < nr then w (j + k) (e' k) else 0 :=
    sum_congr rfl fun k hk => by rw [he k (mem_range.1 hk)]
  rwa [← e1]

/-- One run after another. -/
theorem Ran.seq {m m' : ℕ} {e e' : ℕ → α} {F F' : Kt → Kt} (h : Ran p w z nr m e F)
    (h' : Ran p w z nr m' e' F') :
    Ran p w z nr (m + m') (fun k => if k < m then e k else e' (k - m))
      fun K => F (F' K) := by
  intro K j s hr
  obtain ⟨h1, h2⟩ := h _ _ _ hr
  obtain ⟨h3, h4⟩ := h' _ _ _ h2
  refine ⟨fun k hk => ?_, ?_⟩
  · dsimp only
    split_ifs with hm
    · exact h1 k hm
    · have h5 := h3 (k - m) (by omega)
      rwa [show j + m + (k - m) = j + k by omega] at h5
  · have e1 : ∑ k ∈ range m, (if j + k < nr then
        w (j + k) (if k < m then e k else e' (k - m)) else 0) =
        ∑ k ∈ range m, if j + k < nr then w (j + k) (e k) else 0 :=
      sum_congr rfl fun k hk => by rw [ite_eq_left (mem_range.1 hk)]
    have e2 : ∑ k ∈ range m', (if j + (m + k) < nr then
        w (j + (m + k)) (if m + k < m then e (m + k) else e' (m + k - m)) else 0) =
        ∑ k ∈ range m', if j + m + k < nr then w (j + m + k) (e' k) else 0 :=
      sum_congr rfl fun k _ => by
        rw [ite_eq_right (by omega : ¬ m + k < m), Nat.add_sub_cancel_left, add_assoc]
    rw [sum_range_add, e1, e2, ← add_assoc, ← add_assoc]
    exact h4

/-- The entries of a pair of tables with `m` entries each. -/
def pairAt (m : ℕ) (g : ℕ → α → β) (k : ℕ) (x : Pr α) : β :=
  if k < m then g k x.l else g (k - m) x.r

theorem Ran.pair {m : ℕ} {g : ℕ → β → α} {f : β → Kt → Kt}
    (h : ∀ x, Ran p w z nr m (fun k => g k x) (f x)) (x : Pr β) :
    Ran p w z nr (m + m) (fun k => pairAt m g k x) (Pr.run f x) := (h x.l).seq (h x.r)

/-! ### The lookup -/

/-- The half of a pair for the digit `i` of `j`. -/
def sel (j i : ℕ) (x : Pr α) : α := bif j.testBit i then x.r else x.l

theorem beq_land (j i : ℕ) : Nat.beq (Nat.land j (2 ^ i)) 0 = !j.testBit i := by
  have h : Nat.land j (2 ^ i) = (j.testBit i).toNat * 2 ^ i := Nat.and_two_pow j i
  rw [h]
  cases j.testBit i
  · rw [Bool.toNat_false, zero_mul]; rfl
  · rw [Bool.toNat_true, one_mul]
    exact Bool.eq_false_iff.2 fun h => (Nat.two_pow_pos i).ne' (Nat.eq_of_beq_eq_true h)

theorem pick_eq (j i : ℕ) (x : Pr α) : (Bool.rec (motive := fun _ => α) x.r x.l
    (Nat.beq (Nat.land j (2 ^ i)) 0) : α) = sel j i x := by
  rw [beq_land, sel]
  cases j.testBit i <;> rfl

/-- The lookup `h` returns the entry `g` for the lowest `i` digits of `j`. -/
def Looks (i : ℕ) (g : ℕ → β → α) (h : ℕ → β → α) : Prop := ∀ j x, h j x = g (j % 2 ^ i) x

theorem mod_pow_succ_eq (j i : ℕ) :
    j % 2 ^ (i + 1) = j % 2 ^ i + 2 ^ i * (j.testBit i).toNat := by
  rw [pow_succ, Nat.mod_mul, Nat.toNat_testBit]

/-- One more digit. -/
theorem Looks.pair {i : ℕ} {g h : ℕ → β → α} (hl : Looks i g h) :
    Looks (i + 1) (pairAt (2 ^ i) g) fun j x => h j (sel j i x) := fun j x => by
  have h1 : j % 2 ^ (i + 1) = j % 2 ^ i + 2 ^ i * (j.testBit i).toNat := mod_pow_succ_eq j i
  have h2 : j % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  dsimp only
  rw [pairAt, h1, hl, sel]
  cases j.testBit i
  · simp [h2]
  · simp

theorem low8_eq (j : ℕ) (x : B8 α) : low8 j x = sel j 0 (sel j 1 (sel j 2 x)) := by
  rw [← pick_eq, ← pick_eq, ← pick_eq]
  rfl

theorem low32_eq (j : ℕ) (x : B32 α) :
    low32 j x = sel j 0 (sel j 1 (sel j 2 (sel j 3 (sel j 4 x)))) := by
  rw [← pick_eq, ← pick_eq, ← pick_eq, ← pick_eq, ← pick_eq]
  rfl

theorem sel_shift (j i : ℕ) (x : Pr α) : sel (j >>> 3) i x = sel j (3 + i) x := by
  rw [sel, Nat.testBit_shiftRight, sel]

/-- The entry `j` of a block. -/
noncomputable def blockAt (j : ℕ) (b : B32 (B8 α)) : α := low8 j (low32 (j >>> 3) b)

/-- The entries of a block in their order. -/
def entryAt : ℕ → B32 (B8 α) → α :=
  pairAt (2 ^ 7) (pairAt (2 ^ 6) (pairAt (2 ^ 5) (pairAt (2 ^ 4) (pairAt (2 ^ 3) (pairAt (2 ^ 2)
    (pairAt (2 ^ 1) (pairAt (2 ^ 0) fun _ x => x)))))))

theorem blockAt_eq (j : ℕ) (b : B32 (B8 α)) : blockAt j b = entryAt (j % 256) b := by
  have h : Looks 0 (fun _ (x : α) => x) fun _ x => x := fun _ _ => rfl
  refine Eq.trans ?_ (h.pair.pair.pair.pair.pair.pair.pair.pair j b)
  rw [blockAt, low8_eq, low32_eq]
  simp only [sel_shift]

theorem blockAt_mod (j : ℕ) (b : B32 (B8 α)) : blockAt (j % 256) b = blockAt j b := by
  rw [blockAt_eq, blockAt_eq, Nat.mod_mod]

theorem BT.at_eq (t : BT α) (d : B32 (B8 α)) (tp j : ℕ) :
    t.at d tp j = blockAt j (t.top d (j / 256) tp) := by
  have h : j >>> 3 >>> 5 = j / 256 := by
    rw [← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]
  rw [BT.at, force_eq, BT.mid, force_eq, blockAt, ← h]
  rfl

theorem BT.top_nd (l r : BT α) (d : B32 (B8 α)) (u m : ℕ) : (BT.nd l r).top d u (2 ^ m) =
    bif u.testBit m then r.top d u (2 ^ m / 2) else l.top d u (2 ^ m / 2) := by
  have e : (BT.nd l r).top d u (2 ^ m) = (cif Nat.beq (Nat.land u (2 ^ m)) 0 then
    l.top d u (2 ^ m >>> 1) else r.top d u (2 ^ m >>> 1)) := rfl
  rw [e, beq_land, Nat.shiftRight_eq_div_pow, pow_one]
  cases u.testBit m <;> rfl

theorem BT.top_zero (t : BT α) (d : B32 (B8 α)) (u v : ℕ) : t.top d u 0 = t.top d v 0 := by
  induction t with
  | nil => rfl
  | lf b => rfl
  | nd l r ihl ihr =>
    have e (u : ℕ) : (BT.nd l r).top d u 0 = l.top d u 0 := by
      have h : Nat.land u 0 = 0 := Nat.and_zero u
      change (cif Nat.beq (Nat.land u 0) 0 then l.top d u 0 else r.top d u 0) = _
      rw [h]
      rfl
    rw [e, e, ihl]

/-- Only the lowest digits count. -/
theorem BT.top_mod (t : BT α) (d : B32 (B8 α)) : ∀ (n u : ℕ),
    t.top d (u % 2 ^ n) (2 ^ n / 2) = t.top d u (2 ^ n / 2) := by
  induction t with
  | nil => exact fun _ _ => rfl
  | lf b => exact fun _ _ => rfl
  | nd l r ihl ihr =>
    intro n u
    cases n with
    | zero => exact BT.top_zero _ d _ _
    | succ m =>
      have h (v : ℕ) : v % 2 ^ (m + 1) % 2 ^ m = v % 2 ^ m :=
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 m.le_succ)
      rw [pow_succ, Nat.mul_div_cancel _ Nat.two_pos, ← pow_succ, BT.top_nd, BT.top_nd,
        Nat.testBit_mod_two_pow, decide_eq_true m.lt_succ_self, Bool.true_and, ← ihl m, ← ihr m,
        h, ihl, ihr]

/-! ### All entries -/

/-- The entries of a tree are those of the left part, and then those of the right part. -/
theorem BT.at_nd (l r : BT α) (d : B32 (B8 α)) {m k : ℕ} (hk : k < 256 * 2 ^ (m + 1)) :
    (BT.nd l r).at d (2 ^ (m + 1) / 2) k = if k < 256 * 2 ^ m then l.at d (2 ^ m / 2) k else
      r.at d (2 ^ m / 2) (k - 256 * 2 ^ m) := by
  symm
  have e : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [pow_succ, Nat.mul_div_cancel _ Nat.two_pos]
  rw [BT.at_eq (BT.nd l r), e, BT.top_nd]
  have hu : k / 256 < 2 ^ (m + 1) := Nat.div_lt_of_lt_mul hk
  split_ifs with h1
  · have h2 : k / 256 < 2 ^ m := Nat.div_lt_of_lt_mul h1
    rw [Nat.testBit_lt_two_pow h2, Bool.cond_false, BT.at_eq l]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    have h3 : (256 * 2 ^ m + k') / 256 = 2 ^ m + k' / 256 := by
      rw [Nat.mul_add_div (by norm_num)]
    have h4 : k' / 256 < 2 ^ m := by rw [h3, pow_succ] at hu; omega
    rw [h3, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h4, Bool.not_false, Bool.cond_true,
      ← BT.top_mod r d m (2 ^ m + _), Nat.add_mod_left, BT.top_mod, Nat.add_sub_cancel_left,
      BT.at_eq r, ← blockAt_mod (256 * 2 ^ m + k'), mul_comm, Nat.mul_add_mod_self_right,
      blockAt_mod]

theorem ran_block {f : α → Kt → Kt} (hf : ∀ x, Ran p w z nr 1 (fun _ => x) (f x))
    (b : B32 (B8 α)) : Ran p w z nr 256 (fun k => blockAt k b) (blockRun f b) := by
  have h := Ran.pair (Ran.pair (Ran.pair (Ran.pair (Ran.pair (Ran.pair (Ran.pair
    (Ran.pair (g := fun _ x => x) hf))))))) b
  refine h.congr fun k hk => ?_
  rw [blockAt_eq, Nat.mod_eq_of_lt hk]
  rfl

theorem ran_entry {e : α → Kt → Kt} {z' : α → Bool}
    (he : ∀ x K j s, j < nr → e x K j s = true → p j x ∧ K (j + 1) (s + w j x) = true)
    (hz : ∀ x, z' x = true → z x) (x : α) :
    Ran p w z nr 1 (fun _ => x) (entryRun e z' nr x) := by
  intro K j s hr
  rw [entryRun, rec_eq, rec_eq] at hr
  rw [sum_range_one, add_zero]
  split_ifs at hr with h1 h2
  · have h3 : j < nr := Nat.le_of_ble_eq_true h1
    obtain ⟨h4, h5⟩ := he x K j s h3 hr
    refine ⟨fun k hk => ?_, by rwa [ite_eq_left h3]⟩
    obtain rfl : k = 0 := by omega
    exact ⟨fun _ => h4, fun h => absurd h3 (not_lt.2 h)⟩
  · have h3 : ¬ j < nr := fun h => h1 (Nat.ble_eq_true_of_le h)
    refine ⟨fun k hk => ?_, by rwa [ite_eq_right h3]⟩
    obtain rfl : k = 0 := by omega
    exact ⟨fun h => absurd h h3, fun _ => hz x h2⟩

theorem ran_table {f : α → Kt → Kt} (hf : ∀ x, Ran p w z nr 1 (fun _ => x) (f x))
    {d : B32 (B8 α)} (hd : ∀ k, z (blockAt k d)) (t : BT α) : ∀ n,
    Ran p w z nr (256 * 2 ^ n) (fun k => t.at d (2 ^ n / 2) k) (t.run f nr n) := by
  induction t with
  | nil =>
    intro n K j s hr
    have hr' : (cif Nat.ble nr j then
      force (j + 256 * 2 ^ n) fun j => K j s else false) = true := hr
    rw [rec_eq, force_eq] at hr'
    split_ifs at hr' with h
    have h1 : nr ≤ j := Nat.le_of_ble_eq_true h
    refine ⟨fun k _ => ⟨fun h2 => by omega, fun _ => ?_⟩, ?_⟩
    · dsimp only
      rw [BT.at_eq]
      exact hd k
    · rwa [sum_eq_zero fun k _ => ite_eq_right (by omega), add_zero]
  | lf b =>
    intro n K j s hr
    have hr' : (cif Nat.beq n 0 then blockRun f b K else fun _ _ => false) j s = true := hr
    rw [rec_eq] at hr'
    split_ifs at hr' with h
    obtain rfl := Nat.eq_of_beq_eq_true h
    refine ((ran_block hf b).congr fun k _ => ?_) K j s hr'
    rw [BT.at_eq]
    rfl
  | nd l r ihl ihr =>
    intro n
    cases n with
    | zero => exact fun K j s hr => absurd hr Bool.false_ne_true
    | succ m =>
      have h := (ihl m).seq (ihr m)
      rw [← mul_two, mul_assoc, ← pow_succ] at h
      exact h.congr fun k hk => (BT.at_nd l r d hk).symm

/-! ### Tables in parts -/

/-- A part of a table: a tree `t` of depth `n`, whose first entry has the number `j`. All its
entries are good, and the sum of the numbers `w` goes from `s` to `s'`. -/
structure Part (p : ℕ → α → Prop) (w : ℕ → α → ℕ) (z : α → Prop) (nr : ℕ) (d : B32 (B8 α))
    (t : BT α) (n j s s' : ℕ) : Prop where
  /-- The entries. -/
  entry : ∀ k < 256 * 2 ^ n, EntryOk p z nr (j + k) (t.at d (2 ^ n / 2) k)
  /-- The sum. -/
  sum : s' = s + ∑ k ∈ range (256 * 2 ^ n),
    if j + k < nr then w (j + k) (t.at d (2 ^ n / 2) k) else 0

/-- **An accepted test of a part.** -/
theorem BT.run_part {e : α → Kt → Kt} {z' : α → Bool} {t : BT α} {d : B32 (B8 α)} {n j s s' : ℕ}
    (he : ∀ x K j s, j < nr → e x K j s = true → p j x ∧ K (j + 1) (s + w j x) = true)
    (hz : ∀ x, z' x = true → z x) (hd : ∀ k, z (blockAt k d))
    (h : t.run (entryRun e z' nr) nr n (fun _ s => Nat.beq s s') j s = true) :
    Part p w z nr d t n j s s' := by
  obtain ⟨h1, h2⟩ := ran_table (ran_entry he hz) hd t n _ _ _ h
  exact ⟨h1, (Nat.eq_of_beq_eq_true h2).symm⟩

/-- A missing part, after all entries. -/
theorem Part.nil {d : B32 (B8 α)} (hd : ∀ k, z (blockAt k d)) {n j s : ℕ} (hj : nr ≤ j) :
    Part p w z nr d .nil n j s s := by
  refine ⟨fun k _ => ⟨fun h => by omega, fun _ => ?_⟩, ?_⟩
  · rw [BT.at_eq]
    exact hd k
  · rw [sum_eq_zero fun k _ => ite_eq_right (by omega), add_zero]

/-- **Two parts, one after the other.** -/
theorem Part.nd {d : B32 (B8 α)} {t t' : BT α} {n j s s' s'' : ℕ}
    (h : Part p w z nr d t n j s s') (h' : Part p w z nr d t' n (j + 256 * 2 ^ n) s' s'') :
    Part p w z nr d (.nd t t') (n + 1) j s s'' := by
  have e1 : 256 * 2 ^ (n + 1) = 256 * 2 ^ n + 256 * 2 ^ n := by rw [pow_succ]; omega
  constructor
  · intro k hk
    rw [BT.at_nd t t' d hk]
    split_ifs with h1
    · exact h.entry k h1
    · have h2 := h'.entry (k - 256 * 2 ^ n) (by omega)
      rwa [show j + 256 * 2 ^ n + (k - 256 * 2 ^ n) = j + k by omega] at h2
  · rw [h'.sum, h.sum, e1, sum_range_add, add_assoc]
    congr 2
    · refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      rw [BT.at_nd t t' d (by omega), ite_eq_left hk]
    · refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      rw [BT.at_nd t t' d (by omega),
        ite_eq_right (by omega : ¬ 256 * 2 ^ n + k < 256 * 2 ^ n), Nat.add_sub_cancel_left,
        add_assoc]

/-- **The whole table.** -/
theorem Part.all {d : B32 (B8 α)} {t : BT α} {n W : ℕ} (h : Part p w z nr d t n 0 0 W)
    (hn : nr ≤ 256 * 2 ^ n) : (∀ j < nr, p j (t.at d (2 ^ n / 2) j)) ∧
      (∀ j, nr ≤ j → j < 256 * 2 ^ n → z (t.at d (2 ^ n / 2) j)) ∧
        ∑ j ∈ range nr, w j (t.at d (2 ^ n / 2) j) = W := by
  obtain ⟨h1, h2⟩ := h
  simp only [zero_add] at h1 h2
  refine ⟨fun j hj => (h1 j (hj.trans_le hn)).1 hj, fun j hj hj' => (h1 j hj').2 hj, ?_⟩
  rw [h2, ← sum_filter]
  refine sum_congr (ext fun j => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_range]
  omega

/-- **An accepted test holds for each entry that the lookup can return.** The table has the depth
`n` and `nr` entries, which satisfy `p`. The numbers from `nr` to `256 * 2 ^ n` give entries that
satisfy `z`. The sum of the numbers `w` over the entries is `W`. -/
theorem BT.run_sound {e : α → Kt → Kt} {z' : α → Bool} {t : BT α} {d : B32 (B8 α)} {n W : ℕ}
    (he : ∀ x K j s, j < nr → e x K j s = true → p j x ∧ K (j + 1) (s + w j x) = true)
    (hz : ∀ x, z' x = true → z x) (hd : ∀ k, z (blockAt k d)) (hn : nr ≤ 256 * 2 ^ n)
    (h : t.run (entryRun e z' nr) nr n (fun _ s => Nat.beq s W) 0 0 = true) :
    (∀ j < nr, p j (t.at d (2 ^ n / 2) j)) ∧
      (∀ j, nr ≤ j → j < 256 * 2 ^ n → z (t.at d (2 ^ n / 2) j)) ∧
        ∑ j ∈ range nr, w j (t.at d (2 ^ n / 2) j) = W :=
  (BT.run_part he hz hd h).all hn

end Sound

/-! ### Maps -/

/-- The images of a pair. -/
def Pr.map (f : α → β) (x : Pr α) : Pr β := ⟨f (prj! 0 x), f (prj! 1 x)⟩

/-- The images of a block. -/
def blockMap (f : α → β) : B32 (B8 α) → B32 (B8 β) :=
  Pr.map (Pr.map (Pr.map (Pr.map (Pr.map (Pr.map (Pr.map (Pr.map f)))))))

/-- The images of a table. -/
noncomputable def BT.map (f : α → β) (t : BT α) : BT β :=
  BT.rec .nil (fun b => .lf (blockMap f b)) (fun _ _ l r => .nd l r) t

theorem sel_map (f : α → β) (j i : ℕ) (x : Pr α) : sel j i (x.map f) = f (sel j i x) := by
  rw [sel, sel]
  cases j.testBit i <;> rfl

theorem blockAt_map (f : α → β) (j : ℕ) (b : B32 (B8 α)) :
    blockAt j (blockMap f b) = f (blockAt j b) := by
  simp only [blockAt, low8_eq, low32_eq, blockMap, sel_map]

theorem BT.top_map (f : α → β) (t : BT α) (d : B32 (B8 α)) : ∀ u b,
    (t.map f).top (blockMap f d) u b = blockMap f (t.top d u b) := by
  induction t with
  | nil => exact fun _ _ => rfl
  | lf b => exact fun _ _ => rfl
  | nd l r ihl ihr =>
    intro u b
    change (cif Nat.beq (Nat.land u b) 0 then (l.map f).top (blockMap f d) u (b >>> 1) else
      (r.map f).top (blockMap f d) u (b >>> 1)) = blockMap f (cif Nat.beq (Nat.land u b) 0 then
        l.top d u (b >>> 1) else r.top d u (b >>> 1))
    rw [ihl, ihr]
    cases Nat.beq (Nat.land u b) 0 <;> rfl

/-- **The lookup commutes with a map of the entries.** -/
theorem BT.at_map (f : α → β) (t : BT α) (d : B32 (B8 α)) (tp j : ℕ) :
    (t.map f).at (blockMap f d) tp j = f (t.at d tp j) := by
  rw [BT.at_eq, BT.at_eq, BT.top_map, blockAt_map]

end QED.Algebra.RowCert

end

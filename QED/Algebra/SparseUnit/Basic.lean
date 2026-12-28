/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Large sparse systems modulo 31 without a nonzero solution

A system of `n` linear equations for `n` numbers modulo `31` is given by its sparse rows, with the
columns and the rows in any order. Here is a test, for the evaluation by the kernel, which shows
that zero is the only solution. It follows the elimination of Gauss, but only the multipliers are
given to the kernel; it computes the rows itself.

* A row is one number (`pk`) with a digit of `16` bits for each column. The columns are numbered
  again (`Sys.pos`), such that the pivots of the elimination decrease.
* Sums and multiples of rows are those of the numbers. Since `2 ^ 5 = 1` modulo `31`, the digits
  are reduced for all columns together (`Sys.fold`, `Sys.red`), with a few operations on the bits.
* `Row S`: a number whose digits, as a linear form, vanish at each solution. `Sys.test` computes a
  row from an equation and from rows that are known already; `Sys.good_of_test` is its soundness.
* `Sys.eq_zero`: if there is a row with the leading digit `1` for each column, then zero is the
  only solution.
-/

@[expose] public section

noncomputable section

open Finset

namespace QED.Algebra.SparseUnit

/-! ### Numbers with digits of 16 bits -/

/-- The number with the digits `a s`, `s < n`, of `16` bits. -/
def pk (n : ℕ) (a : ℕ → ℕ) : ℕ := ∑ s ∈ range n, a s * 2 ^ (16 * s)

theorem pk_succ (n : ℕ) (a : ℕ → ℕ) : pk (n + 1) a = 2 ^ 16 * pk n (fun s => a (s + 1)) + a 0 := by
  have h (s : ℕ) : a (s + 1) * 2 ^ (16 * (s + 1)) = 2 ^ 16 * (a (s + 1) * 2 ^ (16 * s)) := by
    rw [Nat.mul_succ, pow_add]
    ring
  simp only [pk, sum_range_succ', h, ← mul_sum, Nat.mul_zero, pow_zero, mul_one]

theorem pk_add (n : ℕ) (a b : ℕ → ℕ) : pk n a + pk n b = pk n fun s => a s + b s := by
  simp only [pk, add_mul, sum_add_distrib]

theorem mul_pk (n c : ℕ) (a : ℕ → ℕ) : c * pk n a = pk n fun s => c * a s := by
  simp only [pk, mul_sum, mul_assoc]

/-- The bits of a number are those of its digits. -/
theorem testBit_pk : ∀ (n : ℕ) {a : ℕ → ℕ}, (∀ s, a s < 2 ^ 16) → ∀ j,
    (pk n a).testBit j = (decide (j / 16 < n) && (a (j / 16)).testBit (j % 16))
  | 0, a, _, j => by simp [pk]
  | n + 1, a, ha, j => by
    rw [pk_succ, Nat.testBit_two_pow_mul_add _ (ha 0)]
    split_ifs with h
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [Nat.add_sub_cancel_left, testBit_pk n (fun s => ha (s + 1)),
        Nat.add_div_left _ (by norm_num), Nat.add_mod_left]
      simp

/-- The shift by `h` bits and a mask with at most `16 - h` bits act on each digit. -/
theorem shift_land_pk (n h m : ℕ) {a : ℕ → ℕ} (ha : ∀ s, a s < 2 ^ 16) (hh : h ≤ 16)
    (hm : m < 2 ^ (16 - h)) :
    Nat.land (Nat.shiftRight (pk n a) h) (pk n fun _ => m) =
      pk n fun s => Nat.land (a s / 2 ^ h) m := by
  have hm' : m < 2 ^ 16 := hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine Nat.eq_of_testBit_eq fun j => ?_
  have e1 : Nat.land (Nat.shiftRight (pk n a) h) (pk n fun _ => m) =
      (pk n a >>> h) &&& pk n fun _ => m := rfl
  have e2 : (fun s => Nat.land (a s / 2 ^ h) m) = fun s => (a s / 2 ^ h) &&& m := rfl
  rw [e1, e2, Nat.testBit_and, Nat.testBit_shiftRight, testBit_pk n ha, testBit_pk n fun _ => hm',
    testBit_pk n fun s => Nat.and_lt_two_pow _ hm', Nat.testBit_and, Nat.testBit_div_two_pow]
  by_cases h1 : j % 16 + h < 16
  · have h2 : (h + j) / 16 = j / 16 := by omega
    have h3 : (h + j) % 16 = j % 16 + h := by omega
    rw [h2, h3]
    cases decide (j / 16 < n) <;> simp
  · have h2 : m.testBit (j % 16) = false :=
      Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [h2]

theorem land_pk (n m : ℕ) {a : ℕ → ℕ} (ha : ∀ s, a s < 2 ^ 16) (hm : m < 2 ^ 16) :
    Nat.land (pk n a) (pk n fun _ => m) = pk n fun s => Nat.land (a s) m := by
  have h := shift_land_pk n 0 m ha (by norm_num) hm
  simpa using h

/-! ### The system -/

/-- A system of `n` equations: `r i` is the list of the columns and of the coefficients of the
equation `i`. The numbers `P` and `C` have, in digits of `14` bits, the new numbers of the columns
and the columns with these numbers; `R` has the digits `1`. -/
structure Sys where
  /-- The number of the equations. -/
  n : ℕ
  /-- The equations. -/
  r : ℕ → List (ℕ × ℕ)
  /-- The new numbers of the columns. -/
  P : ℕ
  /-- The columns with the new numbers. -/
  C : ℕ
  /-- The number with the digits `1`. -/
  R : ℕ
  hR : Nat.add (Nat.mul 65535 R) 1 = Nat.pow 2 (Nat.mul 16 n)

variable {S : Sys}

/-- The value of a row at `y`. -/
def rowSum (y : ℕ → ZMod 31) (l : List (ℕ × ℕ)) : ZMod 31 := (l.map fun e => e.2 * y e.1).sum

namespace Sys

/-- The new number of a column. -/
def pos (S : Sys) (c : ℕ) : ℕ := Nat.land (Nat.shiftRight S.P (Nat.mul 14 c)) 16383

/-- The column with a new number. -/
def col (S : Sys) (s : ℕ) : ℕ := Nat.land (Nat.shiftRight S.C (Nat.mul 14 s)) 16383

theorem R_eq (S : Sys) : S.R = pk S.n fun _ => 1 := by
  have h : ∀ n, 65535 * pk n (fun _ => 1) + 1 = 2 ^ (16 * n) := by
    intro n
    induction n with
    | zero => simp [pk]
    | succ n ih =>
      rw [pk_succ, show 16 * (n + 1) = 16 * n + 16 by ring, pow_add, ← ih]
      ring
  have h1 : 65535 * S.R + 1 = 2 ^ (16 * S.n) := S.hR
  have h2 := h S.n
  omega

theorem mask (S : Sys) (m : ℕ) : Nat.mul m S.R = pk S.n fun _ => m := by
  change m * S.R = _
  rw [R_eq, mul_pk]
  simp

/-- One step of the reduction of the digits. -/
def fold (S : Sys) (A : ℕ) : ℕ :=
  Nat.add (Nat.land A (Nat.mul 1023 S.R)) (Nat.land (Nat.shiftRight A 10) (Nat.mul 63 S.R))

/-- The last step of the reduction of the digits. -/
def last (S : Sys) (A : ℕ) : ℕ :=
  Nat.land (Nat.add A (Nat.land (Nat.shiftRight (Nat.mul 33 (Nat.add A S.R)) 10)
    (Nat.mul 63 S.R))) (Nat.mul 31 S.R)

/-- The digits modulo `31`. -/
def red (S : Sys) (A : ℕ) : ℕ := S.last (S.fold (S.fold A))

end Sys

/-- The digits of `A` are at most `b`, and they are the coefficients of the form `f`. -/
def Is (n b A : ℕ) (f : (ℕ → ZMod 31) → ZMod 31) : Prop :=
  ∃ a : ℕ → ℕ, A = pk n a ∧ (∀ s, a s ≤ b) ∧ ∀ z, ∑ s ∈ range n, (a s : ZMod 31) * z s = f z

namespace Is

variable {n b b' A A' : ℕ} {f f' : (ℕ → ZMod 31) → ZMod 31}

theorem zero (n : ℕ) : Is n 0 0 fun _ => 0 :=
  ⟨fun _ => 0, by simp [pk], fun _ => le_rfl, fun z => by simp⟩

theorem add (h : Is n b A f) (h' : Is n b' A' f') :
    Is n (Nat.add b b') (Nat.add A A') fun z => f z + f' z := by
  obtain ⟨a, rfl, h1, h2⟩ := h
  obtain ⟨a', rfl, h1', h2'⟩ := h'
  refine ⟨fun s => a s + a' s, pk_add n a a', fun s => Nat.add_le_add (h1 s) (h1' s), fun z => ?_⟩
  beta_reduce
  rw [← h2, ← h2', ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by push_cast; ring

theorem mul (c : ℕ) (h : Is n b A f) : Is n (Nat.mul b c) (Nat.mul c A) fun z => c * f z := by
  obtain ⟨a, rfl, h1, h2⟩ := h
  refine ⟨fun s => c * a s, mul_pk n c a, fun s => ?_, fun z => ?_⟩
  · exact (Nat.mul_le_mul_left c (h1 s)).trans_eq (Nat.mul_comm c b)
  · beta_reduce
    rw [← h2, mul_sum]
    exact sum_congr rfl fun s _ => by push_cast; ring

/-- A change of the digits which keeps them modulo `31`. -/
theorem of_mod {a a' : ℕ → ℕ} (h : ∀ z, ∑ s ∈ range n, (a s : ZMod 31) * z s = f z)
    (h1 : ∀ s, a' s % 31 = a s % 31) (h2 : ∀ s, a' s ≤ b) : Is n b (pk n a') f := by
  refine ⟨a', rfl, h2, fun z => ?_⟩
  rw [← h]
  refine sum_congr rfl fun s _ => ?_
  rw [(ZMod.natCast_eq_natCast_iff' (a' s) (a s) 31).2 (h1 s)]

theorem land_mod (a k : ℕ) : Nat.land a (2 ^ k - 1) = a % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod a k

theorem fold_mod {a : ℕ} (h : a < 2 ^ 16) : (a % 1024 + a / 1024 % 64) % 31 = a % 31 := by
  have h1 : a / 1024 % 64 = a / 1024 := Nat.mod_eq_of_lt (by omega)
  have h2 := Nat.div_add_mod a 1024
  omega

theorem last_mod : ∀ a < 1024, (a + 33 * (a + 1) / 1024 % 64) % 32 = a % 31 := by decide +kernel

theorem fold (h : Is S.n b A f) (hb : b ≤ 65535) : Is S.n 1086 (S.fold A) f := by
  obtain ⟨a, rfl, h1, h2⟩ := h
  have h3 (s : ℕ) : a s < 2 ^ 16 := by have := h1 s; omega
  have e : S.fold (pk S.n a) = pk S.n fun s => a s % 1024 + a s / 1024 % 64 := by
    rw [Sys.fold, S.mask, S.mask, land_pk _ _ h3 (by norm_num),
      shift_land_pk _ _ _ h3 (by norm_num) (by norm_num)]
    refine (pk_add _ _ _).trans (congrArg (pk S.n) (funext fun s => ?_))
    exact congrArg₂ _ (land_mod _ 10) (land_mod _ 6)
  rw [e]
  refine of_mod h2 (fun s => fold_mod (h3 s)) fun s => ?_
  have := h3 s
  omega

/-- The second step gives still smaller digits. -/
theorem fold' (h : Is S.n 1086 A f) : Is S.n 1023 (S.fold A) f := by
  obtain ⟨a, rfl, h1, h2⟩ := h
  have h3 (s : ℕ) : a s < 2 ^ 16 := by have := h1 s; omega
  have e : S.fold (pk S.n a) = pk S.n fun s => a s % 1024 + a s / 1024 % 64 := by
    rw [Sys.fold, S.mask, S.mask, land_pk _ _ h3 (by norm_num),
      shift_land_pk _ _ _ h3 (by norm_num) (by norm_num)]
    refine (pk_add _ _ _).trans (congrArg (pk S.n) (funext fun s => ?_))
    exact congrArg₂ _ (land_mod _ 10) (land_mod _ 6)
  rw [e]
  refine of_mod h2 (fun s => fold_mod (h3 s)) fun s => ?_
  have := h1 s
  omega

theorem last (h : Is S.n 1023 A f) : Is S.n 30 (S.last A) f := by
  obtain ⟨a, rfl, h1, h2⟩ := h
  have e1 : Nat.mul 33 (Nat.add (pk S.n a) S.R) = pk S.n fun s => 33 * (a s + 1) := by
    rw [S.R_eq]
    change 33 * (pk S.n a + _) = _
    rw [pk_add, mul_pk]
  have e : S.last (pk S.n a) = pk S.n fun s => (a s + 33 * (a s + 1) / 1024 % 64) % 32 := by
    rw [Sys.last, e1, S.mask, S.mask, shift_land_pk _ _ _ (fun s => by have := h1 s; omega)
      (by norm_num) (by norm_num)]
    refine (congrArg (Nat.land · _) (pk_add _ _ _)).trans ?_
    have h3 (s : ℕ) : Nat.land (33 * (a s + 1) / 2 ^ 10) 63 = 33 * (a s + 1) / 1024 % 64 :=
      land_mod _ 6
    simp only [h3]
    rw [land_pk _ _ (fun s => by have := h1 s; omega) (by norm_num)]
    exact congrArg (pk S.n) (funext fun s => land_mod _ 5)
  rw [e]
  have key (s : ℕ) := last_mod _ (Nat.lt_succ_of_le (h1 s))
  refine of_mod h2 (fun s => ?_) fun s => ?_ <;> rw [key] <;> omega

theorem red (h : Is S.n b A f) (hb : b ≤ 65535) : Is S.n 30 (S.red A) f := (h.fold hb).fold'.last

end Is

/-! ### Rows that vanish at the solutions -/

/-- The digits of `u` are at most `30`, and the form with these coefficients vanishes at each
solution, where `z s` is the value for the column with the new number `s`. -/
def Sys.Good (S : Sys) (u : ℕ) : Prop := ∃ f, Is S.n 30 u f ∧
  ∀ z : ℕ → ZMod 31, (∀ i < S.n, rowSum (fun c => z (S.pos c)) (S.r i) = 0) → f z = 0

/-- A row that is known to vanish at the solutions. -/
structure Row (S : Sys) where
  /-- The row as a number. -/
  u : ℕ
  good : S.Good u

/-- The identity; one unfolding brings the kernel back to its loop, so long loops do not nest. -/
def step (b : Bool) : Bool := b

/-- A sum of multiples of known rows, with places where the digits are reduced. -/
inductive Comb (S : Sys)
  | nil
  | cons (c : ℕ) (ρ : Row S) (t : Comb S)
  | fold (t : Comb S)

/-- The test that a sum has the digits of `u`, after the number `A` with digits up to `b`. -/
def Comb.test (u : ℕ) (t : Comb S) : ℕ → ℕ → Bool :=
  Comb.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun A b => Bool.rec false (Nat.beq (S.red A) u) (Nat.ble b 65535))
    (fun c ρ _ ih A b => step (ih (Nat.add A (Nat.mul c ρ.u)) (Nat.add b (Nat.mul 30 c))))
    (fun _ ih A b => Bool.rec false (step (ih (S.fold A) 1086)) (Nat.ble b 65535)) t

/-- The sum of a sparse row as a number, for the further test `k`. -/
def Sys.pack (S : Sys) (k : ℕ → Bool) (l : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun A _ => k A)
    (fun e _ ih A b => (fun A' b' => Bool.rec false (Bool.rec false (step (ih A' b'))
        (Nat.ble b' 65535)) (Nat.ble A' (Nat.mul 65535 S.R)))
      (Nat.add A (Nat.shiftLeft (Nat.mod e.2 31) (Nat.mul 16 (S.pos e.1)))) (Nat.add b 30)) l

/-- The row `u` is the equation `i` times `e` plus the sum `t`, modulo `31`. -/
def Sys.test (S : Sys) (i e : ℕ) (t : Comb S) (u : ℕ) : Bool :=
  Bool.rec false (S.pack (fun A => t.test u (Nat.mul e (S.red A)) (Nat.mul 30 e)) (S.r i) 0 0)
    (Nat.ble (Nat.succ i) S.n)

theorem of_rec {b c : Bool} (h : (Bool.rec false c b : Bool) = true) : b = true ∧ c = true := by
  cases b
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

theorem Comb.good {u : ℕ} (t : Comb S) : ∀ {A b : ℕ} {f}, Is S.n b A f →
    (∀ z : ℕ → ZMod 31, (∀ i < S.n, rowSum (fun c => z (S.pos c)) (S.r i) = 0) → f z = 0) →
    t.test u A b = true → S.Good u := by
  induction t with
  | nil =>
    intro A b f h h0 ht
    obtain ⟨h1, h2⟩ := of_rec ht
    exact Nat.eq_of_beq_eq_true h2 ▸ ⟨f, h.red (Nat.le_of_ble_eq_true h1), h0⟩
  | cons c ρ t ih =>
    intro A b f h h0 ht
    obtain ⟨g, h1, h2⟩ := ρ.good
    exact ih (h.add (h1.mul c)) (fun z hz => by rw [h0 z hz, h2 z hz]; ring) ht
  | fold t ih =>
    intro A b f h h0 ht
    obtain ⟨h1, h2⟩ := of_rec ht
    exact ih (h.fold (Nat.le_of_ble_eq_true h1)) h0 h2

/-- One digit. -/
theorem Is.single {n v s b : ℕ} (hv : v ≤ b) (hs : s < n) :
    Is n b (v * 2 ^ (16 * s)) fun z => v * z s := by
  refine ⟨fun k => if k = s then v else 0, ?_, fun k => ?_, fun z => ?_⟩
  · simp [pk, ite_mul, hs]
  · dsimp only
    split_ifs <;> omega
  · simp [ite_mul, hs, apply_ite (Nat.cast : ℕ → ZMod 31)]

theorem Sys.pack_sound {k : ℕ → Bool} : ∀ (l : List (ℕ × ℕ)) {A b : ℕ} {f}, Is S.n b A f →
    b ≤ 65535 → S.pack k l A b = true → ∃ A' b', b' ≤ 65535 ∧ k A' = true ∧
      Is S.n b' A' fun z => f z + rowSum (fun c => z (S.pos c)) l
  | [], A, b, f, h, hb, ht => ⟨A, b, hb, ht, by simpa [rowSum] using h⟩
  | e :: l, A, b, f, h, _, ht => by
    obtain ⟨h1, h2⟩ := of_rec ht
    obtain ⟨h3, h4⟩ := of_rec h2
    have e1 : Nat.shiftLeft (Nat.mod e.2 31) (Nat.mul 16 (S.pos e.1)) =
        e.2 % 31 * 2 ^ (16 * S.pos e.1) := Nat.shiftLeft_eq _ _
    have h5 : Is S.n 30 (Nat.shiftLeft (Nat.mod e.2 31) (Nat.mul 16 (S.pos e.1)))
        fun z => e.2 * z (S.pos e.1) := by
      rw [e1]
      have h6 : ((e.2 % 31 : ℕ) : ZMod 31) = e.2 := ZMod.natCast_mod _ _
      by_cases hs : S.pos e.1 < S.n
      · simpa only [h6] using Is.single (b := 30) (v := e.2 % 31) (by omega) hs
      · have h7 : e.2 % 31 = 0 := by
          by_contra h8
          have h9 : A + e.2 % 31 * 2 ^ (16 * S.pos e.1) ≤ 65535 * S.R :=
            e1 ▸ Nat.le_of_ble_eq_true h1
          have h10 : 65535 * S.R + 1 = 2 ^ (16 * S.n) := S.hR
          have h11 : 2 ^ (16 * S.n) ≤ 2 ^ (16 * S.pos e.1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h12 := Nat.le_mul_of_pos_left (2 ^ (16 * S.pos e.1)) (Nat.pos_of_ne_zero h8)
          omega
        rw [h7] at h6 ⊢
        obtain ⟨a, ha, h8, h9⟩ := Is.zero S.n
        refine ⟨a, by simpa using ha, fun s => (h8 s).trans (by norm_num), fun z => ?_⟩
        beta_reduce
        rw [h9, ← h6, Nat.cast_zero, zero_mul]
    obtain ⟨A', b', h6, h7, h8⟩ := Sys.pack_sound l (h.add h5) (Nat.le_of_ble_eq_true h3) h4
    refine ⟨A', b', h6, h7, ?_⟩
    simpa only [rowSum, List.map_cons, List.sum_cons, add_assoc] using h8

/-- **The soundness of the test**: the result vanishes at each solution. -/
theorem Sys.good_of_test {i e u : ℕ} {t : Comb S} (h : S.test i e t u = true) : S.Good u := by
  obtain ⟨h1, h2⟩ := of_rec h
  obtain ⟨A, b, hb, h3, h4⟩ := S.pack_sound _ (Is.zero S.n) (by norm_num) h2
  refine t.good ((h4.red hb).mul e) (fun z hz => ?_) h3
  rw [hz i (Nat.le_of_ble_eq_true h1)]
  ring

/-- Three rows are stored in one number; this is the one with the digits from the bit `h` on. -/
def Sys.part (S : Sys) (w h : ℕ) : ℕ := Nat.land (Nat.shiftRight w h) (Nat.mul 31 S.R)

/-! ### The solution from the leading digits -/

/-- The first `s` columns, in the new order, are zero for each solution. -/
def Sys.Zero (S : Sys) (s : ℕ) : Prop := s ≤ S.n ∧
  ∀ z : ℕ → ZMod 31, (∀ i < S.n, rowSum (fun c => z (S.pos c)) (S.r i) = 0) → ∀ k < s, z k = 0

theorem Sys.zero_zero (S : Sys) : S.Zero 0 :=
  ⟨Nat.zero_le _, fun _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- The rows of a list have the leading digit `1` at `s`, `s + 1`, … -/
def Sys.lead (S : Sys) (l : List (Row S)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun ρ _ ih s => Bool.rec false (step (ih (Nat.succ s)))
      (Nat.beq (Nat.shiftRight ρ.u (Nat.mul 16 s)) 1)) l

theorem Sys.Zero.step {s : ℕ} (h : S.Zero s) (ρ : Row S)
    (h1 : ρ.u >>> (16 * s) = 1) : S.Zero (s + 1) := by
  obtain ⟨f, ⟨a, ha, hb, hf⟩, h0⟩ := ρ.good
  have ha' (k : ℕ) : a k < 2 ^ 16 := (hb k).trans_lt (by norm_num)
  -- the digits from `s` on
  have h2 (k j : ℕ) (hj : j < 16) (hk : s + k < S.n) :
      (a (s + k)).testBit j = (1 : ℕ).testBit (16 * k + j) := by
    rw [← h1, Nat.testBit_shiftRight, ha, testBit_pk _ ha',
      show (16 * s + (16 * k + j)) / 16 = s + k by omega,
      show (16 * s + (16 * k + j)) % 16 = j by omega, decide_eq_true hk, Bool.true_and]
  have h3 : s < S.n := by
    by_contra hs
    have h4 := congrArg (Nat.testBit · 0) h1
    simp only [Nat.testBit_shiftRight, ha, testBit_pk _ ha'] at h4
    rw [decide_eq_false (by omega)] at h4
    simp at h4
  have h4 : a s = 1 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : j < 16
    · simpa using h2 0 j hj (by omega)
    · rw [Nat.testBit_lt_two_pow ((ha' s).trans_le (Nat.pow_le_pow_right (by norm_num)
        (not_lt.1 hj))), Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
  have h5 (k : ℕ) (hk : s < k) (hn : k < S.n) : a k = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : j < 16
    · rw [show s + m + 1 = s + (m + 1) by omega, h2 (m + 1) j hj (by omega),
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega)), Nat.zero_testBit]
    · rw [Nat.testBit_lt_two_pow ((ha' _).trans_le (Nat.pow_le_pow_right (by norm_num)
        (not_lt.1 hj))), Nat.zero_testBit]
  refine ⟨h3, fun z hz k hk => ?_⟩
  obtain hk | rfl := Nat.lt_succ_iff_lt_or_eq.1 hk
  · exact h.2 z hz k hk
  have h6 := h0 z hz
  rw [← hf z, sum_eq_single_of_mem k (mem_range.2 h3) fun l hl hlk => ?_, h4] at h6
  · simpa using h6
  · obtain h7 | h7 := Nat.lt_or_gt_of_ne hlk
    · rw [h.2 z hz l h7, mul_zero]
    · rw [h5 l h7 (mem_range.1 hl), Nat.cast_zero, zero_mul]

theorem Sys.Zero.list : ∀ (l : List (Row S)) {s : ℕ}, S.Zero s → S.lead l s = true →
    S.Zero (Nat.add s l.length)
  | [], _, h, _ => h
  | ρ :: l, s, h, ht => by
    obtain ⟨h1, h2⟩ := of_rec ht
    have h3 := Sys.Zero.list l (h.step ρ (Nat.eq_of_beq_eq_true h1)) h2
    have h4 : Nat.add s (ρ :: l).length = Nat.add (s + 1) l.length :=
      (Nat.succ_add_eq_add_succ s _).symm
    rwa [h4]

/-- The new numbers of the columns below `c` are below `n`, and `C` gives the columns back. -/
def Sys.order (S : Sys) (c : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun c ih => Bool.rec false (Bool.rec false (step ih) (Nat.beq (S.col (S.pos c)) c))
      (Nat.ble (Nat.succ (S.pos c)) S.n)) c

theorem Sys.of_order : ∀ {m : ℕ}, S.order m = true → ∀ c < m, S.pos c < S.n ∧ S.col (S.pos c) = c
  | 0, _, c, hc => absurd hc (Nat.not_lt_zero c)
  | m + 1, h, c, hc => by
    obtain ⟨h1, h2⟩ := of_rec h
    obtain ⟨h3, h4⟩ := of_rec h2
    obtain hc | rfl := Nat.lt_succ_iff_lt_or_eq.1 hc
    · exact Sys.of_order h4 c hc
    · exact ⟨Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h3⟩

/-- The columns of the first `m` equations are below `n`. -/
def Sys.small (S : Sys) (m : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i ih => Bool.rec false (step ih) (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false (step ih) (Nat.ble (Nat.succ e.1) S.n)) (S.r i))) m

theorem Sys.of_small : ∀ {m : ℕ}, S.small m = true → ∀ i < m, ∀ e ∈ S.r i, e.1 < S.n
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := of_rec h
    obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · exact Sys.of_small h2 i hi
    · generalize S.r i = l at h1
      induction l with
      | nil => simp
      | cons e l ih =>
        obtain ⟨h3, h4⟩ := of_rec h1
        intro e' he
        obtain rfl | he := List.mem_cons.1 he
        · exact Nat.le_of_ble_eq_true h3
        · exact ih h4 e' he

/-- **Zero is the only solution** of the system. -/
theorem Sys.eq_zero (S : Sys) (h : S.Zero S.n) (ho : S.order S.n = true)
    (hr : S.small S.n = true) (y : ℕ → ZMod 31)
    (hy : ∀ i < S.n, rowSum y (S.r i) = 0) : ∀ c < S.n, y c = 0 := by
  intro c hc
  obtain ⟨h1, h2⟩ := S.of_order ho c hc
  have h3 := h.2 (fun s => y (S.col s)) (fun i hi => ?_) _ h1
  · rwa [h2] at h3
  · rw [← hy i hi, rowSum, rowSum]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    rw [(S.of_order ho _ (S.of_small hr i hi e he)).2]

end QED.Algebra.SparseUnit

end

end

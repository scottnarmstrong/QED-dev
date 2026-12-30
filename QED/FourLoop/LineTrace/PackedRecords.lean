/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedLanes
public import QED.FourLoop.LineTrace.PackedPolynomials
public import QED.FourLoop.LineTrace.PackedTest

/-! # Records of the packed test and what they mean

A record is a lane `l`: `value l` and `key l`. The full key of a record in a block with the head `c`
is `key l + c * 2 ^ E`. The value stands for a polynomial `pv l` in the dimension, of degree at most
6, with integer coefficients: these are the digits of 31 bits between `-2 ^ 30` and `2 ^ 30`.

A state stands for a finite sum of polynomials, each at its key: an element of `ℕ →₀ ℤ[X]`. Nothing
is taken modulo a number here. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL Reg)

/-! ### The constants -/

theorem w_eq : PackedTest.w = PackedTest.V + PackedTest.K := rfl
theorem w_pos : 0 < PackedTest.w := by decide
theorem factor_room : PackedTest.V + 66 + 1 ≤ PackedTest.w := by decide
theorem K_pos : 0 < PackedTest.K := by decide
/-- the code is a part of the key -/
theorem E_lt : PackedTest.E < PackedTest.K := by decide
/-- seven digits -/
theorem V_eq : PackedTest.V = PackedTest.bd * 7 := rfl
theorem bd_pos : 0 < PackedTest.bd := by decide
theorem bd_eq : PackedTest.bd = 31 := rfl
/-- The numbers that are added for the test of the digits. -/
theorem offs_eq : ∀ b < 30, ∀ D < 7, PackedTest.offs b D = bias PackedTest.bd b (D + 1) ∧
    PackedTest.offs b D < 2 ^ PackedTest.V := by decide +kernel
/-- The digits of the mask for this test. -/
theorem high_digit : ∀ b < 30, ∀ D < 7, ∀ j < 7, PackedTest.high b D / 2 ^ (PackedTest.bd * j) % 2 ^
    PackedTest.bd =
    if j < D + 1 then (2 ^ (30 - b) - 1) * 2 ^ (b + 1) else 2 ^ PackedTest.bd - 1 := by
      decide +kernel
theorem high_lt (b D : ℕ) : PackedTest.high b D < 2 ^ PackedTest.V := by
  refine (Nat.sub_le _ _).trans_lt ?_
  change (1 <<< PackedTest.V) - 1 < _
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.sub_lt (by positivity) one_pos

attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd
    PackedTest.offs PackedTest.high

theorem low_eq (n : ℕ) : PackedTest.low n = 2 ^ n - 1 := by
  change (1 <<< n) - 1 = _
  rw [Nat.shiftLeft_eq, one_mul]
theorem low_len (n : ℕ) : PackedTest.low (PackedTest.len n) = full PackedTest.w n := low_eq _
theorem U_eq (N : ℕ) : PackedTest.U N = ones PackedTest.w N := by
  change PackedTest.low (N * PackedTest.w) / PackedTest.low PackedTest.w = _
  rw [low_eq, low_eq]; rfl
theorem VU_eq (N : ℕ) : PackedTest.VU N = ones PackedTest.w N * (2 ^ PackedTest.V - 1) := by
  change PackedTest.U N * PackedTest.low PackedTest.V = _
  rw [U_eq, low_eq]
theorem KU_eq (N : ℕ) : PackedTest.KU N = ones PackedTest.w N *
    ((2 ^ PackedTest.K - 1) * 2 ^ PackedTest.V) := by
  change PackedTest.U N * (PackedTest.low PackedTest.K <<< PackedTest.V) = _
  rw [U_eq, low_eq, Nat.shiftLeft_eq]
/-- The pattern of a stage, by doubling. -/
theorem pat_eq (N e : ℕ) : PackedTest.pat N e = pat PackedTest.w (2 ^ Nat.log2 N) e := by
  let f (r : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) (PackedTest.U (1 <<< e))
    (fun k ih => ih + ih <<< (PackedTest.w <<< (e + 1 + k))) r
  have hf (r : ℕ) : f r = pat PackedTest.w (2 ^ (e + 1 + r)) e := by
    rw [pat_pack w_pos]
    induction r with
    | zero =>
      change PackedTest.U (1 <<< e) = _
      rw [U_eq, ones_eq w_pos, Nat.shiftLeft_eq, one_mul, pow_zero,
        show pack (PackedTest.w * 2 ^ (e + 1)) 1 (fun _ => 1) = 1 by simp [pack], one_mul]
    | succ r ih =>
      change f r + f r <<< (PackedTest.w <<< (e + 1 + r)) = _
      have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
      rw [ih, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h2, pack_double,
        pow_add 2 (e + 1) r, ← mul_assoc]
      ring
  change Bool.rec (motive := fun _ => ℕ) 0 (f (Nat.log2 N - (e + 1))) (Nat.ble (e + 1) (Nat.log2 N))
      = _
  cases h : Nat.ble (e + 1) (Nat.log2 N) with
  | false =>
    refine (pat_zero w_pos fun h' => ?_).symm
    rw [Nat.ble_eq_true_of_le h'] at h
    exact absurd h (by decide)
  | true =>
    change f _ = _
    rw [hf, Nat.add_sub_cancel' (Nat.le_of_ble_eq_true h)]
/-- The bits of the pattern. -/
theorem lane_pat' (N e i : ℕ) : digit PackedTest.w (PackedTest.pat N e) i ≤ 1 ∧
    (digit PackedTest.w (PackedTest.pat N e) i = 1 →
    i + 2 ^ e < N ∧ digit PackedTest.w (PackedTest.pat N e) (i + 2 ^ e) = 0) := by
  rw [pat_eq]
  obtain ⟨h1, h2⟩ := lane_pat w_pos (Nat.log2 N) e i
  refine ⟨h1, fun h => ⟨?_, (h2 h).2⟩⟩
  have h3 := (h2 h).1
  by_cases h0 : N = 0
  · rw [h0, Nat.log2_zero, pow_zero] at h3
    have : 0 < 2 ^ e := by positivity
    omega
  · exact h3.trans_le (Nat.log2_self_le h0)

/-! ### One record -/

abbrev lane (x i : ℕ) : ℕ := digit PackedTest.w x i
def value (l : ℕ) : ℕ := l % 2 ^ PackedTest.V
def key (l : ℕ) : ℕ := l / 2 ^ PackedTest.V

theorem value_lt (l : ℕ) : value l < 2 ^ PackedTest.V := Nat.mod_lt _ (by positivity)
theorem key_mk {k v : ℕ} (hv : v < 2 ^ PackedTest.V) : key (k * 2 ^ PackedTest.V + v) = k := by
  rw [key, add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hv, zero_add]
theorem value_mk {k v : ℕ} (hv : v < 2 ^ PackedTest.V) : value (k * 2 ^ PackedTest.V + v) = v := by
  rw [value, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
theorem key_value (l : ℕ) : key l * 2 ^ PackedTest.V + value l = l := Nat.div_add_mod' _ _
theorem key_zero : key 0 = 0 := Nat.zero_div _
theorem value_zero : value 0 = 0 := Nat.zero_mod _
theorem key_lt {l : ℕ} (h : l < 2 ^ PackedTest.w) : key l < 2 ^ PackedTest.K := by
  rw [key, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm, ← w_eq]; exact h
theorem mk_lt {k v : ℕ} (hk : k < 2 ^ PackedTest.K) (hv : v < 2 ^ PackedTest.V) : k *
    2 ^ PackedTest.V + v < 2 ^ PackedTest.w := by
  have : (k + 1) * 2 ^ PackedTest.V ≤ 2 ^ PackedTest.K * 2 ^ PackedTest.V :=
      Nat.mul_le_mul_right _ hk
  rw [← pow_add, add_comm PackedTest.K, ← w_eq, add_mul, one_mul] at this
  exact (Nat.add_lt_add_left hv _).trans_le this

/-! ### The meaning -/

/-- **The polynomial of a record.** -/
noncomputable def pv (l : ℕ) : ℤ[X] := dec PackedTest.bd 7 (value l)
theorem pv_zero : pv 0 = 0 := by rw [pv, value_zero]; exact dec_zero bd_pos
theorem pv_congr {l l' : ℕ} (h : value l = value l') : pv l = pv l' := by rw [pv, pv, h]

/-- The sum of a function over all lanes. -/
def laneSum {M : Type*} [AddCommMonoid M] (G : ℕ → M) (x : ℕ) : M := ∑ i ∈ range x, G (lane x i)

section Sums
variable {M : Type*} [AddCommMonoid M] {G : ℕ → M}

theorem lt_self (x : ℕ) : x < 2 ^ (PackedTest.w * x) :=
  (Nat.lt_two_pow_self (n := x)).trans_le (Nat.pow_le_pow_right two_pos
      (Nat.le_mul_of_pos_left _ w_pos))

/-- Any range that contains all lanes gives the sum. -/
theorem laneSum_eq (hG : G 0 = 0) {x n : ℕ} (hx : x < 2 ^ (PackedTest.w * n)) : laneSum G x =
    ∑ i ∈ range n, G (lane x i) := by
  have h (m : ℕ) (hm : x < 2 ^ (PackedTest.w * m)) : ∑ i ∈ range (max x n), G (lane x i) =
      ∑ i ∈ range m, G (lane x i) ∨
      max x n < m := by
    by_cases h : max x n < m
    · exact .inr h
    · refine .inl (sum_subset (range_mono (Nat.le_of_not_lt h)) fun i _ hi => ?_).symm
      rw [lane, (lt_iff_lanes w_pos).mp hm i (by simpa using hi), hG]
  rw [laneSum, ← (h x (lt_self x)).resolve_right (by omega), (h n hx).resolve_right (by omega)]

theorem laneSum_zero : laneSum G 0 = 0 := sum_range_zero _

/-- Two arrays one after the other. -/
theorem lane_append {x n : ℕ} (hx : x < 2 ^ (PackedTest.w * n)) (y i : ℕ) :
    lane (x + y <<< PackedTest.len n) i = if i < n then lane x i else lane y (i - n) := by
  have e (i : ℕ) : lane x i + lane (y <<< PackedTest.len n) i = if i < n then lane x i else lane y
      (i - n) := by
    rw [lane, lane, show PackedTest.len n = n * PackedTest.w from rfl, digit_shiftLeft]
    split_ifs with h1
    · rfl
    · rw [(lt_iff_lanes w_pos).mp hx i (by omega), zero_add]
  rw [lane, digit_add w_pos fun i => ?_]
  · exact e i
  · change lane _ i + lane _ i < _
    rw [e]; split_ifs <;> exact digit_lt _ _

theorem append_lt {x y m n : ℕ} (hx : x < 2 ^ (PackedTest.w * m)) (hy : y < 2 ^ (PackedTest.w * n))
    :
    x + y <<< PackedTest.len m < 2 ^ (PackedTest.w * (m + n)) := by
  refine (lt_iff_lanes w_pos).mpr fun i hi => ?_
  change lane _ i = 0
  rw [lane_append hx, ite_eq_right (by omega)]
  exact (lt_iff_lanes w_pos).mp hy _ (by omega)

theorem laneSum_append (hG : G 0 = 0) {x n : ℕ} (hx : x < 2 ^ (PackedTest.w * n)) (y : ℕ) :
    laneSum G (x + y <<< PackedTest.len n) = laneSum G x + laneSum G y := by
  rw [laneSum_eq hG (append_lt hx (lt_self y)), sum_range_add, laneSum_eq hG hx, laneSum]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [lane_append hx, ite_eq_left (mem_range.mp hi)]
  · exact sum_congr rfl fun i _ => by
      rw [lane_append hx, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- An array is cut into its first `n` lanes and the rest. -/
theorem lane_first (z n i : ℕ) : lane (PackedTest.low (PackedTest.len n) &&& z) i = if i <
    n then lane z i else 0 := by
  rw [Nat.and_comm, low_len]; exact lane_land_full z n i
theorem lane_rest (z n i : ℕ) : lane (z >>> PackedTest.len n) i = lane z (i + n) :=
    digit_shiftRight z n i
theorem first_lt (z n : ℕ) : PackedTest.low (PackedTest.len n) &&& z < 2 ^ (PackedTest.w * n) := by
  refine (lt_iff_lanes w_pos).mpr fun i hi => ?_
  change lane _ i = 0
  rw [lane_first, ite_eq_right (by omega)]
theorem first_le (z n : ℕ) : PackedTest.low (PackedTest.len n) &&& z ≤ z := Nat.and_le_right
theorem rest_le (z n : ℕ) : z >>> PackedTest.len n ≤ z := Nat.shiftRight_le _ _

theorem first_rest (z n : ℕ) : (PackedTest.low (PackedTest.len n) &&& z) +
    (z >>> PackedTest.len n) <<< PackedTest.len n = z := by
  rw [Nat.and_comm, low_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, Nat.mod_add_div']

theorem laneSum_cut (hG : G 0 = 0) (z n : ℕ) :
    laneSum G z = laneSum G (PackedTest.low (PackedTest.len n) &&& z) +
        laneSum G (z >>> PackedTest.len n) := by
  conv_lhs => rw [← first_rest z n]
  exact laneSum_append hG (first_lt z n) _

/-- The network. -/
theorem laneSum_same (hG : G 0 = 0) {m x y : ℕ} (h : SameLanes PackedTest.w m x y)
    (hx : x < 2 ^ (PackedTest.w * m)) :
    laneSum G y = laneSum G x := by
  rw [laneSum_eq hG hx, laneSum_eq hG (h.lt w_pos hx)]
  exact h.sum G

end Sums

/-- A record at its key; `a` is what is added to the key. -/
noncomputable def rec1 (a l : ℕ) : ℕ →₀ ℤ[X] := .single (key l + a) (pv l)
theorem rec1_zero (a : ℕ) : rec1 a 0 = 0 := by rw [rec1, pv_zero, Finsupp.single_zero]
/-- **The sum of the records of an array.** -/
noncomputable def arr (a x : ℕ) : ℕ →₀ ℤ[X] := laneSum (rec1 a) x

/-- **A property of the full keys** of all records with a value. -/
def Keys (P : ℕ → Prop) (a x : ℕ) : Prop := ∀ i, value (lane x i) ≠ 0 → P (key (lane x i) + a)

theorem Keys.first {P : ℕ → Prop} {a z : ℕ} (h : Keys P a z) (n : ℕ) : Keys P a
    (PackedTest.low (PackedTest.len n) &&& z) := by
  intro i hi
  rw [lane_first] at hi ⊢
  split_ifs at hi ⊢
  · exact h i hi
  · exact absurd value_zero hi
theorem Keys.rest {P : ℕ → Prop} {a z : ℕ} (h : Keys P a z) (n : ℕ) : Keys P a
    (z >>> PackedTest.len n) := by
  intro i hi
  rw [lane_rest] at hi ⊢
  exact h _ hi

/-- **The size of the digits**: coefficients at most `B` in absolute value, degree at most `d`. -/
def Dig (B d x : ℕ) : Prop := ∀ i, Bdd B d (pv (lane x i))

theorem Dig.first {B d z : ℕ} (h : Dig B d z) (n : ℕ) : Dig B d
    (PackedTest.low (PackedTest.len n) &&& z) := by
  intro i
  rw [lane_first]
  split_ifs
  · exact h i
  · rw [pv_zero]; exact bdd_zero _ _
theorem Dig.rest {B d z : ℕ} (h : Dig B d z) (n : ℕ) : Dig B d (z >>> PackedTest.len n) := by
  intro i
  rw [lane_rest]
  exact h _

/-! ### Blocks -/

/-- What every step guarantees for a block: its lanes fit, and no lane has a bit of the head. -/
structure Fits (c n x : ℕ) : Prop where
  lt : x < 2 ^ (PackedTest.w * n)
  head : ∀ i, key (lane x i) &&& (c * 2 ^ PackedTest.E) = 0

/-- The blocks of a state. -/
def StFits : Blk → Prop
  | .nil => True
  | .cons c n x tl => Fits c n x ∧ StFits tl
def StKeys (P : ℕ → Prop) : Blk → Prop
  | .nil => True
  | .cons c _ x tl => Keys P (c * 2 ^ PackedTest.E) x ∧ StKeys P tl
/-- All that a step guarantees for a block: also that its lanes are below `N`, and the size of the
digits. -/
structure Ok (N B d c n x : ℕ) : Prop extends Fits c n x where
  inN : x < 2 ^ (PackedTest.w * N)
  dig : Dig B d x
def StOk (N B d : ℕ) : Blk → Prop
  | .nil => True
  | .cons c n x tl => Ok N B d c n x ∧ StOk N B d tl
theorem StOk.fits {N B d : ℕ} : ∀ {b : Blk}, StOk N B d b → StFits b
  | .nil, _ => trivial
  | .cons .., h => ⟨h.1.toFits, h.2.fits⟩
/-- **What a state stands for.** -/
noncomputable def st : Blk → ℕ →₀ ℤ[X]
  | .nil => 0
  | .cons c _ x tl => arr (c * 2 ^ PackedTest.E) x + st tl

/-- The array of a step: a list of blocks whose heads are not used. -/
def ArTotal : Blk → ℕ
  | .nil => 0
  | .cons _ n _ tl => n + ArTotal tl
def ArFits : Blk → Prop
  | .nil => True
  | .cons _ n x tl => x < 2 ^ (PackedTest.w * n) ∧ ArFits tl
/-- A property of all lanes. -/
def ArAll (Q : ℕ → Prop) : Blk → Prop
  | .nil => True
  | .cons _ _ x tl => (∀ i, Q (lane x i)) ∧ ArAll Q tl
/-- **What the array stands for.** -/
noncomputable def ar : Blk → ℕ →₀ ℤ[X]
  | .nil => 0
  | .cons _ _ x tl => arr 0 x + ar tl
/-- The property of a lane that its full key satisfies `P`, if it has a value. -/
def KeyOk (P : ℕ → Prop) (l : ℕ) : Prop := value l ≠ 0 → P (key l)
/-- The property of a lane that its digits are small. -/
def DigOk (B d l : ℕ) : Prop := Bdd B d (pv l)
theorem keyOk_zero (P : ℕ → Prop) : KeyOk P 0 := fun h => absurd value_zero h
theorem digOk_zero (B d : ℕ) : DigOk B d 0 := by rw [DigOk, pv_zero]; exact bdd_zero _ _

end QED.FourLoop.LineTrace.PackedSound

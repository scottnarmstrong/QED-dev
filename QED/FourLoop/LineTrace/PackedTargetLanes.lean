/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedTarget
public import QED.FourLoop.LineTrace.PackedRows
public import QED.FourLoop.LineTrace.PackedFactors

/-! # The lanes of the stored rows: `rowLanes` is a packing of one number for each row -/

@[expose] public section

open Finset QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof
namespace QED.FourLoop.LineTrace.PackedSound
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd

/-! ### Packings -/
theorem land_pack {W N : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < N, f i < 2 ^ W) (hg : ∀ i < N, g i < 2 ^ W) :
    pack W N f &&& pack W N g = pack W N fun i => f i &&& g i := by
  have h1 : pack W N f &&& pack W N g < 2 ^ (W * N) := lt_of_le_of_lt Nat.and_le_left
      (pack_lt W N f hf)
  rw [← pack_unique W N _ h1]
  refine pack_congr W N fun i hi => ?_
  rw [digit_land, digit_pack W N f hf, digit_pack W N g hg, ite_eq_left hi, ite_eq_left hi]
theorem pack_sub {W N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, g i ≤ f i) : pack W N f - pack W N g =
    pack W N fun i => f i - g i := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [← pack_add]
  exact pack_congr W N fun i hi => (Nat.sub_add_cancel (h i hi)).symm
theorem pack_sum {W N : ℕ} (n : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ j ∈ range n, pack W N (f j) = pack W N fun i => ∑ j ∈ range n, f j i := by
  simp only [pack, sum_mul]; exact sum_comm
theorem pack_two (W m : ℕ) (f : ℕ → ℕ) :
    pack (W * 2) m (fun j => f (2 * j) + f (2 * j + 1) * 2 ^ W) = pack W (2 * m) f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 +
        1 by ring, pack, sum_range_succ, ← pack, ih, pack, pack, sum_range_succ, sum_range_succ,
      add_mul, add_assoc, mul_assoc (f (2 * m + 1)), ← pow_add, show W * 2 * m = W *
          (2 * m) by ring,
      show W + W * (2 * m) = W * (2 * m + 1) by ring]

theorem low_eq' (n : ℕ) : PackedTest.low n = 2 ^ n - 1 := low_eq n
theorem U_pack (N : ℕ) : PackedTest.U N = pack PackedTest.w N fun _ => 1 := by
  rw [U_eq, ones_eq w_pos]
theorem U_mul (N c : ℕ) : PackedTest.U N * c = pack PackedTest.w N fun _ => c := by
  rw [U_pack, ← pack_mul]; exact pack_congr _ _ fun _ _ => one_mul c

/-! ### Spreading -/
theorem rept_eq (a g k : ℕ) : PackedTest.rept a g k = pack g (2 ^ k) fun _ => a := by
  induction k with
  | zero => change a = _; simp [pack]
  | succ k ih =>
    change PackedTest.rept a g k + PackedTest.rept a g k <<< (g <<< k) = _
    rw [ih, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ, mul_two, pack, pack, sum_range_add,
        sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [mul_add, pow_add]; ring

theorem isDown_nil {e : ℕ} (h : PackedTest.isDown .nil e = true) : e = 0 := Nat.beq_eq.mp h
theorem isDown_cons {a e : ℕ} {tl : PackedTest.NL} (h : PackedTest.isDown (.cons a tl) e = true) : e
    = a + 1 ∧ PackedTest.isDown tl a = true := by
  obtain ⟨h1, h2⟩ := cif_true h
  exact ⟨Nat.beq_eq.mp h1, h2⟩

theorem digit_halves (V X j : ℕ) : digit (V * 2) X j % 2 ^ V = digit V X (2 * j) ∧
    digit (V * 2) X j / 2 ^ V % 2 ^ V = digit V X (2 * j + 1) := by
  have h : 2 ^ (V * 2) = 2 ^ V * 2 ^ V := by rw [mul_two, pow_add]
  constructor
  · rw [digit, h, Nat.mod_mul_right_mod, digit, mul_assoc]
  · rw [digit, h, Nat.mod_mul_right_div_self, Nat.mod_mod, digit, Nat.div_div_eq_div_mul, ← pow_add,
      show V * 2 * j + V = V * (2 * j + 1) by ring]

theorem wide_step {w0 : ℕ} (h0 : w0 ≤ PackedTest.w) (a m X : ℕ) :
    let x := pack (PackedTest.w * 2 ^ (a + 1)) m (digit (w0 * 2 ^ (a + 1)) X)
    let y := x &&& pack (PackedTest.w * 2 ^ (a + 1)) m fun _ => (2 ^ (w0 * 2 ^ a) - 1) *
        2 ^ (w0 * 2 ^ a)
    x - y + y * 2 ^ ((PackedTest.w - w0) * 2 ^ a) = pack (PackedTest.w * 2 ^ a) (2 * m)
        (digit (w0 * 2 ^ a) X) := by
  intro x y
  set V := w0 * 2 ^ a with hV
  set W := PackedTest.w * 2 ^ a with hW
  have hVW : V ≤ W := Nat.mul_le_mul_right _ h0
  have e1 : w0 * 2 ^ (a + 1) = V * 2 := by rw [hV, pow_succ, mul_assoc]
  have e2 : PackedTest.w * 2 ^ (a + 1) = W * 2 := by rw [hW, pow_succ, mul_assoc]
  have e3 : V + (PackedTest.w - w0) * 2 ^ a = W := by rw [hV, hW, ← add_mul, Nat.add_sub_cancel' h0]
  have hB (j : ℕ) : digit (V * 2) X j = digit V X (2 * j) + digit V X (2 * j + 1) * 2 ^ V := by
    obtain ⟨h1, h2⟩ := digit_halves V X j
    have h3 : digit (V * 2) X j / 2 ^ V < 2 ^ V := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← mul_two]
      exact Nat.mod_lt _ (by positivity)
    rw [Nat.mod_eq_of_lt h3] at h2
    rw [← h1, ← h2, Nat.mod_add_div']
  have hd (i : ℕ) : digit V X i < 2 ^ V := Nat.mod_lt _ (by positivity)
  have hx : x = pack (W * 2) m fun j => digit V X (2 * j) + digit V X (2 * j + 1) * 2 ^ V := by
    change pack _ m _ = _
    rw [e1, e2]; exact pack_congr _ _ fun j _ => hB j
  have hle : 2 ^ (V * 2) ≤ 2 ^ (W * 2) := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hVW)
  have hy : y = pack (W * 2) m fun j => digit V X (2 * j + 1) * 2 ^ V := by
    change x &&& _ = _
    rw [hx, e2, land_pack]
    · refine pack_congr _ _ fun j _ => ?_
      rw [and_shift, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (hd _), zero_add,
          Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (hd _)]
    · intro j _
      rw [← hB]; exact (Nat.mod_lt _ (by positivity)).trans_le hle
    · intro j _
      refine lt_of_lt_of_le ?_ hle
      rw [mul_two, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) one_pos) (by positivity)
  rw [hy, hx, pack_sub fun j _ => Nat.le_add_left _ _, ← pack_mul, ← pack_add, ← pack_two]
  refine pack_congr _ _ fun j _ => ?_
  rw [Nat.add_sub_cancel, mul_assoc, ← pow_add, e3]

theorem wide_spec {w0 p : ℕ} (h0 : w0 ≤ PackedTest.w) (X : ℕ) (k : ℕ → ℕ) {es : PackedTest.NL} :
    ∀ {e : ℕ}, PackedTest.isDown es e = true → e ≤ p →
    PackedTest.wide w0 p es (pack (PackedTest.w * 2 ^ e) (2 ^ (p - e)) (digit (w0 * 2 ^ e) X)) k =
        k (pack PackedTest.w (2 ^ p) (digit w0 X)) := by
  induction es with
  | nil =>
    intro e h _
    rw [isDown_nil h, pow_zero, mul_one, mul_one, Nat.sub_zero]; rfl
  | cons a tl ih =>
    intro e h he
    obtain ⟨rfl, h2⟩ := isDown_cons h
    rw [← ih h2 (Nat.le_of_succ_le he)]
    change PackedTest.wide w0 p tl (_ - (_ &&& PackedTest.rept (PackedTest.low (w0 <<< a) <<<
        (w0 <<< a)) (PackedTest.w <<< (a + 1)) (p - (a + 1))) +
      (_ &&& PackedTest.rept (PackedTest.low (w0 <<< a) <<< (w0 <<< a)) (PackedTest.w <<< (a + 1))
          (p - (a + 1))) <<< ((PackedTest.w - w0) <<< a)) k = _
    rw [rept_eq, low_eq', Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        Nat.shiftLeft_eq, wide_step h0,
      show p - a = (p - (a + 1)) + 1 by omega, pow_succ, mul_comm 2]

/-- **Spreading gives each number of `w0` bits its lane.** -/
theorem wide_eq {w0 p : ℕ} (h0 : w0 ≤ PackedTest.w) {X : ℕ} (hX : X < 2 ^ (w0 * 2 ^ p)) (k : ℕ → ℕ)
    {es : PackedTest.NL} (h : PackedTest.isDown es p = true) :
    PackedTest.wide w0 p es X k = k (pack PackedTest.w (2 ^ p) (digit w0 X)) := by
  rw [← wide_spec h0 X k h le_rfl, Nat.sub_self, pow_zero, pack, sum_range_one, mul_zero, pow_zero,
      mul_one, digit, mul_zero,
    pow_zero, Nat.div_one, Nat.mod_eq_of_lt hX]

/-! ### Joining -/
/-- The numbers of a list one after the other. -/
def packL (s : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x a => x + a * 2 ^ s) 0
theorem packL_pairs (s : ℕ) (l : List ℕ) : (packL (2 * s) (PackedTest.pairs s l false 0) =
    packL s l) ∧
    ∀ y, packL (2 * s) (PackedTest.pairs s l true y) = y + packL s l * 2 ^ s := by
  induction l with
  | nil => exact ⟨rfl, fun y => by change y + 0 * _ = y + 0 * _; rw [zero_mul, zero_mul]⟩
  | cons x l ih =>
    refine ⟨ih.2 x, fun y => ?_⟩
    change (y + x <<< s) + packL (2 * s) (PackedTest.pairs s l false 0) * 2 ^ (2 * s) = y +
        (x + packL s l * 2 ^ s) * 2 ^ s
    rw [ih.1, Nat.shiftLeft_eq, two_mul, pow_add]; ring
theorem pairs_length (s : ℕ) (l : List ℕ) : ((PackedTest.pairs s l false 0).length ≤
    (l.length + 1) / 2) ∧
    ∀ y, (PackedTest.pairs s l true y).length ≤ (l.length + 2) / 2 := by
  induction l with
  | nil => exact ⟨Nat.zero_le _, fun y => le_rfl⟩
  | cons x l ih =>
    refine ⟨ih.2 x, fun y => ?_⟩
    change (PackedTest.pairs s l false 0).length + 1 ≤ (l.length + 1 + 2) / 2
    have := ih.1
    omega
/-- `joined` with any number of rounds. -/
noncomputable def joinedN (n : ℕ) (l : List ℕ) (s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ ih l s =>
    List.rec (motive := fun _ => ℕ) 0 (fun x tl _ => List.rec (motive := fun _ => ℕ) x
      (fun _ _ _ => ih (PackedTest.pairs s l false 0) (2 * s)) tl) l) n l s
theorem joinedN_eq (n : ℕ) : ∀ (l : List ℕ) (s : ℕ), l.length ≤ 2 ^ n → joinedN (n + 1) l s =
    packL s l := by
  induction n with
  | zero =>
    intro l s h
    match l, h with
    | [], _ => rfl
    | [x], _ => change x = x + 0 * _; rw [zero_mul, add_zero]
  | succ n ih =>
    intro l s h
    match l, h with
    | [], _ => rfl
    | [x], _ => change x = x + 0 * _; rw [zero_mul, add_zero]
    | x :: y :: l, h =>
      change joinedN (n + 1) (PackedTest.pairs s (x :: y :: l) false 0) (2 * s) = _
      rw [ih _ _ ((pairs_length s _).1.trans (by rw [pow_succ] at h; omega)), (packL_pairs s _).1]
theorem joined_eq {l : List ℕ} (h : l.length ≤ 2 ^ 23) (s : ℕ) : PackedTest.joined l s =
    packL s l := joinedN_eq 23 l s h
end QED.FourLoop.LineTrace.PackedSound

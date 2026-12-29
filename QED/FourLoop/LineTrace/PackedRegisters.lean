/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedFactors

/-! # Registers: the first ones, the last ones, and the change from one part of a program to the
next

* `good_spec`: the test of a first register;
* `Env.at`: the register `i` with its claims; `get_spec`, `ends_spec`: what the tests of a register
  say;
* `EnvOk.change`: the registers at the end of a part are right for the next part, which can have
  another `N`. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL Reg KB Env)
attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd
    PackedTest.offs PackedTest.high

/-- **The test of a first register.** -/
theorem good_spec {N b D : ℕ} {t : Blk} (h : PackedTest.good N b D t = true) : b < 30 ∧ D < 7 ∧
    StOk N (2 ^ b) D t := by
  have hb : b < 30 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (cif_true h).1)
  have hD : D < 7 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (cif_true (cif_true h).2).1)
  refine ⟨hb, hD, ?_⟩
  replace h := (cif_true (cif_true h).2).2
  induction t with
  | nil => trivial
  | cons c n x tl ih =>
    obtain ⟨h1, h⟩ := cif_true h
    obtain ⟨h2, h⟩ := cif_true h
    obtain ⟨h3, h⟩ := cif_true h
    have hn := Nat.le_of_ble_eq_true h1
    have hc : c < 2 ^ 35 := by
      have h4 := (cif_true (cif_true h2).2).1
      rw [Nat.beq_eq] at h4
      change c >>> 35 = 0 at h4
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h4
      exact h4.resolve_left (by norm_num)
    have hR := (ready_spec hc hn h2).2
    refine ⟨⟨⟨hR.lt, hR.free⟩, hR.lt.trans_le (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ hn)), fun i => ?_⟩,
      ih h⟩
    by_cases hi : i < N
    · have hV : 2 ^ PackedTest.V + 2 ^ PackedTest.V ≤ 2 ^ PackedTest.w := by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right two_pos (by have := factor_room; omega)
      have ho := (offs_eq b hb D hD).2
      have hh := high_lt b D
      have hu {C : ℕ} (hC : C < 2 ^ PackedTest.w) (j : ℕ) : lane (PackedTest.U N * C) j = if j <
          N then C else 0 := by
        rw [U_eq, lane, lane_ones_mul w_pos hC]
      rw [Nat.beq_eq] at h3
      change ((x &&& PackedTest.VU N) + PackedTest.U N * PackedTest.offs b D) &&&
          (PackedTest.U N * PackedTest.high b D) = 0 at h3
      have h5 := congrArg (fun z => lane z i) h3
      change lane (_ &&& _) i = lane 0 i at h5
      rw [lane, lane, digit_land, digit_zero, digit_add w_pos fun j => ?_] at h5
      · change (lane _ i + lane _ i) &&& lane _ i = 0 at h5
        rw [lane_vals, hu (by omega), hu (by omega), ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
            at h5
        obtain ⟨f, h6, h7⟩ := small_value hb hD h5
        have h8 : pv (lane x i) = f := by
          refine h6.dec_eq bd_pos (h7.mono le_rfl (show D ≤ 6 by omega)) ?_
          rw [bd_eq]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        rw [h8]; exact h7
      · change lane _ j + lane _ j < _
        rw [lane_vals, hu (by omega)]
        have := value_lt (lane x j)
        split_ifs <;> omega
    · rw [lane, (lt_iff_lanes w_pos).mp hR.lt i (by omega), pv_zero]
      exact bdd_zero _ _

/-! ### Registers -/

/-- The register `i`, counted from the last one, has the claims `b`, `D` and the blocks `t`. -/
def At : Env → ℕ → ℕ → ℕ → Blk → Prop
  | .nil, _, _, _, _ => False
  | .cons b D t _, 0, b', D', t' => b = b' ∧ D = D' ∧ t = t'
  | .cons _ _ _ r, i + 1, b', D', t' => At r i b' D' t'

theorem get_spec {r : Env} {i : ℕ} {k : ℕ → ℕ → Blk → Bool} (h : r.get i k = true) :
    ∃ b D t, At r i b D t ∧ k b D t = true := by
  induction r generalizing i with
  | nil => exact absurd h Bool.false_ne_true
  | cons b D t r ih =>
    cases i with
    | zero => exact ⟨b, D, t, ⟨rfl, rfl, rfl⟩, h⟩
    | succ i => exact ih h

theorem same_spec {a b : Blk} (h : PackedTest.same a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons c n x tl => exact absurd h Bool.false_ne_true
  | cons c n x tl ih => cases b with
    | nil => exact absurd h Bool.false_ne_true
    | cons c' n' x' tl' =>
      obtain ⟨h1, h⟩ := cif_true h
      obtain ⟨h2, h⟩ := cif_true h
      obtain ⟨h3, h⟩ := cif_true h
      rw [Nat.beq_eq] at h1 h2 h3
      rw [h1, h2, h3, ih h]

/-- **The test at the end**: the register is this one, with these claims. -/
theorem ends_spec {r : Env} {i b D : ℕ} {t : Blk} (h : PackedTest.ends r i b D t = true) : At r i b
    D t := by
  obtain ⟨b', D', t', h1, h⟩ := get_spec h
  obtain ⟨h2, h⟩ := cif_true h
  obtain ⟨h3, h⟩ := cif_true h
  rw [Nat.beq_eq] at h2 h3
  rw [h2, h3, ← same_spec h]
  exact h1

/-- All registers are in order. -/
def EnvOk (N : ℕ) : Env → Prop
  | .nil => True
  | .cons b D t r => (b < 30 ∧ D < 7 ∧ StOk N (2 ^ b) D t) ∧ EnvOk N r

theorem EnvOk.at {N : ℕ} {r : Env} (h : EnvOk N r) {i b D : ℕ} {t : Blk} (h' : At r i b D t) :
    b < 30 ∧ D < 7 ∧ StOk N (2 ^ b) D t := by
  induction r generalizing i with
  | nil => exact absurd h' id
  | cons b1 D1 t1 r ih =>
    cases i with
    | zero => obtain ⟨rfl, rfl, rfl⟩ := h'; exact h.1
    | succ i => exact ih h.2 h'

/-- No block has more than `N` lanes. -/
def Small (N : ℕ) : Blk → Prop
  | .nil => True
  | .cons _ n _ tl => n ≤ N ∧ Small N tl
theorem small_spec {N : ℕ} {e : Env} (h : PackedTest.small N e = true) {i b D : ℕ} {t : Blk}
    (h' : At e i b D t) : Small N t := by
  induction e generalizing i with
  | nil => exact absurd h' id
  | cons b1 D1 t1 r ih =>
    have h1 : Small N t1 ∧ PackedTest.small N r = true := by
      clear h' ih
      induction t1 with
      | nil => exact ⟨trivial, h⟩
      | cons c n x tl ih =>
        obtain ⟨h1, h⟩ := cif_true h
        obtain ⟨h2, h3⟩ := ih h
        exact ⟨⟨Nat.le_of_ble_eq_true h1, h2⟩, h3⟩
    cases i with
    | zero => obtain ⟨rfl, rfl, rfl⟩ := h'; exact h1.1
    | succ i => exact ih h1.2 h'

/-- **From one part to the next**, which can have another `N`. -/
theorem StOk.change {N N' B d : ℕ} : ∀ {t : Blk}, StOk N B d t → Small N' t → StOk N' B d t
  | .nil, _, _ => trivial
  | .cons .., h, h' => ⟨⟨h.1.toFits,
        h.1.lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ h'.1)), h.1.dig⟩,
      h.2.change h'.2⟩

theorem envOk_of_at {N : ℕ} {e : Env} (h : ∀ i b D t, At e i b D t → b < 30 ∧ D < 7 ∧
    StOk N (2 ^ b) D t) : EnvOk N e := by
  induction e with
  | nil => trivial
  | cons b D t r ih => exact ⟨h 0 b D t ⟨rfl, rfl, rfl⟩, ih fun i => h (i + 1)⟩

/-- The results of a run. -/
def EndsAt (r : Env) : PackedTest.End → Prop
  | .last i b D t => At r i b D t
  | .cons i b D t tl => At r i b D t ∧ EndsAt r tl

/-- **The test of a part.** The run itself is a test in continuation style; `run_spec` says what it
does. -/
theorem test_spec {N : ℕ} {l : PackedTest.Prog} {e : Env} {z : PackedTest.End}
    (h : PackedTest.test N l e z = true) :
    (∀ i b D t, At e i b D t → Small N t) ∧ ∃ k : Env → Bool, PackedTest.run N l e k = true ∧ ∀ r,
        k r = true → EndsAt r z := by
  obtain ⟨h1, h2⟩ := cif_true h
  refine ⟨fun i b D t => small_spec h1, _, h2, fun r hr => ?_⟩
  clear h h2
  induction z with
  | last i b D t => exact ends_spec hr
  | cons i b D t tl ih =>
    obtain ⟨h3, h4⟩ := cif_true hr
    exact ⟨ends_spec h3, ih h4⟩

end QED.FourLoop.LineTrace.PackedSound

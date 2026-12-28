/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedGroup

/-!
# The rows of the matrix of a solution at a point

The coefficients of a relation at an integer `x`, modulo a number `p`, for its open columns. The
value of a packed polynomial at `x` is one remainder: its digits have the width `W`, and modulo
`2 ^ W - x` the number `2 ^ W` is `x`.

* `lowDigs_mod`: the value of the digits at `x`;
* `GroupData.rowOk`: the test that a list has the open columns of a relation with their
  coefficients at `x` modulo `p`;
* `GroupData.rowOk_sound`: **the sum of the row** for all values of the open columns.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Finset
open QED.Algebra.RowCert (Box T64)
open QED.Algebra.RowCert.ByLabel (slot)
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

/-- The value of a polynomial with `D` coefficients `1` at `x`. -/
def onesAt (x D : ℕ) : ℕ := Nat.rec 0 (fun _ ih => Nat.succ (Nat.mul x ih)) D

theorem onesAt_eq (x : ℕ) : ∀ D, onesAt x D = ∑ i ∈ range D, x ^ i
  | 0 => rfl
  | D + 1 => by
    change x * onesAt x D + 1 = _
    rw [onesAt_eq x D, sum_range_succ', mul_sum, pow_zero]
    exact congrArg (· + 1) (sum_congr rfl fun i _ => (pow_succ' x i).symm)

/-- The test that the values at `x` of polynomials with `D` coefficients below `2 ^ (c + 1)` are
smaller than `2 ^ W - x`. -/
def pointOk (P : Box) (c x : ℕ) : Bool :=
  and (Nat.ble x (Nat.pow 2 P.W)) (Nat.ble (Nat.succ (Nat.mul (Nat.pow 2 (Nat.succ c))
    (onesAt x P.D))) (Nat.sub (Nat.pow 2 P.W) x))

theorem lowDigs_mod {P : Box} {t c g x : ℕ} (hP : boxOk P t c = true) (hx : pointOk P c x = true)
    (h : lowOk P t c g = true) : lowDigs P t c g % (2 ^ P.W - x) =
      ∑ i ∈ range P.D, slot P.W (lowDigs P t c g) i * x ^ i := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hx
  have h1 : x ≤ 2 ^ P.W := Nat.le_of_ble_eq_true h1
  have h2 : 2 ^ (c + 1) * onesAt x P.D < 2 ^ P.W - x := Nat.le_of_ble_eq_true h2
  have h3 := (coefL_eq hP h).2
  simp only [boxOk, Bool.and_eq_true] at hP
  have h4 : c + 2 ≤ P.H := Nat.le_of_ble_eq_true hP.1
  have h5 : P.H ≤ P.W := Nat.le_of_ble_eq_true hP.2.1
  have h6 := (digsOk_spec (by omega : c + 1 ≤ P.W) ((Bool.and_eq_true _ _).mp h).1).2
  have h7 : 2 ^ P.W ≡ x [MOD 2 ^ P.W - x] := ((Nat.modEq_iff_dvd' h1).2 dvd_rfl).symm
  have h8 : lowDigs P t c g ≡ ∑ i ∈ range P.D, slot P.W (lowDigs P t c g) i * x ^ i
      [MOD 2 ^ P.W - x] := by
    conv_lhs => rw [← h6]
    generalize P.D = D
    induction D with
    | zero => rfl
    | succ D ih =>
      rw [sum_range_succ, sum_range_succ]
      exact ih.add ((h7.pow D).mul_left _)
  refine Nat.mod_eq_of_modEq h8 (lt_of_le_of_lt ?_ h2)
  rw [onesAt_eq, mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h3 i).le

/-- The value of a packed polynomial at `x` modulo `p`. -/
def pointVal (P : Box) (t c x p g : ℕ) : ℕ :=
  Nat.mod (Nat.add (Nat.mod (lowDigs P t c g) (Nat.sub (Nat.pow 2 P.W) x))
    (Nat.mul (Nat.pred p) (Nat.mul (Nat.pow 2 c) (onesAt x P.D)))) p

theorem pointVal_eq {P : Box} {t c g x p : ℕ} (hP : boxOk P t c = true)
    (hx : pointOk P c x = true) (h : lowOk P t c g = true) (hp : 0 < p) :
    (pointVal P t c x p g : ZMod p) = ((evZ (x : ℤ) (coefL P g t) : ℤ) : ZMod p) := by
  have h1 : pointVal P t c x p g = (lowDigs P t c g % (2 ^ P.W - x) +
    (p - 1) * (2 ^ c * onesAt x P.D)) % p := rfl
  rw [h1, ZMod.natCast_mod, lowDigs_mod hP hx h, (coefL_eq hP h).1, evZ_map_range, onesAt_eq]
  push_cast [Nat.cast_sub hp]
  rw [ZMod.natCast_self, zero_sub, neg_one_mul, ← sub_eq_add_neg, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

namespace GroupData

/-- **The test of a row of the matrix**: the list `l` has the open columns of the relation, in the
same order, with the values of their coefficients at `x` modulo `p`. -/
def rowOk (S : GroupData) (x p c : ℕ) (γ : ℕ → ℕ) (r : PackedRel) (l : List (ℕ × ℕ)) : Bool :=
  and (and (boxOk r.P r.t c) (pointOk r.P c x))
    (List.rec (motive := fun _ => List (ℕ × ℕ) → Bool) (fun l => l.isEmpty)
      (fun b _ ih l => bif Nat.ble S.N (γ b.1) then
          List.rec (motive := fun _ => Bool) false (fun e l _ =>
            and (and (Nat.beq (Nat.add S.N e.1) (γ b.1)) (Nat.ble (Nat.succ e.1) S.m))
              (and (and (lowOk r.P r.t c b.2) (Nat.beq (pointVal r.P r.t c x p b.2) e.2))
                (ih l))) l
        else ih l) r.v l)

/-- **The sum of a row that passes the test**, for all values `y` of the open columns. -/
theorem rowOk_sound {S : GroupData} {x p c : ℕ} {γ : ℕ → ℕ} {r : PackedRel} {l : List (ℕ × ℕ)}
    (hp : 0 < p) (h : S.rowOk x p c γ r l = true) (f : ℕ → Form) (B : ℕ) (b : ℕ → ℕ)
    (y : ℕ → ZMod p) : (l.map fun e => (e.2 : ZMod p) * y e.1).sum =
      (r.form γ).sum (fun l => ((evZ (x : ℤ) l : ℤ) : ZMod p)) fun c =>
        if (S.solution f B b).pos c < S.m then y ((S.solution f B b).pos c) else 0 := by
  simp only [rowOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 (c : ℕ) : (S.solution f B b).pos c = bif Nat.ble S.N c then c - S.N else S.m := rfl
  rw [PackedRel.form]
  generalize r.v = v at h3 ⊢
  induction v generalizing l with
  | nil =>
    cases l with
    | nil => simp [Form.sum]
    | cons e l => exact absurd h3 Bool.false_ne_true
  | cons a v ih =>
    rw [Form.sum, List.map_cons, List.map_cons, List.sum_cons]
    dsimp only at h3
    cases hN : Nat.ble S.N (γ a.1) with
    | false =>
      rw [hN] at h3
      have h5 := ih h3
      rw [Form.sum] at h5
      rw [h5, h4, hN]
      simp
    | true =>
      rw [hN] at h3
      cases l with
      | nil => exact absurd h3 Bool.false_ne_true
      | cons e l =>
        simp only [Bool.cond_true, Bool.and_eq_true] at h3
        obtain ⟨⟨h5, h6⟩, ⟨h7, h8⟩, h9⟩ := h3
        have h5 : S.N + e.1 = γ a.1 := Nat.eq_of_beq_eq_true h5
        have h6 : e.1 < S.m := Nat.le_of_ble_eq_true h6
        have h10 := ih h9
        rw [Form.sum] at h10
        have h11 : (S.solution f B b).pos (γ a.1) = e.1 := by
          rw [h4, hN, ← h5, Bool.cond_true, Nat.add_sub_cancel_left]
        rw [List.map_cons, List.sum_cons, h10, h11, ite_eq_left h6, ← pointVal_eq h1 h2 h7 hp,
          Nat.eq_of_beq_eq_true h8]

end GroupData

end

end QED.FourLoop.LoopB.Passage

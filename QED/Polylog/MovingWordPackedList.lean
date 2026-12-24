/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedFamily

/-!
# Packed sums as ordinary sums

`Sum.toInput` writes a packed sum of products of several moving words as `MwordTable.Input`;
`Sum.eval_toInput` is the value in this form. For one word per term and the lists of `WB2` see
`pack_eq` in `QED/ThreeLoopE/SetEI1BPack.lean`.
-/

@[expose] public section

namespace QED.Polylog

open Set MwordPacked WordSeries MwordSum MwordTable

namespace MwordPacked

/-- The moving words of a packed product. -/
noncomputable def wordsOf (W : Table) : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | f + 1, p => bif Nat.beq p 0 then [] else dec 5 (W.code (p % 4096)) :: wordsOf W f (p / 4096)

/-- The word in the current variable. -/
def yOf : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, y => bif Nat.beq y 0 then [] else (y % 64 - 1) :: yOf f (y / 64)

/-- A packed sum of products in the format of the library. -/
noncomputable def Sum.toInput (W : Table) : Sum → MwordTable.Input
  | .nil => []
  | .cons key a b t => ([Int.subNatNat a b], wordsOf W 5 (key / 16777216),
      yOf 4 (key % 16777216)) :: Sum.toInput W t

/-- At most five moving words in every product. -/
def Sum.keysOk : Sum → Bool
  | .nil => true
  | .cons key _ _ t => cond (Nat.ble (Nat.succ key) (16777216 * 4096 ^ 5)) (Sum.keysOk t) false

variable {W : Table} {s : ℝ}

theorem yOf_eq (f y : ℕ) (hy : y < 64 ^ f) : yOf f y = (keyWord y).map Nat.pred := by
  induction f generalizing y with
  | zero => obtain rfl : y = 0 := by simpa using hy
            simp [yOf, keyWord]
  | succ f ih =>
    rw [yOf]
    cases h : Nat.beq y 0 with
    | true => rw [Nat.eq_of_beq_eq_true h]; simp [keyWord]
    | false =>
      have h1 : 0 < y := Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false h)
      rw [Bool.cond_false, ih _ (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hy)),
        keyWord, keyWord, Nat.digits_def' (by norm_num) h1]
      rfl

theorem wordsOf_prod (H : List ℕ → ℝ) (h0 : H [] = 1) (f p : ℕ) (hp : p < 4096 ^ f) :
    ((wordsOf W f p).map H).prod = digitProd (fun id => H (dec 5 (W.code id))) p := by
  have hz : (fun id => H (dec 5 (W.code id))) 0 = 1 := by
    simp only [Table.code, Table.get_zero]; simpa [dec] using h0
  induction f generalizing p with
  | zero => obtain rfl : p = 0 := by simpa using hp
            simp [wordsOf]
  | succ f ih =>
    rw [wordsOf]
    cases h : Nat.beq p 0 with
    | true => rw [Nat.eq_of_beq_eq_true h]; simp
    | false =>
      rw [Bool.cond_false, List.map_cons, List.prod_cons,
        ih _ (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hp)), digitProd_step hz p]

/-- Value of a packed sum, for any values `Y` of the words in the current variable and `H` of the
moving words. -/
theorem Sum.eval_toInput (Y H : List ℕ → ℝ) (h0 : H [] = 1) {E : Sum} (h : E.keysOk = true) :
    E.eval (keyVal (fun v => Y (v.map Nat.pred)) fun id => H (dec 5 (W.code id))) =
      ((E.toInput W).map fun q => poly s q.1 * ((q.2.1.map H).prod * Y q.2.2)).sum := by
  induction E with
  | nil => rfl
  | cons key a b E ih =>
    rw [Sum.keysOk] at h
    cases h1 : Nat.ble (Nat.succ key) (16777216 * 4096 ^ 5) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      have h2 : key < 16777216 * 4096 ^ 5 := Nat.le_of_ble_eq_true h1
      rw [Sum.eval, ih h, Sum.toInput, List.map_cons, List.sum_cons,
        wordsOf_prod H h0 5 _ (Nat.div_lt_of_lt_mul h2),
        Int.subNatNat_eq_coe]
      have h3 : yOf 4 (key % 16777216) = (keyWord (key % 16777216)).map Nat.pred :=
        yOf_eq 4 _ (Nat.mod_lt key (by norm_num))
      simp only [poly_cons, poly_nil, h3, keyVal]
      push_cast; ring

end MwordPacked

end QED.Polylog

end

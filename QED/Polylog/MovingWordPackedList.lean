/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedFamily

/-!
# Packed sums as ordinary sums

`Sum.toInput` and `Target.toMw` write the data of the check by derivatives as `MwordTable.Input` and
`MwordSum`. `MwordFamily.packed_input_eq` is the identity in this form.

This file is for products of several moving words with the result in ordinary lists. For one word
per term and the lists of `WB2` see `pack_eq` in `QED/ThreeLoopE/SetEI1BPack.lean`.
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

/-- The constants `m` at the word `u`. -/
noncomputable def Sum.toMwAt (At : Table) (u : List ℕ) : Sum → MwordSum
  | .nil => []
  | .cons c a b t => (u :: atomWords At 5 c, [Int.subNatNat a b]) :: Sum.toMwAt At u t

/-- A target in the format of the library; `u` is the prefix. -/
noncomputable def Target.toMw (At : Table) : List ℕ → Target → MwordSum
  | _, .nil => []
  | u, .node k m s n => Sum.toMwAt At (u ++ [k - 1]) m ++ (Target.toMw At (u ++ [k - 1]) s ++
      Target.toMw At u n)

/-- At most five atoms in every constant. -/
def Target.small : Target → Bool
  | .nil => true
  | .node _ m s n => cond m.small (cond (Target.small s) (Target.small n) false) false

variable {W At : Table} {s : ℝ} {Λ : ℕ → ℝ}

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

theorem Sum.value_toMwAt (Y : List ℕ → ℝ) (u : List ℕ) {m : Sum} (h : m.small = true) :
    MwordSum.value s Λ Y (m.toMwAt At u) = m.eval (digitProd (atomV Λ At)) * Y u := by
  induction m with
  | nil => simp [Sum.toMwAt, Sum.eval]
  | cons c a b m ih =>
    rw [Sum.small] at h
    cases h1 : Nat.ble (Nat.succ c) (4096 ^ 5) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      rw [Sum.toMwAt, value_cons, ih h, Sum.eval,
        ← atomWords_prod 5 c (Nat.le_of_ble_eq_true h1), Int.subNatNat_eq_coe]
      simp only [poly_cons, poly_nil, keyValue, List.headD_cons, List.tail_cons, atomsProd]
      push_cast; ring

/-- Value of a target. -/
theorem Target.value_toMw (Y : List ℕ → ℝ) {F : Target} (h : F.small = true) (u : List ℕ) :
    MwordSum.value s Λ Y (F.toMw At u) = F.value (atomV Λ At) fun v => Y (u ++ v.map Nat.pred) := by
  induction F generalizing u with
  | nil => rfl
  | node k m f n iF ih =>
    rw [Target.small] at h
    cases h1 : m.small with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : f.small with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        rw [h1, h2] at h
        rw [show (Target.node k m f n).toMw At u = m.toMwAt At (u ++ [k - 1]) ++
          (f.toMw At (u ++ [k - 1]) ++ n.toMw At u) from rfl, value_append, value_append,
          Sum.value_toMwAt Y _ h1, iF h2, ih h, Target.value]
        simp only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
          Nat.pred_eq_sub_one]
        ring

end MwordPacked

variable {T : MwordTable} {W At : Table} {B s y : ℝ} {c c' K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ}

/-- **The check by derivatives in the format of `MwordFamily.expand_eq`.** The lists `I` and `S` are
the packed data written out; `hI`, `hS` are closed by `decide +kernel`. -/
theorem MwordFamily.packed_input_eq (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) {E m : Sum} {F : Target}
    (hE : E.eval (keySeries (serV s Λ T W)) =
      const (m.eval (digitProd (atomV Λ At))) + F.eval (atomV Λ At))
    (hk : E.keysOk = true) (hm : m.small = true) (hF : F.small = true) {I : MwordTable.Input}
    {S : MwordSum} (hI : E.toInput W = I) (hS : m.toMwAt At [] ++ F.toMw At [] = S)
    (hy : y ∈ Ioo 0 B) :
    MwordTable.inputValue s c K I y = S.value s Λ fun w => mwordK K 0 w y := by
  have h1 := h.packed_of_eval hT hL hE hy
  rw [Sum.eval_toInput (s := s) (fun w => mwordK K 0 w y) (fun w => mwordInf (w.map (c · y)))
    (by simp) hk, hI] at h1
  rw [← hS, value_append, Sum.value_toMwAt _ _ hm, Target.value_toMw _ hF, mwordK_nil, mul_one]
  exact h1

end QED.Polylog

end

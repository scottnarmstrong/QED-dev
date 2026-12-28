/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedFactors

/-!
# The kernel tests of a verified solution

The solution of the relations is stored in tables. The columns below `N` are those of the layout
`Y`, and the open column with the number `j < m` is `N + j`. For it the table contains the
denominator `e` and a number with all numerators, so that `e` times the column is the stored form.

* `replaceOk`, `replaceOk_sound`: **the test that a form is a multiple of a stored one** after the
  open columns have been replaced. Each open column is used once, with one product of numbers;
* `Lay.of_ok`: the layout `Lay.of B D N d c` always passes the test `Lay.ok`;
* `SolvedData`, `SolvedData.solution`: the tables, and the solution which they describe;
* `SolvedData.entryOk`, `SolvedData.relOk`: the tests of one expression and of one relation;
* `SolvedData.blockOk`, `SolvedData.factorOk`: the test of the ends of a block, and the test that
  the matrix of the block is a product of triangular matrices modulo `p`, one relation at a time;
* `SolvedData.ok`: **the tests prove all conditions of `Solution.Ok`**;
* `SolvedData.reduces`: the stored row of a form, by the same test as for a relation.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Finset
open QED.Algebra.RowCert (sum_slot slot_land)
open QED.Algebra.RowCert.ByLabel (slot)
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

variable {Y : Lay}

/-! ### A form after the replacement -/

/-- The terms which replace the open columns. -/
def openTerms (u : List (List ℤ × PRow)) : List PTerm := u.map fun q => ⟨q.1, q.2.col, q.2.a⟩

/-- **The test that `a * b` and `c * d` are the same polynomial**, by their values at `X`, which
has to be larger than the coefficients. Only sums and products of natural numbers are evaluated. -/
def sameProd (X : ℕ) (a b c d : List ℤ) : Bool :=
  and (Nat.blt (Nat.add (Nat.mul (absSum a) (absSum b)) (Nat.mul (absSum c) (absSum d))) X)
    (Nat.beq (Nat.add (Nat.add (Nat.mul (evP X a) (evP X b)) (Nat.mul (evM X a) (evM X b)))
        (Nat.add (Nat.mul (evP X c) (evM X d)) (Nat.mul (evM X c) (evP X d))))
      (Nat.add (Nat.add (Nat.mul (evP X c) (evP X d)) (Nat.mul (evM X c) (evM X d)))
        (Nat.add (Nat.mul (evP X a) (evM X b)) (Nat.mul (evM X a) (evP X b)))))

theorem sameProd_sound {X : ℕ} {a b c d : List ℤ} (h : sameProd X a b c d = true) (x : ℝ) :
    evp a x * evp b x = evp c x * evp d x := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have h1 : absSum a * absSum b + absSum c * absSum d < X := Nat.blt_eq.mp h1
  have h2 := congrArg (Nat.cast (R := ℤ)) (Nat.eq_of_beq_eq_true h2)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at h2
  have h3 : zeroL (addL (mulL a b) (scaleL (-1) (mulL c d))) = true := by
    refine zeroL_of_evZ (X := X) ?_ ?_
    · refine ((absSum_addL_le _ _).trans ?_).trans_lt h1
      rw [absSum_neg]
      exact Nat.add_le_add (absSum_mulL_le _ _) (absSum_mulL_le _ _)
    · rw [evZ_addL, evZ_neg, (isEval_evZ X).mul, (isEval_evZ X).mul, ← evP_sub_evM X a,
        ← evP_sub_evM X b, ← evP_sub_evM X c, ← evP_sub_evM X d]
      linear_combination h2
  have h4 := evp_of_zeroL h3 x
  rw [evp_addL, evp_mulL, evp_scaleL, evp_mulL] at h4
  push_cast at h4
  linarith

/-- **The test that `L` times the form `f` is the sum of the terms `w`**, with one term for each
entry of `f`. -/
def termsOk (X : ℕ) (L : List ℤ) (f : Form) : List PTerm → Bool :=
  List.rec (motive := fun _ => List PTerm → Bool) (fun w => w.isEmpty)
    (fun q _ ih w => pick q.1 w fun t w' => and (sameProd X L q.2 t.m t.a) (ih w')) f

theorem termsOk_sound {X : ℕ} {L : List ℤ} (x : ℝ) (V : ℕ → ℝ) : ∀ {f : Form} {w : List PTerm},
    termsOk X L f w = true → evp L x * f.sum (fun l => evp l x) V = termSum x V w
  | [], [], _ => by simp [Form.sum, termSum]
  | [], _ :: _, h => by exact absurd h Bool.false_ne_true
  | q :: f, w, h => by
    obtain ⟨t, w', h1, h2, h3⟩ := pick_sound x V h
    obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h1
    have h6 := termsOk_sound x V h5
    have h7 := sameProd_sound h4 x
    rw [h3, Form.sum, List.map_cons, List.sum_cons]
    rw [Form.sum] at h6
    linear_combination h6 + V q.1 * h7

/-- **The test that `L` times the form `f` is `g` times the stored form `m`**, when each row of `u`
is used with its multiplier: `a` times the column `col` is replaced by the form stored in the row.
The terms `o` are those of `L * f` which stay. For `g = []` nothing else stays. -/
def replaceOk (Y : Lay) (L : List ℤ) (f : Form) (u : List (List ℤ × PRow)) (o : List PTerm)
    (g : List ℤ) (m : ℕ) : Bool :=
  and (termsOk (Nat.pow 2 (Nat.add Y.B Y.B)) L (highPart Y.N f) (List.append (openTerms u) o))
    (and (Cmb.fits Y.D [(L, lowPart Y.N f)]) (and (Nat.ble (Nat.add g.length Y.d) Y.D)
      (and (u.all fun q => Nat.ble (Nat.add q.1.length Y.d) Y.D)
        (and (Nat.blt (Nat.add (Cmb.abs [(L, lowPart Y.N f)])
            (Nat.mul (Nat.add (mulAbs u) (absSum g)) (Nat.mul Y.d (Nat.pow 2 Y.c))))
              (Nat.pow 2 Y.B))
          (Int.beq' (Int.add (lowVal Y (Nat.pow 2 Y.B) L f) (packVal Y (Nat.pow 2 Y.B) u))
            (Int.mul (evZ (Int.ofNat (Nat.pow 2 Y.B)) g) (Y.val m)))))))

theorem termSum_openTerms (x : ℝ) (V : ℕ → ℝ) (u : List (List ℤ × PRow)) :
    termSum x V (openTerms u) = (u.map fun q => evp q.1 x * (evp q.2.a x * V q.2.col)).sum := by
  rw [termSum, openTerms, List.map_map]
  rfl

theorem sum_map_sub' {α : Type*} (F G : α → ℝ) (l : List α) :
    (l.map fun a => F a - G a).sum = (l.map F).sum - (l.map G).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **A form that passes the test**, for every `x` and all values of the columns: up to multiples
of the differences between an open column and its expression it is the stored form. -/
theorem replaceOk_sound (hY : Y.ok = true) {L : List ℤ} {f : Form} {u : List (List ℤ × PRow)}
    {o : List PTerm} {g : List ℤ} {m : ℕ} (hm : Y.fit m = true)
    (hu : ∀ q ∈ u, Y.fit q.2.m = true) (h : replaceOk Y L f u o g m = true) (x : ℝ) (V : ℕ → ℝ) :
    evp L x * f.sum (fun l => evp l x) V =
      evp g x * (Y.form m).sum (fun l => evp l x) V + termSum x V o + (u.map fun q => evp q.1 x *
        (evp q.2.a x * V q.2.col - (Y.form q.2.m).sum (fun l => evp l x) V)).sum := by
  simp only [replaceOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1 := termsOk_sound x V h1
  have h0 : termSum x V (List.append (openTerms u) o) =
      termSum x V (openTerms u) + termSum x V o := by
    change ((openTerms u ++ o).map _).sum = _
    rw [List.map_append, List.sum_append]
    rfl
  rw [h0, termSum_openTerms] at h1
  obtain ⟨h2, h3, h4, h5, h6⟩ := h2
  have h3 : g.length + Y.d ≤ Y.D := Nat.le_of_ble_eq_true h3
  have h5 : Cmb.abs [(L, lowPart Y.N f)] + (mulAbs u + absSum g) * (Y.d * 2 ^ Y.c) < 2 ^ Y.B :=
    Nat.blt_eq.mp h5
  have h6 : lowVal Y (2 ^ Y.B) L f + packVal Y (2 ^ Y.B) u =
      evZ ((2 ^ Y.B : ℕ) : ℤ) g * Y.val m := (Int.beq'_eq _ _).mp h6
  rw [lowVal_eq] at h6
  let r : PRow := ⟨0, [], m⟩
  have hfit : Cmb.fits Y.D (stored Y r g u) = true := by
    rw [stored, Cmb.fits, List.all_cons, Bool.and_eq_true, List.all_map]
    refine ⟨?_, List.all_eq_true.2 fun q hq => ?_⟩
    · rw [Bool.and_eq_true]
      refine ⟨Nat.ble_eq_true_of_le (by rw [length_neg]; omega),
        List.all_eq_true.2 fun p hp => Nat.ble_eq_true_of_le ?_⟩
      rw [Lay.length_form hp, length_neg]
      exact h3
    · have h7 : q.1.length + Y.d ≤ Y.D := Nat.le_of_ble_eq_true (List.all_eq_true.1 h4 q hq)
      rw [Function.comp_apply, Bool.and_eq_true]
      refine ⟨Nat.ble_eq_true_of_le (by change q.1.length ≤ Y.D; omega),
        List.all_eq_true.2 fun p hp => Nat.ble_eq_true_of_le ?_⟩
      rw [Lay.length_form hp]
      exact h7
  have hz := Cmb.sum_eq_zero (B := Y.B) (D := Y.D)
    (c := [(L, lowPart Y.N f)] ++ stored Y r g u) (fun j => ?_) (Cmb.length_col_le ?_) ?_ x V
  · have e3 : evp (scaleL (-1) g) x = -evp g x := by
      rw [evp_scaleL]
      push_cast
      ring
    rw [Cmb.sum_append, stored, Cmb.sum, Cmb.sum] at hz
    rw [sum_low_high Y.N f]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, e3, List.map_nil,
      List.sum_nil, add_zero, r] at hz
    simp only [mul_sub]
    rw [sum_map_sub']
    linarith
  · refine (Cmb.absSum_col_le_sum _ j).trans_lt ?_
    rw [List.map_append, List.sum_append]
    exact (Nat.add_le_add (Cmb.sum_map_le_abs _ j) (stored_abs hY hm hu j)).trans_lt h5
  · rw [Cmb.fits, List.all_append, Bool.and_eq_true]
    exact ⟨h2, hfit⟩
  · rw [Cmb.valZ_append, stored_valZ hY hm hu, ← h6]
    ring

/-! ### The layout -/

/-- The digits of a sum of small numbers times the powers of the base. -/
theorem slot_of_sum {W : ℕ} : ∀ (n : ℕ) {v : ℕ} {a : ℕ → ℕ}, (∀ k < n, a k < 2 ^ W) →
    v = ∑ k ∈ range n, a k * (2 ^ W) ^ k → v < (2 ^ W) ^ n ∧ ∀ k < n, slot W v k = a k
  | 0, _, _, _, hv => ⟨by simp [hv], fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | n + 1, v, a, ha, hv => by
    obtain ⟨h1, h2⟩ := slot_of_sum n (a := fun k => a (k + 1)) (fun k hk => ha _ (by omega)) rfl
    have h3 : v = a 0 + 2 ^ W * ∑ k ∈ range n, a (k + 1) * (2 ^ W) ^ k := by
      rw [hv, sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
      exact congrArg (a 0 + ·) (sum_congr rfl fun k _ => by ring)
    have h4 := ha 0 (Nat.succ_pos n)
    generalize ∑ k ∈ range n, a (k + 1) * (2 ^ W) ^ k = u at h1 h2 h3
    refine ⟨?_, fun k hk => ?_⟩
    · calc v < 2 ^ W + 2 ^ W * u := by omega
        _ = 2 ^ W * (u + 1) := by ring
        _ ≤ 2 ^ W * (2 ^ W) ^ n := Nat.mul_le_mul_left _ h1
        _ = (2 ^ W) ^ (n + 1) := by ring
    · cases k with
      | zero =>
        rw [h3, slot, Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h4]
      | succ k =>
        rw [← h2 k (by omega), h3, slot, slot, Nat.mul_succ, Nat.add_comm (W * k), pow_add,
          ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt h4, zero_add]

/-- The number `Lay.ones` has the digit `1` at the places in use. -/
theorem Lay.ones_mul {B D d : ℕ} (hB : 0 < B) (hD : 0 < D) (hd : d ≤ D) (e N : ℕ) :
    Lay.ones B D N d * e = ∑ k ∈ range (D * N), (if k % D < d then e else 0) * (2 ^ B) ^ k := by
  have h1 : Lay.ones B D N d =
      (∑ i ∈ range d, (2 ^ B) ^ i) * ∑ j ∈ range N, (2 ^ (B * D)) ^ j := by
    rw [Nat.geomSum_eq (Nat.le_self_pow hB.ne' 2),
      Nat.geomSum_eq (Nat.le_self_pow (Nat.mul_pos hB hD).ne' 2), ← pow_mul, ← pow_mul,
      Nat.mul_assoc]
    rfl
  rw [h1]
  clear h1
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : ∑ i ∈ range D, (if (D * N + i) % D < d then e else 0) * (2 ^ B) ^ (D * N + i) =
        (∑ i ∈ range d, (2 ^ B) ^ i) * (2 ^ (B * D)) ^ N * e := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
      rw [sum_range_add, sum_eq_zero (s := range r), add_zero, sum_mul, sum_mul]
      · refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.1 hi
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), ite_eq_left hi]
        ring
      · intro i hi
        have hi := mem_range.1 hi
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega), zero_mul]
    rw [sum_range_succ, Nat.mul_succ, sum_range_add, ← ih, h2]
    ring

/-- **The layout `Lay.of B D N d c` always passes its test.** For large layouts this replaces the
evaluation of `Lay.ok`, which reads every place of the numbers. -/
theorem Lay.of_ok {B D N d c : ℕ} (hD : 0 < D) (hd : d ≤ D) (hc : c < B) :
    (Lay.of B D N d c).ok = true := by
  have hB : 0 < B := Nat.zero_lt_of_lt hc
  have h1 : 2 ^ c < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) hc
  have h2 : 2 ^ (c + 1) - 1 < 2 ^ B := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hc
    have : 0 < 2 ^ (c + 1) := by positivity
    omega
  have h3 (e : ℕ) (he : e < 2 ^ B) := slot_of_sum (W := B) (D * N)
    (a := fun k => if k % D < d then e else 0)
    (fun k _ => by split_ifs <;> omega) (Lay.ones_mul hB hD hd e N)
  obtain ⟨h4, h5⟩ := h3 _ h1
  obtain ⟨h6, h7⟩ := h3 _ h2
  simp only [Lay.ok, Bool.and_eq_true]
  refine ⟨Nat.ble_eq_true_of_le hd, Nat.blt_eq.mpr h4, Nat.blt_eq.mpr h6,
    List.all_eq_true.2 fun k hk => ?_⟩
  have h8 := h5 k (List.mem_range.1 hk)
  have h9 := h7 k (List.mem_range.1 hk)
  change (bif Nat.blt (k % D) d then
      Nat.beq (slot B (Lay.ones B D N d * 2 ^ c) k) (2 ^ c) &&
        Nat.beq (slot B (Lay.ones B D N d * (2 ^ (c + 1) - 1)) k + 1) (2 ^ (c + 1))
    else Nat.beq (slot B (Lay.ones B D N d * 2 ^ c) k) 0 &&
      Nat.beq (slot B (Lay.ones B D N d * (2 ^ (c + 1) - 1)) k) 0) = true
  rw [h8, h9]
  by_cases h : k % D < d
  · rw [ite_eq_left h, ite_eq_left h, Nat.blt_eq.mpr h, Bool.cond_true, Nat.beq_refl,
      Nat.sub_add_cancel Nat.one_le_two_pow, Nat.beq_refl]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, Bool.eq_false_iff.2 fun h' => h (Nat.blt_eq.mp h')]
    rfl

/-! ### Numbers with small digits -/

/-- The number with `n` digits `1` in the base `2 ^ W`. -/
def onesN (W n : ℕ) : ℕ := Nat.rec 0 (fun _ ih => Nat.succ (Nat.mul (Nat.pow 2 W) ih)) n

theorem slot_mul_onesN {W c : ℕ} (hc : c < 2 ^ W) (n k : ℕ) :
    slot W (c * onesN W n) k ≤ c := by
  induction n generalizing k with
  | zero => simp [onesN, slot]
  | succ n ih =>
    have h : c * onesN W (n + 1) = c + 2 ^ W * (c * onesN W n) := by
      change c * (2 ^ W * onesN W n + 1) = _
      ring
    rw [h]
    cases k with
    | zero =>
      rw [slot, Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc]
    | succ k =>
      have h1 : slot W (c + 2 ^ W * (c * onesN W n)) (k + 1) = slot W (c * onesN W n) k := by
        rw [slot, slot, Nat.mul_succ, Nat.add_comm (W * k), pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add]
      rw [h1]
      exact ih k

theorem mul_onesN_lt {W c : ℕ} (hc : c < 2 ^ W) (n : ℕ) : c * onesN W n < (2 ^ W) ^ n := by
  induction n with
  | zero => simp [onesN]
  | succ n ih =>
    calc c * onesN W (n + 1) = c + 2 ^ W * (c * onesN W n) := by
          change c * (2 ^ W * onesN W n + 1) = _
          ring
      _ < 2 ^ W + 2 ^ W * (c * onesN W n) := by omega
      _ = 2 ^ W * (c * onesN W n + 1) := by ring
      _ ≤ 2 ^ W * (2 ^ W) ^ n := Nat.mul_le_mul_left _ ih
      _ = (2 ^ W) ^ (n + 1) := by ring

/-- The number `v` has `n` digits in the base `2 ^ W`, all smaller than `2 ^ h`. -/
def digsOk (W h n v : ℕ) : Bool :=
  Nat.beq (Nat.land v (Nat.mul (Nat.pred (Nat.pow 2 h)) (onesN W n))) v

theorem digsOk_spec {W h n v : ℕ} (hh : h ≤ W) (hv : digsOk W h n v = true) :
    (∀ k, slot W v k < 2 ^ h) ∧ ∑ k ∈ range n, slot W v k * (2 ^ W) ^ k = v := by
  have h1 : v &&& ((2 ^ h - 1) * onesN W n) = v := Nat.eq_of_beq_eq_true hv
  have h2 : 0 < 2 ^ h := by positivity
  have h3 : 2 ^ h - 1 < 2 ^ W := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hh
    omega
  refine ⟨fun k => ?_, ?_⟩
  · have h4 : slot W v k ≤ 2 ^ h - 1 := by
      conv_lhs => rw [← h1, slot_land]
      exact Nat.and_le_right.trans (slot_mul_onesN h3 n k)
    omega
  · rw [sum_slot, Nat.mod_eq_of_lt]
    rw [← h1]
    exact Nat.and_le_right.trans_lt (mul_onesN_lt h3 n)

/-! ### The tables -/

/-- **The tables of a solution.** There are `m` open columns, with the numbers `Y.N + j`.
* `t j`: the denominator and the stored numerators of the open column `j`;
* `f i`: the relation `i < m`;
* `w i`: the factor of this relation and the multipliers of the open columns in it, which are given
  by their numbers `j`;
* `b s`: the first number of the block `s < B`;
* `c s`: the modulus and the integer `x₀` for this block;
* `a i`: the block of the relation `i`;
* `v i`: the row `i` of the triangular factors of the matrix of its block, as numbers of open
  columns with residues. The diagonal of the first factor is `1` and is not stored.

The numbers of the test of the factors have the base `2 ^ W`, and the quotients are below
`2 ^ h`. -/
structure SolvedData where
  Y : Lay
  m : ℕ
  t : ℕ → List ℤ × ℕ
  f : ℕ → Form
  w : ℕ → List ℤ × List (List ℤ × ℕ)
  B : ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ × ℤ
  a : ℕ → ℕ
  W : ℕ
  h : ℕ
  v : ℕ → List (ℕ × ℕ) × List (ℕ × ℕ)

namespace SolvedData

/-- The expression of the open column `j`: `a` times the column `col` is the stored form. -/
def row (S : SolvedData) (j : ℕ) : PRow := ⟨Nat.add S.Y.N j, (S.t j).1, (S.t j).2⟩

/-- **The solution which the tables describe.** -/
def solution (S : SolvedData) : Solution where
  m := S.m
  o j := S.Y.N + j
  pos c := if S.Y.N ≤ c then c - S.Y.N else S.m
  q j := (S.t j).1
  n j := S.Y.form (S.t j).2
  f := S.f
  B := S.B
  b := S.b

/-- The rows with these numbers. -/
def used (S : SolvedData) (u : List (List ℤ × ℕ)) : List (List ℤ × PRow) :=
  u.map fun q => (q.1, S.row q.2)

/-- The test of the layout and of the ends of the blocks. -/
def startOk (S : SolvedData) : Bool :=
  and S.Y.ok (and (S.Y.fit S.Y.b) (and (Nat.beq (S.b 0) 0) (and (Nat.beq (S.b S.B) S.m)
    (Nat.ble S.h S.W))))

/-- The part of `startOk` which is not the test of the layout. -/
def endsOk (S : SolvedData) : Bool :=
  and (S.Y.fit S.Y.b) (and (Nat.beq (S.b 0) 0) (and (Nat.beq (S.b S.B) S.m) (Nat.ble S.h S.W)))

theorem startOk_of {S : SolvedData} (hY : S.Y.ok = true) (h : S.endsOk = true) :
    S.startOk = true :=
  (Bool.and_eq_true _ _).mpr ⟨hY, h⟩

/-- The test of the expression `j`. -/
def entryOk (S : SolvedData) (j : ℕ) : Bool := and (S.Y.fit (S.t j).2) (!zeroL (S.t j).1)

/-- **The test that the expressions solve the relation `i`.** -/
def relOk (S : SolvedData) (i : ℕ) : Bool :=
  and (!zeroL (S.w i).1) (and ((S.w i).2.all fun q => Nat.blt q.2 S.m)
    (replaceOk S.Y (S.w i).1 (S.f i) (S.used (S.w i).2) [] [] S.Y.b))

/-- **The test of a row**: `L` times the form `F` is `g` times the row `r` after the replacement.
The own column of the row is not an open one. -/
def rowOk (S : SolvedData) (F : Form) (L g : List ℤ) (u : List (List ℤ × ℕ)) (r : PRow) : Bool :=
  and (!zeroL g) (and (S.Y.fit r.m) (and (Nat.ble (Nat.add S.Y.N S.m) r.col)
    (and (u.all fun q => Nat.blt q.2 S.m)
      (replaceOk S.Y L F (S.used u) [⟨g, r.col, r.a⟩] g r.m))))

/-- The sum of the entries of a form in the columns from `N` on, modulo `p` at `x₀`, times the
values of `n`. -/
def modSum (N p : ℕ) (x₀ : ℤ) (n : ℕ → ℕ) (f : Form) : ℕ :=
  List.rec 0 (fun q _ ih => bif Nat.ble N q.1 then
    Nat.add (Nat.mul (Int.toNat (Int.emod (evZ x₀ q.2) (Int.ofNat p))) (n (Nat.sub q.1 N))) ih
      else ih) f

/-- A sparse row as a number, with the entry of the column `lo + l` in the place `l`. -/
def rowNum (W lo : ℕ) (r : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (Nat.mul q.2 (Nat.pow (Nat.pow 2 W) (Nat.sub q.1 lo))) ih) r

/-- The sum of the entries of a sparse row. -/
def rowSum (r : List (ℕ × ℕ)) : ℕ := List.rec 0 (fun q _ ih => Nat.add q.2 ih) r

/-- The entry of a sparse row in the column `l`. -/
def rowAt (r : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (bif Nat.beq q.1 l then q.2 else 0) ih) r

/-- The sum of the entries of `r` times the values of `n` at their columns. -/
def rowMul (r : List (ℕ × ℕ)) (n : ℕ → ℕ) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (Nat.mul q.2 (n q.1)) ih) r

/-- All columns of a sparse row are at least `lo` and below `hi`. -/
def rowIn (lo hi : ℕ) (r : List (ℕ × ℕ)) : Bool :=
  r.all fun q => and (Nat.ble lo q.1) (Nat.blt q.1 hi)

/-- The comparison of the row `M` of the matrix with the row `A` of the product, modulo `p`. The
quotient `Q` has small digits. -/
def modEqOk (W h n p M A : ℕ) (Q : ℕ) : Bool :=
  and (digsOk W h n Q) (Nat.beq (Nat.add A (Nat.mul p (onesN W n))) (Nat.add M (Nat.mul p Q)))

/-- The test of the relation `i` in the block with the numbers from `lo` on and below `hi`. -/
def factorAt (S : SolvedData) (i lo hi p : ℕ) (x₀ : ℤ) : Bool :=
  and (List.all (S.f i) fun q => Nat.blt q.1 (Nat.add S.Y.N hi))
    (and (rowIn lo i (S.v i).1) (and (rowIn i hi (S.v i).2)
      (and (Nat.beq (Nat.gcd (rowAt (S.v i).2 i) p) 1)
        (and (Nat.blt (Nat.add (Nat.add (rowSum (S.v i).2)
            (rowMul (S.v i).1 fun k => rowSum (S.v k).2)) p) (Nat.pow 2 S.W))
          (and (Nat.blt (Nat.add (modSum (Nat.add S.Y.N lo) p x₀ (fun _ => 1) (S.f i))
              (Nat.mul p (Nat.pow 2 S.h))) (Nat.pow 2 S.W))
            (modEqOk S.W S.h (Nat.sub hi lo) p
              (modSum (Nat.add S.Y.N lo) p x₀ (fun k => Nat.pow (Nat.pow 2 S.W) k) (S.f i))
              (Nat.add (rowNum S.W lo (S.v i).2)
                (rowMul (S.v i).1 fun k => rowNum S.W lo (S.v k).2))
              (Nat.div (Nat.sub (Nat.add
                  (Nat.add (rowNum S.W lo (S.v i).2)
                    (rowMul (S.v i).1 fun k => rowNum S.W lo (S.v k).2))
                  (Nat.mul p (onesN S.W (Nat.sub hi lo))))
                (modSum (Nat.add S.Y.N lo) p x₀ (fun k => Nat.pow (Nat.pow 2 S.W) k) (S.f i)))
                  p)))))))

/-- **The test of the relation `i` in its block**: its open columns, at `x₀` and modulo `p`, are
the row `i` of the product of the triangular matrices. -/
def factorOk (S : SolvedData) (i : ℕ) : Bool :=
  S.factorAt i (S.b (S.a i)) (S.b (Nat.succ (S.a i))) (S.c (S.a i)).1 (S.c (S.a i)).2

/-- **The test of the ends of the block `s`** and of its modulus. -/
def blockOk (S : SolvedData) (s : ℕ) : Bool :=
  and (Nat.ble (S.b (Nat.succ s)) S.m) (and (Nat.blt 1 (S.c s).1)
    ((List.range (Nat.sub (S.b (Nat.succ s)) (S.b s))).all fun i =>
      Nat.beq (S.a (Nat.add (S.b s) i)) s))

/-! ### Soundness -/

variable {S : SolvedData}

theorem pos_of_lt {c : ℕ} (h : c < S.Y.N) : S.solution.pos c = S.m := ite_eq_right (not_le.2 h)

theorem pos_of_le {c : ℕ} (h : S.Y.N ≤ c) : S.solution.pos c = c - S.Y.N := ite_eq_left h

theorem le_pos_of_form {m : ℕ} {u : ℕ × List ℤ} (hu : u ∈ S.Y.form m) :
    S.m ≤ S.solution.pos u.1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
  exact (pos_of_lt (List.mem_range.1 hi)).ge

theorem fit_used (h : ∀ j < S.m, S.entryOk j = true) {u : List (List ℤ × ℕ)}
    (hu : (u.all fun q => Nat.blt q.2 S.m) = true) : ∀ q ∈ S.used u, S.Y.fit q.2.m = true := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact ((Bool.and_eq_true _ _).mp (h _ (Nat.blt_eq.mp (List.all_eq_true.1 hu q' hq')))).1

theorem used_sum {u : List (List ℤ × ℕ)} (hu : (u.all fun q => Nat.blt q.2 S.m) = true) {x : ℝ}
    {V : ℕ → ℝ} (hV : S.solution.At x V) : ((S.used u).map fun q => evp q.1 x *
      (evp q.2.a x * V q.2.col - (S.Y.form q.2.m).sum (fun l => evp l x) V)).sum = 0 := by
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have h := (hV q'.2 (Nat.blt_eq.mp (List.all_eq_true.1 hu q' hq'))).2
  exact mul_eq_zero_of_right _ (sub_eq_zero.2 h)

theorem finite_zeros {l : List ℤ} (h : zeroL l = false) :
    ∃ Z : Finset ℝ, ∀ x ∉ Z, evp l x ≠ 0 := by
  classical
  refine ⟨(listPoly l).roots.toFinset, fun x hx h0 => hx ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (listPoly_ne h), Polynomial.IsRoot.def,
    eval_listPoly, h0]

theorem solves (h0 : S.startOk = true) (h : ∀ j < S.m, S.entryOk j = true) {i : ℕ}
    (hi : S.relOk i = true) : S.solution.Solves (S.f i) := by
  simp only [startOk, relOk, Bool.and_eq_true, Bool.not_eq_true'] at h0 hi
  obtain ⟨Z, hZ⟩ := finite_zeros hi.1
  refine ⟨Z, fun x hx V hV => ?_⟩
  have h1 := replaceOk_sound h0.1 h0.2.1 (fit_used h hi.2.1) hi.2.2 x V
  rw [used_sum hi.2.1 hV] at h1
  have h2 : evp (S.w i).1 x * (S.f i).sum (fun l => evp l x) V = 0 := by
    rw [h1]
    simp [termSum, evp]
  exact (mul_eq_zero.1 h2).resolve_left (hZ x hx)

/-- **A row that passes the test** is the stored row of its form. -/
theorem reduces (h0 : S.startOk = true) (h : ∀ j < S.m, S.entryOk j = true) {F : Form}
    {L g : List ℤ} {u : List (List ℤ × ℕ)} {r : PRow} (hr : S.rowOk F L g u r = true) :
    S.solution.RowOk L g F (r.form S.Y) := by
  simp only [startOk, rowOk, Bool.and_eq_true, Bool.not_eq_true'] at h0 hr
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have h3 : S.Y.N + S.m ≤ r.col := Nat.le_of_ble_eq_true h3
  refine ⟨h1, fun p hp => ?_, ∅, fun x _ V hV => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · change S.m ≤ S.solution.pos r.col
      rw [pos_of_le (by omega)]
      omega
    · exact le_pos_of_form hp
  · have h6 := replaceOk_sound h0.1 h2 (fit_used h h4) h5 x V
    rw [used_sum h4 hV] at h6
    rw [h6]
    simp only [PRow.form, Form.sum, termSum, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil]
    ring

/-! ### The inverse of a block -/

theorem modSum_cons (N p : ℕ) (x₀ : ℤ) (n : ℕ → ℕ) (q : ℕ × List ℤ) (f : Form) :
    modSum N p x₀ n (q :: f) =
      if N ≤ q.1 then (evZ x₀ q.2 % p).toNat * n (q.1 - N) + modSum N p x₀ n f
        else modSum N p x₀ n f := by
  change (bif Nat.ble N q.1 then _ else _) = _
  split_ifs with h
  · rw [Nat.ble_eq_true_of_le h]
    rfl
  · rw [Bool.eq_false_iff.2 fun h' => h (Nat.le_of_ble_eq_true h')]
    rfl

/-- The digits of the sum are the sums of the digits. -/
theorem modSum_digits {N p n : ℕ} {x₀ : ℤ} {X : ℕ} {v : ℕ → ℕ} {d : ℕ → ℕ → ℕ}
    (hv : ∀ k < n, ∑ l ∈ range n, d k l * X ^ l = v k) {f : Form}
    (hf : ∀ q ∈ f, q.1 < N + n) : modSum N p x₀ v f =
      ∑ l ∈ range n, modSum N p x₀ (fun k => d k l) f * X ^ l := by
  induction f with
  | nil => simp [modSum]
  | cons q f ih =>
    have ih := ih fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simp only [modSum_cons]
    split_ifs with h
    · have h1 := hf q List.mem_cons_self
      rw [ih]
      conv_lhs => rw [← hv (q.1 - N) (by omega), mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    · exact ih

theorem modSum_le {N p n C : ℕ} {x₀ : ℤ} {a : ℕ → ℕ} (ha : ∀ k < n, a k ≤ C) {f : Form}
    (hf : ∀ q ∈ f, q.1 < N + n) :
    modSum N p x₀ a f ≤ modSum N p x₀ (fun _ => 1) f * C := by
  induction f with
  | nil => exact Nat.zero_le _
  | cons q f ih =>
    have ih := ih fun q hq => hf q (List.mem_cons_of_mem _ hq)
    simp only [modSum_cons]
    split_ifs with h
    · have h1 := hf q List.mem_cons_self
      rw [Nat.add_mul, mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (ha _ (by omega))) ih
    · exact ih

/-- The sum is the one of `Solution.RowInv` modulo `p`. -/
theorem modSum_modEq {lo n p : ℕ} (hp : 0 < p) (hm : lo + n ≤ S.m) {x₀ : ℤ} {a : ℕ → ℕ}
    {f : Form} (hf : ∀ q ∈ f, q.1 < S.Y.N + lo + n) : f.sum (evZ x₀) (fun c =>
      if lo ≤ S.solution.pos c ∧ S.solution.pos c < lo + n then (a (S.solution.pos c) : ℤ)
        else 0) ≡
        (modSum (S.Y.N + lo) p x₀ (fun k => a (lo + k)) f : ℤ) [ZMOD p] := by
  induction f with
  | nil => exact Int.ModEq.rfl
  | cons q f ih =>
    have ih := ih fun q hq => hf q (List.mem_cons_of_mem _ hq)
    have h1 := hf q List.mem_cons_self
    rw [Form.sum] at ih ⊢
    rw [List.map_cons, List.sum_cons, modSum_cons]
    by_cases h : S.Y.N + lo ≤ q.1
    · have h2 : S.solution.pos q.1 = lo + (q.1 - (S.Y.N + lo)) := by
        rw [pos_of_le (by omega)]
        omega
      rw [ite_eq_left h, h2, ite_eq_left ⟨by omega, by omega⟩, Nat.cast_add, Nat.cast_mul]
      refine Int.ModEq.add (Int.ModEq.mul_right _ ?_) ih
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))]
      exact (Int.mod_modEq _ _).symm
    · have h2 : ¬ (lo ≤ S.solution.pos q.1 ∧ S.solution.pos q.1 < lo + n) := by
        by_cases h3 : S.Y.N ≤ q.1
        · rw [pos_of_le h3]
          omega
        · rw [pos_of_lt (not_le.1 h3)]
          omega
      rw [ite_eq_right h, ite_eq_right h2, mul_zero, zero_add]
      exact ih

/-! Sparse rows -/

theorem rowIn_spec {lo hi : ℕ} {r : List (ℕ × ℕ)} (h : rowIn lo hi r = true) :
    ∀ q ∈ r, lo ≤ q.1 ∧ q.1 < hi := fun q hq => by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 h q hq)
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.blt_eq.mp h2⟩

theorem rowAt_cons (q : ℕ × ℕ) (r : List (ℕ × ℕ)) (l : ℕ) :
    rowAt (q :: r) l = (if q.1 = l then q.2 else 0) + rowAt r l := by
  change (bif Nat.beq q.1 l then q.2 else 0) + _ = _
  split_ifs with h
  · rw [h, Nat.beq_refl]
    rfl
  · rw [Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')]
    rfl

theorem rowAt_eq_zero {r : List (ℕ × ℕ)} {l : ℕ} (h : ∀ q ∈ r, q.1 ≠ l) : rowAt r l = 0 := by
  induction r with
  | nil => rfl
  | cons q r ih =>
    rw [rowAt_cons, ite_eq_right (h q List.mem_cons_self),
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem rowAt_le (r : List (ℕ × ℕ)) (l : ℕ) : rowAt r l ≤ rowSum r := by
  induction r with
  | nil => exact le_rfl
  | cons q r ih =>
    rw [rowAt_cons]
    change _ ≤ q.2 + rowSum r
    split_ifs <;> omega

theorem rowNum_digits {W lo n : ℕ} {r : List (ℕ × ℕ)} (h : ∀ q ∈ r, lo ≤ q.1 ∧ q.1 < lo + n) :
    rowNum W lo r = ∑ l ∈ range n, rowAt r (lo + l) * (2 ^ W) ^ l := by
  induction r with
  | nil => simp [rowNum, rowAt]
  | cons q r ih =>
    obtain ⟨h1, h2⟩ := h q List.mem_cons_self
    change q.2 * (2 ^ W) ^ (q.1 - lo) + rowNum W lo r = _
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    simp only [rowAt_cons, add_mul, sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [sum_eq_single (q.1 - lo)]
    · rw [ite_eq_left (by omega)]
    · intro l _ hl
      rw [ite_eq_right (by omega), zero_mul]
    · exact fun h => absurd (mem_range.2 (by omega)) h

theorem rowMul_digits {n X : ℕ} {r : List (ℕ × ℕ)} {v : ℕ → ℕ} {d : ℕ → ℕ → ℕ}
    (h : ∀ q ∈ r, v q.1 = ∑ l ∈ range n, d q.1 l * X ^ l) :
    rowMul r v = ∑ l ∈ range n, rowMul r (fun k => d k l) * X ^ l := by
  induction r with
  | nil => simp [rowMul]
  | cons q r ih =>
    change q.2 * v q.1 + rowMul r v = ∑ l ∈ range n, (q.2 * d q.1 l + rowMul r fun k => d k l) * _
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq), h q List.mem_cons_self]
    simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem rowMul_le {r : List (ℕ × ℕ)} {v w : ℕ → ℕ} (h : ∀ k, v k ≤ w k) :
    rowMul r v ≤ rowMul r w := by
  induction r with
  | nil => exact le_rfl
  | cons q r ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) ih

/-- The product with a sparse row as a sum over the numbers of a block. -/
theorem rowMul_eq_sum {lo hi : ℕ} {r : List (ℕ × ℕ)} (h : ∀ q ∈ r, lo ≤ q.1 ∧ q.1 < hi)
    (v : ℕ → ℕ) : rowMul r v = ∑ k ∈ Ico lo hi, rowAt r k * v k := by
  induction r with
  | nil => simp [rowMul, rowAt]
  | cons q r ih =>
    change q.2 * v q.1 + rowMul r v = _
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    simp only [rowAt_cons, add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_Ico.2 (h q List.mem_cons_self))]

theorem onesN_eq (W n : ℕ) : onesN W n = ∑ l ∈ range n, (2 ^ W) ^ l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 ^ W * onesN W n + 1 = _
    rw [sum_range_succ', ih, mul_sum, pow_zero]
    exact congrArg (· + 1) (sum_congr rfl fun l _ => by ring)

/-- Rows which pass the comparison are congruent modulo `p`, digit by digit. -/
theorem modEqOk_sound {W h n p M A Q : ℕ} {m a : ℕ → ℕ} (hh : h ≤ W)
    (hM : M = ∑ l ∈ range n, m l * (2 ^ W) ^ l) (hA : A = ∑ l ∈ range n, a l * (2 ^ W) ^ l)
    (hm : ∀ l < n, m l + p * 2 ^ h < 2 ^ W) (ha : ∀ l < n, a l + p < 2 ^ W)
    (hQ : modEqOk W h n p M A Q = true) (l : ℕ) (hl : l < n) : (m l : ℤ) ≡ a l [ZMOD p] := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hQ
  obtain ⟨h3, h4⟩ := digsOk_spec hh h1
  have h2 : A + p * onesN W n = M + p * Q := Nat.eq_of_beq_eq_true h2
  have h5 := onesN_eq W n
  have h6 : ∑ l ∈ range n, ((a l : ℤ) + p - (m l + p * slot W Q l)) * (2 ^ W) ^ l = 0 := by
    have h7 := congrArg (Nat.cast (R := ℤ)) h2
    rw [hA, hM, h5, ← h4] at h7
    push_cast at h7
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum]
    linarith
  have h8 := digits_zero (Y := 2 ^ W) (by positivity) n
    (fun l => if l < n then (a l : ℤ) + p - (m l + p * slot W Q l) else 0) (fun l => ?_) ?_ l hl
  · rw [ite_eq_left hl] at h8
    refine (Int.modEq_iff_dvd.2 ⟨slot W Q l - 1, ?_⟩)
    linear_combination h8
  · split_ifs with h9
    · have h10 := hm l h9
      have h11 := ha l h9
      have h12 : p * slot W Q l ≤ p * 2 ^ h := Nat.mul_le_mul_left _ (h3 l).le
      rw [abs_lt]
      zify at h10 h11 h12
      constructor <;> · have := Int.natCast_nonneg (m l); have := Int.natCast_nonneg (a l)
                        have := Int.natCast_nonneg (p * slot W Q l)
                        push_cast at this
                        linarith
    · rw [abs_zero]
      positivity
  · rw [← h6]
    exact sum_congr rfl fun l hl => by rw [ite_eq_left (mem_range.1 hl)]

/-- The first triangular matrix. -/
def lower (S : SolvedData) (i k : ℕ) : ℤ := if i = k then 1 else rowAt (S.v i).1 k

/-- The second triangular matrix. -/
def upper (S : SolvedData) (k l : ℕ) : ℤ := rowAt (S.v k).2 l

/-- What an accepted relation gives, if all relations of its block are accepted. -/
theorem factorAt_spec {lo hi p i : ℕ} {x₀ : ℤ} (hh : S.h ≤ S.W) (hp : 1 < p) (hm : hi ≤ S.m)
    (h : ∀ i, lo ≤ i → i < hi → S.factorAt i lo hi p x₀ = true) (hi1 : lo ≤ i) (hi2 : i < hi) :
    (∀ k, i < k → S.lower i k = 0) ∧ (∀ l, l < i → S.upper i l = 0) ∧
      IsCoprime (S.upper i i) p ∧ ∀ l, lo ≤ l → l < hi →
        ((S.f i).sum (evZ x₀) fun c => if S.solution.pos c = l then 1 else 0) ≡
          ∑ k ∈ Ico lo hi, S.lower i k * S.upper k l [ZMOD p] := by
  have hU (k : ℕ) (h1 : lo ≤ k) (h2 : k < hi) : ∀ q ∈ (S.v k).2, k ≤ q.1 ∧ q.1 < hi := by
    have h3 := h k h1 h2
    simp only [factorAt, Bool.and_eq_true] at h3
    exact rowIn_spec h3.2.2.1
  have h1 := h i hi1 hi2
  simp only [factorAt, Bool.and_eq_true] at h1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h1
  have h2 := rowIn_spec h2
  have h3 := rowIn_spec h3
  have h5 : rowSum (S.v i).2 + rowMul (S.v i).1 (fun k => rowSum (S.v k).2) + p < 2 ^ S.W :=
    Nat.blt_eq.mp h5
  have h6 : modSum (S.Y.N + lo) p x₀ (fun _ => 1) (S.f i) + p * 2 ^ S.h < 2 ^ S.W :=
    Nat.blt_eq.mp h6
  refine ⟨fun k hk => ?_, fun l hl => ?_, ?_, fun l hl1 hl2 => ?_⟩
  · rw [lower, ite_eq_right hk.ne, rowAt_eq_zero fun q hq => by have := h2 q hq; omega]
    rfl
  · rw [upper, rowAt_eq_zero fun q hq => by have := h3 q hq; omega]
    rfl
  · exact Nat.isCoprime_iff_coprime.2 (Nat.eq_of_beq_eq_true h4)
  have hf : ∀ q ∈ S.f i, q.1 < S.Y.N + lo + (hi - lo) := fun q hq => by
    have h8 : q.1 < S.Y.N + hi := Nat.blt_eq.mp (List.all_eq_true.1 h1 q hq)
    omega
  have h7 : modEqOk S.W S.h (hi - lo) p _ _ _ = true := h7
  have h8 := modEqOk_sound
    (m := fun l => modSum (S.Y.N + lo) p x₀ (fun k => if k = l then 1 else 0) (S.f i))
    (a := fun l => rowAt (S.v i).2 (lo + l) + rowMul (S.v i).1 fun k =>
        rowAt (S.v k).2 (lo + l)) hh ?_ ?_ (fun l hl => ?_) (fun l hl => ?_) h7 (l - lo)
    (Nat.sub_lt_sub_right hl1 hl2)
  · have h9 := modSum_modEq (S := S) (lo := lo) (n := hi - lo) (x₀ := x₀)
      (a := fun k => if k = l then 1 else 0) (Nat.zero_lt_of_lt hp) (by omega) hf
    have h10 : ∀ c, (if lo ≤ S.solution.pos c ∧ S.solution.pos c < lo + (hi - lo) then
        (((if S.solution.pos c = l then 1 else 0 : ℕ)) : ℤ) else 0) =
          if S.solution.pos c = l then 1 else 0 := fun c => by
      split_ifs <;> first | rfl | omega
    have h11 : (fun k => if lo + k = l then 1 else 0 : ℕ → ℕ) =
        fun k => if k = l - lo then 1 else 0 := funext fun k => by
      split_ifs <;> first | rfl | omega
    simp only [h10, h11] at h9
    refine h9.trans (h8.trans ?_)
    rw [show lo + (l - lo) = l by omega, rowMul_eq_sum (lo := lo) (hi := hi) fun q hq =>
      ⟨(h2 q hq).1, (h2 q hq).2.trans hi2⟩]
    refine (congrArg (· % (p : ℤ)) ?_ : _ % (p : ℤ) = _ % (p : ℤ))
    have h12 (k : ℕ) : S.lower i k * S.upper k l =
        (if i = k then S.upper k l else 0) +
          ((rowAt (S.v i).1 k * rowAt (S.v k).2 l : ℕ) : ℤ) := by
      rw [lower, upper]
      split_ifs with h13
      · rw [← h13, rowAt_eq_zero (r := (S.v i).1) fun q hq => by have := h2 q hq; omega]
        push_cast
        ring
      · push_cast
        ring
    simp only [h12, sum_add_distrib]
    rw [sum_ite_eq, ite_eq_left (mem_Ico.2 ⟨hi1, hi2⟩), upper]
    push_cast
    rfl
  · refine modSum_digits (fun k hk => ?_) hf
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_range.2 hk)]
    rfl
  · simp only [add_mul, sum_add_distrib]
    refine congrArg₂ (· + ·) (rowNum_digits (lo := lo) (n := hi - lo) fun q hq => by
      have := h3 q hq; omega) ?_
    exact rowMul_digits (d := fun k l => rowAt (S.v k).2 (lo + l)) fun q hq => by
      obtain ⟨h9, h10⟩ := h2 q hq
      exact rowNum_digits (lo := lo) fun q' hq' => by
        have := hU q.1 h9 (h10.trans hi2) q' hq'
        omega
  · have h9 := modSum_le (N := S.Y.N + lo) (p := p) (x₀ := x₀) (n := hi - lo) (C := 1)
      (a := fun k => if k = l then 1 else 0) (fun k _ => by split_ifs <;> omega) hf
    omega
  · have h9 := rowAt_le (S.v i).2 (lo + l)
    have h10 : rowMul (S.v i).1 (fun k => rowAt (S.v k).2 (lo + l)) ≤
      rowMul (S.v i).1 fun k => rowSum (S.v k).2 := rowMul_le fun k => rowAt_le _ _
    omega

/-- **The tests prove all conditions of the solution.** Each hypothesis can be divided into
parts. -/
theorem ok (h0 : S.startOk = true) (h1 : ∀ j < S.m, S.entryOk j = true)
    (h2 : ∀ i < S.m, S.relOk i = true) (h3 : ∀ s < S.B, S.blockOk s = true)
    (h4 : ∀ i < S.m, S.factorOk i = true) : S.solution.Ok := by
  have h5 := h0
  simp only [startOk, Bool.and_eq_true] at h5
  obtain ⟨-, -, hb, hB, hW⟩ := h5
  have hW : S.h ≤ S.W := Nat.le_of_ble_eq_true hW
  have key (s : ℕ) (hs : s < S.B) : S.b (s + 1) ≤ S.m ∧ 1 < (S.c s).1 ∧
      ∀ i, S.b s ≤ i → i < S.b (s + 1) →
        S.factorAt i (S.b s) (S.b (s + 1)) (S.c s).1 (S.c s).2 = true := by
    have h5 := h3 s hs
    simp only [blockOk, Bool.and_eq_true] at h5
    obtain ⟨h5, h6, h7⟩ := h5
    have h5 : S.b (s + 1) ≤ S.m := Nat.le_of_ble_eq_true h5
    refine ⟨h5, Nat.blt_eq.mp h6, fun i hi hi' => ?_⟩
    have h8 : S.a (S.b s + (i - S.b s)) = s := Nat.eq_of_beq_eq_true
      (List.all_eq_true.1 h7 (i - S.b s) (List.mem_range.2 (Nat.sub_lt_sub_right hi hi')))
    rw [Nat.add_sub_cancel' hi] at h8
    have h9 := h4 i (hi'.trans_le h5)
    rw [factorOk, h8] at h9
    exact h9
  refine ⟨fun j _ => ?_, fun c hc => ?_, fun j hj => ?_, fun j _ u hu => le_pos_of_form hu,
    Nat.eq_of_beq_eq_true hb, Nat.eq_of_beq_eq_true hB, fun s hs => (key s hs).1,
    fun s hs i hi hi' u hu hc => ?_, fun s hs => ?_, fun i hi => solves h0 h1 (h2 i hi)⟩
  · change S.solution.pos (S.Y.N + j) = j
    rw [pos_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · by_cases h : S.Y.N ≤ c
    · rw [pos_of_le h]
      exact Nat.add_sub_cancel' h
    · rw [pos_of_lt (not_le.1 h)] at hc
      exact absurd hc (lt_irrefl _)
  · have h5 := h1 j hj
    simp only [entryOk, Bool.and_eq_true, Bool.not_eq_true'] at h5
    exact h5.2
  · have h6 := (key s hs).2.2 i hi hi'
    simp only [factorAt, Bool.and_eq_true] at h6
    have h8 : u.1 < S.Y.N + S.b (s + 1) := Nat.blt_eq.mp (List.all_eq_true.1 h6.1 u hu)
    change S.solution.pos u.1 < S.b (s + 1)
    by_cases h : S.Y.N ≤ u.1
    · rw [pos_of_le h]
      omega
    · rw [pos_of_lt (not_le.1 h)] at hc
      exact absurd hc (lt_irrefl _)
  · obtain ⟨h5, h6, h7⟩ := key s hs
    have h8 (i : ℕ) (hi : S.b s ≤ i) (hi' : i < S.b (s + 1)) :=
      factorAt_spec hW h6 h5 h7 hi hi'
    exact Solution.inv_of_factors (S := S.solution) (s := s) (L := S.lower) (U := S.upper)
      (by exact_mod_cast h6) (fun i l hi hi' hl hl' => (h8 i hi hi').2.2.2 l hl hl')
      (fun i _ _ => ite_eq_left rfl) (fun i k hi hk hk' => (h8 i hi (hk.trans hk')).1 k hk)
      (fun k l hl hk hk' => (h8 k (hl.trans hk.le) hk').2.1 l hk)
      (fun k hk hk' => (h8 k hk hk').2.2.1)

end SolvedData

end

end QED.FourLoop.LoopB.Passage

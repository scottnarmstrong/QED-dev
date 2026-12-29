/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.StoredMatrix
public import QED.FourLoop.Passage.PathRowTests
import Mathlib.Data.List.GetD

/-!
# Bounds and errors of a row, as tests with natural numbers

The functions of a row are `H_j = ∑ i, S j i * G_i` with the matrix `S = storedMatrix N n l`, and a
tree gives the bounds of the functions `G_i`. The tests compute with natural numbers and round up.

* `legBoundTest_sound`: the bounds of the functions of the row on one leg; `dropFactor`: the matrix
  without the factor `X` in the columns of the functions without a value at `t = 0`;
* `farBoundTest_sound`, `farExponentTest_sound`: the bounds and the exponents on a leg to infinity;
* `errorUpToRat`, `errorUpTo_eq`: the sum of the errors up to a leg as a rational number;
* `errorUpToRat_le`, `totalQ_le`: the sums of the errors, from sums of natural numbers;
* `SameNum`: rows with the same numbers have the same sums of errors.
-/

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

noncomputable section

namespace QED.FourLoop.GroupV.Rows

/-- The bound of the function `i` up to the point `x`: the tree has the pairs `(B, g)` for
`B * x ^ g`. -/
def _root_.QED.FourLoop.Passage.Leg.ITree.boundAt (L : ITree (ℕ × ℕ)) (x : ℚ) (i : ℕ) : ℚ :=
  (L.get i).1 * x ^ (L.get i).2

/-! ### The bound of a polynomial -/

/-- `∑ |c k| x ^ k`. -/
def absEval (p : List ℤ) (x : ℚ) : ℚ := p.foldr (fun c a => |(c : ℚ)| + x * a) 0

private theorem absEval_nonneg (p : List ℤ) {x : ℚ} (hx : 0 ≤ x) : 0 ≤ absEval p x := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih => exact add_nonneg (abs_nonneg _) (mul_nonneg hx ih)

/-- `taylorBound` with a fixed number of terms. -/
def taylorBoundTo (M : ℕ) (p : ℚ[X]) (a b : ℚ) : ℚ :=
  ∑ k ∈ range M, |(taylor a p).coeff k| * (b - a) ^ k

private theorem taylorBound_eq {p : ℚ[X]} {M : ℕ} (h : p.natDegree < M) (a b : ℚ) : taylorBound p a
    b = taylorBoundTo M p a b := by
  refine sum_subset (range_mono h) fun k _ hk => ?_
  rw [coeff_eq_zero_of_natDegree_lt, abs_zero, zero_mul]
  rw [natDegree_taylor]
  simpa using hk

variable {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b)

include hab in
private theorem taylorBoundTo_add_le (M : ℕ) (p q : ℚ[X]) : taylorBoundTo M (p + q) a b ≤
    taylorBoundTo M p a b + taylorBoundTo M q a b := by
  rw [taylorBoundTo, taylorBoundTo, taylorBoundTo, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (sub_nonneg.2 hab) _)

private theorem taylorBoundTo_C_mul (M : ℕ) (c : ℚ) (p : ℚ[X]) : taylorBoundTo M (C c * p) a b =
    |c| * taylorBoundTo M p a b := by
  rw [taylorBoundTo, taylorBoundTo, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [taylor_mul, taylor_C, coeff_C_mul, abs_mul, mul_assoc]

include ha hab in
private theorem taylorBoundTo_X_pow_le (M n : ℕ) : taylorBoundTo M (X ^ n : ℚ[X]) a b ≤ b ^ n := by
  have h1 : taylor a (X ^ n : ℚ[X]) = (X + C a) ^ n := by rw [taylor_pow, taylor_X]
  have h2 (k : ℕ) : (taylor a (X ^ n : ℚ[X])).coeff k = a ^ (n - k) * (n.choose k : ℚ) := by
    rw [h1, coeff_X_add_C_pow]
  have h3 : b ^ n = ∑ k ∈ range (n + 1), a ^ (n - k) * (n.choose k : ℚ) * (b - a) ^ k := by
    have := add_pow (b - a) a n
    rw [sub_add_cancel] at this
    rw [this]
    exact sum_congr rfl fun k _ => by ring
  have h0 : 0 ≤ b - a := sub_nonneg.2 hab
  have h4 (k : ℕ) : 0 ≤ a ^ (n - k) * (n.choose k : ℚ) * (b - a) ^ k := by positivity
  calc _ = ∑ k ∈ range M, a ^ (n - k) * (n.choose k : ℚ) * (b - a) ^ k := by
        refine sum_congr rfl fun k _ => ?_
        rw [h2, abs_of_nonneg (by positivity)]
    _ ≤ ∑ k ∈ range (max M (n + 1)), a ^ (n - k) * (n.choose k : ℚ) * (b - a) ^ k :=
        sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun k _ _ => h4 k
    _ = _ := by
        rw [h3]
        refine (sum_subset (range_mono (le_max_right _ _)) fun k _ hk => ?_).symm
        rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]
        simp

include ha hab in
private theorem taylorBoundTo_polL_le (M : ℕ) (p : List ℤ) (n : ℕ) :
    taylorBoundTo M (X ^ n * (polL p).map (Int.castRingHom ℚ)) a b ≤ b ^ n * absEval p b := by
  induction p generalizing n with
  | nil => simp [taylorBoundTo, absEval, polL]
  | cons c p ih =>
    have h1 : X ^ n * (polL (c :: p)).map (Int.castRingHom ℚ) =
        C (c : ℚ) * X ^ n + X ^ (n + 1) * (polL p).map (Int.castRingHom ℚ) := by
      rw [polL_cons]
      simp only [Polynomial.map_add, Polynomial.map_mul, map_X, Polynomial.map_intCast, eq_intCast,
          map_intCast]
      ring
    rw [h1]
    refine (taylorBoundTo_add_le hab M _ _).trans ?_
    rw [taylorBoundTo_C_mul]
    have h2 := mul_le_mul_of_nonneg_left (taylorBoundTo_X_pow_le ha hab M n) (abs_nonneg (c : ℚ))
    have h3 := ih (n + 1)
    have h4 : absEval (c :: p) b = |(c : ℚ)| + b * absEval p b := rfl
    rw [h4]
    refine (add_le_add h2 h3).trans (le_of_eq ?_)
    ring

/-- The bound of the entry of the matrix with the stored rows. -/
def entryBound (l : MatrixRows) (j i : ℕ) (x : ℚ) : ℚ :=
  ((l.getD j []).map fun e => if e.1 = i then absEval e.2.2 x / e.2.1 else 0).sum

include ha hab in
private theorem taylorBound_storedMatrix_le {N n : ℕ} (l : MatrixRows) (j : Fin N) (i : Fin n) :
    taylorBound (storedMatrix N n l j i) a b ≤ entryBound l j i b := by
  rw [taylorBound_eq (Nat.lt_succ_self _), storedMatrix, Matrix.of_apply, entryBound]
  generalize Nat.succ _ = M
  induction l.getD j [] with
  | nil => simp [taylorBoundTo]
  | cons e r ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (taylorBoundTo_add_le hab M _ _).trans (add_le_add ?_ ih)
    split_ifs
    · rw [taylorBoundTo_C_mul]
      have h1 := taylorBoundTo_polL_le ha hab M e.2.2 0
      rw [pow_zero, one_mul, pow_zero, one_mul] at h1
      rw [abs_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · simp [taylorBoundTo]

/-- The sum over all columns. -/
theorem sum_entryBound_le {n : ℕ} (l : MatrixRows) (j : ℕ) {x : ℚ} (hx : 0 ≤ x) {β : ℕ → ℚ}
    (hβ : ∀ i, 0 ≤ β i) :
    ∑ i : Fin n, entryBound l j i x * β i ≤ ((l.getD j []).map fun e => absEval e.2.2 x / e.2.1 * β
        e.1).sum := by
  simp only [entryBound]
  induction l.getD j [] with
  | nil => simp
  | cons e r ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    refine add_le_add ?_ ih
    have h0 : 0 ≤ absEval e.2.2 x / e.2.1 := div_nonneg (absEval_nonneg _ hx) (Nat.cast_nonneg _)
    by_cases h : e.1 < n
    · rw [sum_eq_single (⟨e.1, h⟩ : Fin n) (fun i _ hi => by
        rw [ite_eq_right fun h' => hi (Fin.ext h'.symm), zero_mul]) (by simp)]
      simp
    · rw [sum_eq_zero fun i _ => by rw [ite_eq_right fun h' => h (by rw [h']; exact i.2), zero_mul]]
      exact mul_nonneg h0 (hβ _)

/-! ### The test with natural numbers -/

/-- `absEval p (u / v) * v ^ length p`. -/
def scaledAbsEval (u v : ℕ) : List ℤ → ℕ := List.rec 0 fun c p ih =>
  Nat.add (Nat.mul c.natAbs (Nat.pow v (Nat.succ p.length))) (Nat.mul u ih)

private theorem scaledAbsEval_div {u v : ℕ} (hv : 0 < v) (p : List ℤ) : (scaledAbsEval u v p : ℚ) /
    v ^ p.length = absEval p (u / v) := by
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  induction p with
  | nil => simp [scaledAbsEval, absEval]
  | cons c p ih =>
    have h1 : scaledAbsEval u v (c :: p) = c.natAbs * v ^ (p.length + 1) + u * scaledAbsEval
        u v p := rfl
    have h2 : absEval (c :: p) (u / v) = |(c : ℚ)| + u / v * absEval p (u / v) := rfl
    rw [h1, h2, ← ih, List.length_cons]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    field_simp
    ring

/-- The bound is not negative at a point that is not negative. -/
theorem boundAt_nonneg (L : ITree (ℕ × ℕ)) {x : ℚ} (hx : 0 ≤ x) (i : ℕ) : 0 ≤ L.boundAt x i := by
  rw [ITree.boundAt]; positivity

/-- One term, rounded up, times `m`. -/
def termBound (L : ITree (ℕ × ℕ)) (u v m : ℕ) (e : ℕ × ℕ × List ℤ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul m (scaledAbsEval u v e.2.2))
      (Nat.mul (L.get e.1).1 (Nat.pow u (L.get e.1).2)))
    (Nat.mul e.2.1 (Nat.mul (Nat.pow v e.2.2.length) (Nat.pow v (L.get e.1).2))))

/-- The sum of the terms of one row. -/
def rowBound (L : ITree (ℕ × ℕ)) (u v m : ℕ) : List (ℕ × ℕ × List ℤ) → ℕ :=
  List.rec 0 fun e _ ih => Nat.add (termBound L u v m e) ih

/-- **The test of the bounds** on a leg that ends at `u / v`. -/
def legBoundTest (L : ITree (ℕ × ℕ)) (u v m : ℕ) (l : MatrixRows) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun r _ ih bs => and (Nat.ble (rowBound L u v m r) (bs.headD 0)) (ih bs.tail)) l

private theorem le_succ_div (a b : ℕ) : (a / b : ℚ) ≤ (Nat.succ (a / b) : ℕ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    rw [div_le_iff₀ hb']
    exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb).le

/-- The rounded term is a bound of the term. -/
theorem le_termBound (L : ITree (ℕ × ℕ)) {u v m : ℕ} (hv : 0 < v) (hm : 0 < m)
    (e : ℕ × ℕ × List ℤ) :
    absEval e.2.2 (u / v) / e.2.1 * L.boundAt (u / v) e.1 ≤ termBound L u v m e / m := by
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm']
  refine le_trans (le_of_eq ?_) (le_succ_div _ _)
  rw [← scaledAbsEval_div hv, ITree.boundAt]
  simp only [Nat.mul_eq, Nat.pow_eq]
  push_cast
  rw [div_pow]
  by_cases hd : (e.2.1 : ℚ) = 0
  · simp [hd]
  · field_simp

/-- The sum of the rounded terms is a bound of the sum. -/
theorem le_rowBound (L : ITree (ℕ × ℕ)) {u v m : ℕ} (hv : 0 < v) (hm : 0 < m)
    (r : List (ℕ × ℕ × List ℤ)) :
    (r.map fun e => absEval e.2.2 (u / v) / e.2.1 * L.boundAt (u / v) e.1).sum ≤ rowBound L u v
        m r / m := by
  induction r with
  | nil => simp [rowBound]
  | cons e r ih =>
    have h1 : rowBound L u v m (e :: r) = termBound L u v m e + rowBound L u v m r := rfl
    rw [List.map_cons, List.sum_cons, h1, Nat.cast_add, add_div]
    exact add_le_add (le_termBound L hv hm e) ih

/-- The test compares the sum of each row with its number in the list. -/
theorem rowBound_le {L : ITree (ℕ × ℕ)} {u v m : ℕ} {l : MatrixRows} {bs : List ℕ}
    (h : legBoundTest L u v m l bs = true)
    (j : ℕ) : rowBound L u v m (l.getD j []) ≤ bs.getD j 0 := by
  induction l generalizing bs j with
  | nil => simp [rowBound]
  | cons r l ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    cases bs with
    | nil =>
      cases j with
      | zero => exact Nat.le_of_ble_eq_true h1
      | succ j => simpa using ih h2 j
    | cons b bs =>
      cases j with
      | zero => exact Nat.le_of_ble_eq_true h1
      | succ j => simpa using ih h2 j

/-- **The hypotheses `hB` of `RowFromZeroTests` and `RowToInfinityTests` on one leg**, from
    the test. -/
theorem legBoundTest_sound {N n : ℕ} {L : ITree (ℕ × ℕ)} {u v m : ℕ} {l : MatrixRows} {bs : List ℕ}
    (h : legBoundTest L u v m l bs = true) (hv : 0 < v) (hm : 0 < m) {a : ℚ} (ha : 0 ≤ a)
        (hab : a ≤ u / v)
    (j : Fin N) : ∑ i : Fin n, taylorBound (storedMatrix N n l j i) a (u / v) * L.boundAt (u / v) i
        ≤ bs.getD j 0 / m := by
  have hx : (0 : ℚ) ≤ u / v := by positivity
  calc _ ≤ ∑ i : Fin n, entryBound l j i (u / v) * L.boundAt (u / v) i := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (taylorBound_storedMatrix_le ha hab l j i)
            (boundAt_nonneg L hx i)
    _ ≤ _ := sum_entryBound_le l j hx (boundAt_nonneg L hx)
    _ ≤ _ := le_rowBound L hv hm _
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast rowBound_le h j) (Nat.cast_nonneg _)

/-! ### Functions without a value at `t = 0` -/

/-- The matrix without the factor `X` in the columns `i` with `(L.get i).2 = 1`. -/
def dropFactor (L : ITree (ℕ × ℕ)) (l : MatrixRows) : MatrixRows :=
  l.map fun r => r.map fun e => (e.1, e.2.1, bif Nat.beq (L.get e.1).2 0 then e.2.2 else e.2.2.tail)

/-- The test: the exponents are `0` or `1`, and where they are `1` the first coefficients vanish. -/
def dropFactorTest (L : ITree (ℕ × ℕ)) (l : MatrixRows) : Bool :=
  l.all fun r => r.all fun e => or (Nat.beq (L.get e.1).2 0)
    (and (Nat.beq (L.get e.1).2 1) (decide (e.2.2.headD 0 = 0)))

/-- **The hypothesis `hS` of `RowFromZeroTests`.** -/
theorem storedMatrix_eq_mul_dropFactor {N n : ℕ} {L : ITree (ℕ × ℕ)} {l : MatrixRows}
    (h : dropFactorTest L l = true) (j : Fin N) (i : Fin n) :
    storedMatrix N n l j i = X ^ (L.get i).2 * storedMatrix N n (dropFactor L l) j i := by
  have h1 : (dropFactor L l).getD j [] = (l.getD j []).map fun e =>
      (e.1, e.2.1, bif Nat.beq (L.get e.1).2 0 then e.2.2 else e.2.2.tail) := by
    rw [dropFactor, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases l[(j : ℕ)]? <;> rfl
  have h2 : ∀ e ∈ l.getD j [], or (Nat.beq (L.get e.1).2 0)
      (and (Nat.beq (L.get e.1).2 1) (decide (e.2.2.headD 0 = 0))) = true := by
    intro e he
    have hj : l.getD j [] ∈ l := by
      rcases lt_or_ge (j : ℕ) l.length with h2 | h2
      · rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem _
      · rw [List.getD_eq_default _ _ h2] at he; simp at he
    exact List.all_eq_true.1 (List.all_eq_true.1 h _ hj) e he
  rw [storedMatrix, storedMatrix, Matrix.of_apply, Matrix.of_apply, h1, List.map_map]
  generalize l.getD j [] = r at h2
  induction r with
  | nil => simp
  | cons e r ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add,
      ← ih fun e he => h2 e (List.mem_cons_of_mem _ he)]
    congr 1
    have h3 := h2 e List.mem_cons_self
    rw [Function.comp_apply]
    dsimp only
    split_ifs with h4
    · rw [← h4]
      rcases (Bool.or_eq_true _ _).mp h3 with h5 | h5
      · rw [h5, Nat.eq_of_beq_eq_true h5, pow_zero, one_mul, Bool.cond_true]
      · obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).mp h5
        have h6 := of_decide_eq_true h6
        rw [Nat.eq_of_beq_eq_true h5, pow_one]
        change _ = X * (C _ * Polynomial.map _ (polL e.2.2.tail))
        cases h7 : e.2.2 with
        | nil => simp [polL]
        | cons c p =>
          rw [h7] at h6
          have h6 : c = 0 := h6
          rw [h6, polL_cons, List.tail_cons]
          simp only [Polynomial.map_mul, map_X, map_zero, zero_add]
          ring
    · rw [mul_zero]

/-! ### The last leg -/

/-- **The hypothesis `hB'` of `RowToInfinityTests`** from the test at the point `1`, for a matrix
    of numbers. -/
theorem farBoundTest_sound {N n : ℕ} {L : ITree (ℕ × ℕ)} {m : ℕ} {l : MatrixRows} {bs : List ℕ}
    (h : legBoundTest L 1 1 m l bs = true) (hm : 0 < m) (j : Fin N) :
    ∑ i : Fin n, |constEntry l j i| * ((L.get i).1 : ℚ) ≤ bs.getD j 0 / m := by
  have h1 (i : ℕ) : ((L.get i).1 : ℚ) = L.boundAt 1 i := by simp [ITree.boundAt]
  have h2 (i : ℕ) : |constEntry l j i| ≤ entryBound l j i 1 := by
    rw [constEntry, entryBound]
    generalize l.getD j [] = r
    induction r with
    | nil => simp
    | cons e r ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      split_ifs
      · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) e.2.1)]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        cases e.2.2 with
        | nil => simp [absEval]
        | cons c p =>
          have h3 : absEval (c :: p) 1 = |(c : ℚ)| + 1 * absEval p 1 := rfl
          rw [h3]
          have := absEval_nonneg p zero_le_one
          simp only [List.getD_cons_zero]
          linarith
      · simp
  have h3 := le_rowBound L (u := 1) (v := 1) one_pos hm (l.getD j [])
  rw [Nat.cast_one, div_one] at h3
  calc _ ≤ ∑ i : Fin n, entryBound l j i 1 * L.boundAt 1 i := sum_le_sum fun i _ => by
        rw [h1]; exact mul_le_mul_of_nonneg_right (h2 i) (boundAt_nonneg L zero_le_one i)
    _ ≤ _ := sum_entryBound_le l j zero_le_one (boundAt_nonneg L zero_le_one)
    _ ≤ _ := h3
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast rowBound_le h j) (Nat.cast_nonneg _)

/-- The test of the exponents of the last leg. -/
def farExponentTest (L : ITree (ℕ × ℕ)) (l : MatrixRows) : List ℤ → Bool :=
  List.rec (motive := fun _ => List ℤ → Bool) (fun _ => true)
    (fun r _ ih as => and (r.all fun e => decide (((L.get e.1).2 : ℤ) ≤ as.headD 0)) (ih as.tail)) l

/-- **The hypothesis `hA` of `RowToInfinityTests`.** -/
theorem farExponentTest_sound {N n : ℕ} {L : ITree (ℕ × ℕ)} {l : MatrixRows} {as : List ℤ}
    (h : farExponentTest L l as = true)
    (j : Fin N) (i : Fin n) (hi : constEntry l j i ≠ 0) : ((L.get i).2 : ℤ) ≤ as.getD j 0 := by
  have key : ∀ (l : MatrixRows) (as : List ℤ) (j : ℕ), farExponentTest L l as = true → ∀ e ∈
      l.getD j [],
      ((L.get e.1).2 : ℤ) ≤ as.getD j 0 := by
    intro l
    induction l with
    | nil => intro as j _ e he; simp at he
    | cons r l ih =>
      intro as j h e he
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      cases j with
      | zero =>
        have := of_decide_eq_true (List.all_eq_true.1 h1 e he)
        cases as <;> simpa using this
      | succ j =>
        have := ih _ j h2 e he
        cases as <;> simpa using this
  have h1 : ∃ e ∈ l.getD j [], e.1 = i := by
    by_contra h2
    push Not at h2
    refine hi ?_
    rw [constEntry]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rw [ite_eq_right (h2 e he)]
  obtain ⟨e, he, h2⟩ := h1
  rw [← h2]
  exact key l as j h e he

/-! ### The sum of the errors -/

/-- **The errors of the legs `0, …, n`** of a stored row and of the joints between them. -/
def errorUpToRat (D : Stored) (N n : ℕ) : ℚ := ((List.range n).map fun k =>
  D.e k * D.bsum N k * (D.x (k + 1) - D.x k) + D.d (k + 1)).sum + D.e n * D.bsum N n *
      (D.x (n + 1) - D.x n)

/-- The sum of the errors is this rational number. -/
theorem errorUpTo_eq (D : Stored) (N n : ℕ) : errorUpTo (D.row N) n = errorUpToRat D N n := by
  have h (k : ℕ) : (D.row N).ε k ⬝ᵥ (D.row N).B k = ((D.e k * D.bsum N k : ℚ) : ℝ) := by
    change ∑ s : Ord (fun _ : Fin N => 0), (D.e k : ℝ) * (D.b k s.1 : ℝ) = _
    rw [← mul_sum, Stored.sum_ord fun i => (D.b k i : ℝ), Stored.bsum, Rat.cast_mul,
        Stored.cast_sum_map]
  rw [errorUpTo, errorUpToRat, Stored.sum_range_list]
  simp only [h]
  push_cast
  rw [List.map_map]
  simp only [Function.comp_def]
  push_cast
  rfl

/-- The numbers of a stored row, without the blocks. -/
def numbersRow (K : ℕ) (pts : List (ℕ × ℕ)) (bs : List (List ℕ)) (as : List ℤ)
    (eps del : List ℕ) (E Z : ℕ) :
    Stored := ⟨[], List.replicate K [], [], [], pts, bs, as, eps, del, E, Z⟩

/-- Two rows with the same numbers. -/
structure SameNum (D D' : Stored) : Prop where
  K : D.K = D'.K
  pts : D.pts = D'.pts
  bs : D.bs = D'.bs
  as : D.as = D'.as
  eps : D.eps = D'.eps
  del : D.del = D'.del
  E : D.E = D'.E
  Z : D.Z = D'.Z

/-- Rows with the same numbers have the same sum of errors up to a leg. -/
theorem SameNum.errorUpToRat {D D' : Stored} (h : SameNum D D') (N n : ℕ) : errorUpToRat D N n =
    errorUpToRat D' N n := by
  simp only [Rows.errorUpToRat, Stored.e, Stored.d, Stored.x, Stored.pt, Stored.bsum,
    show Stored.b D = Stored.b D' from by funext k i; rw [Stored.b, Stored.b, h.bs, h.Z],
    h.pts, h.eps, h.del, h.E]

/-- Rows with the same numbers have the same sum of all errors. -/
theorem SameNum.totalQ {D D' : Stored} (h : SameNum D D') (N : ℕ) : D.totalQ N = D'.totalQ N := by
  simp only [Stored.totalQ, Stored.e, Stored.d, Stored.x, Stored.pt, Stored.bsum,
    show Stored.b D = Stored.b D' from by funext k i; rw [Stored.b, Stored.b, h.bs, h.Z],
    h.K, h.pts, h.eps, h.del, h.E]

/-- The sum of the bounds on the leg `k`, from a list of numbers. -/
def legBoundSum (D : Stored) (k : ℕ) : ℚ := ((D.bs.getD k []).foldr Nat.add 0 : ℕ) / 2 ^ D.Z

/-- There are `N` bounds on each of the first `n` legs. -/
def lengthTest (D : Stored) (N n : ℕ) : Bool := allBelow
    (fun k => Nat.beq (D.bs.getD k []).length N) n

private theorem bsum_eq_legBoundSum {D : Stored} {N n k : ℕ} (h : lengthTest D N n = true)
    (hk : k < n) : D.bsum N k = legBoundSum D k := by
  have h1 : (D.bs.getD k []).length = N := Nat.eq_of_beq_eq_true (allBelow_sound h k hk)
  have h2 : (List.range N).map (D.b k) = (D.bs.getD k []).map fun x : ℕ => (x : ℚ) / 2 ^ D.Z := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_map, h1]) fun
        i h2 h3 => ?_
    rw [List.length_map] at h3
    rw [List.getElem_map, List.getElem_map, List.getElem_range, Stored.b,
        List.getD_eq_getElem _ _ h3]
  rw [Stored.bsum, h2, legBoundSum]
  generalize D.bs.getD k [] = l
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.foldr_cons, Nat.add_eq, Nat.cast_add, add_div]

/-- The sum of the errors up to the leg `n`. -/
def errorSum (D : Stored) (n : ℕ) : ℚ := ((List.range n).map fun k =>
  D.e k * legBoundSum D k * (D.x (k + 1) - D.x k) + D.d (k + 1)).sum + D.e n * legBoundSum D n *
      (D.x (n + 1) - D.x n)

/-- The sum of all errors. -/
def totalSum (D : Stored) : ℚ := D.d 0 + ((List.range D.K).map fun k =>
  D.e k * legBoundSum D k * (D.x (k + 1) - D.x k) + D.d (k + 1)).sum + D.e D.K * legBoundSum D
      D.K / D.x D.K

/-- **The sum of the errors up to a leg**, from the test with sums of natural numbers. -/
theorem errorUpToRat_le {D : Stored} {N n : ℕ} {ε : ℚ} (h : lengthTest D N (n + 1) = true)
    (h1 : errorSum D n ≤ ε) : errorUpToRat D N n ≤ ε := by
  refine le_of_eq_of_le ?_ h1
  rw [errorUpToRat, errorSum, bsum_eq_legBoundSum h (Nat.lt_succ_self n)]
  congr 2
  exact List.map_congr_left fun k hk => by
    rw [bsum_eq_legBoundSum h (Nat.lt_succ_of_lt (List.mem_range.1 hk))]

/-- **The sum of all errors**, from the test with sums of natural numbers. -/
theorem totalQ_le {D : Stored} {N : ℕ} {ε : ℚ} (h : lengthTest D N (D.K + 1) = true)
    (h1 : totalSum D ≤ ε) : D.totalQ N ≤ ε := by
  refine le_of_eq_of_le ?_ h1
  rw [Stored.totalQ, totalSum, bsum_eq_legBoundSum h (Nat.lt_succ_self _)]
  congr 3
  exact List.map_congr_left fun k hk => by
    rw [bsum_eq_legBoundSum h (Nat.lt_succ_of_lt (List.mem_range.1 hk))]

end QED.FourLoop.GroupV.Rows

end

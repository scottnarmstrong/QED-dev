/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.MatrixTest
public import QED.FourLoop.Passage.RowStored

/-!
# The coefficients of the system between stored rows

The factor `c i` and the coefficients `M i j` of `MatrixTest` belong to the differential equations
    of
the functions: with the denominators `U j` of the rows, `h i` of the functions and `t = 1 - z`

`M i j * (E i (t) * h j * U j) = -2 z * h i * m i j (t) * (c i * U (N + i))`,

where `E i` is the factor of the derivative of the function `i` and `m i j` the coefficient of the
function `j`. The test compares both sides at `z = 2 ^ v`, as in `MatrixTest`. The values at
`1 - 2 ^ v` are computed with natural numbers (`flipPart`).

* `limitDenominator`: the denominator of a row at `d = 4`, and its value and size.
* `checkDenominators`, `checkAllPresent`, `checkSlopes`: the tests.
* `coefficients_of_checks`: what they give. The factor is not zero, `M i j` is zero for the rows `j`
  that do not belong to a function, and the identity above holds.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open Polynomial QED.Algebra.RatCert.Replay QED.FourLoop.Passage QED.FourLoop.Passage.Leg

open QED.Algebra.RowCert (Pol2 ev)

/-! ### The denominators -/

/-- The value of a polynomial with natural coefficients at `z = 2 ^ v` and `d = 4`. -/
noncomputable def valueAtZero (v : ℕ) (p : ShortPoly) : ℕ := ShortPoly.rec 0 (fun r i j _ s =>
  Nat.rec (Nat.add (Nat.shiftLeft r (Nat.mul v i)) s) (fun _ _ => s) j) p

private theorem coeff_zero_cons (r i j : ℕ) (l : ShortPoly) : (ShortPoly.c r i j l).pol.coeff 0 =
    (if j = 0 then (r : ℤ[X]) * X ^ i else 0) + l.pol.coeff 0 := by
  rw [ShortPoly.pol, coeff_add]
  congr 1
  cases j with
  | zero =>
    rw [pow_zero, mul_one, QED.Algebra.RowCert.px, ← C_pow, ← map_natCast (C : ℤ[X] →+* Pol2),
      ← C_mul, coeff_C_zero]
    rfl
  | succ j =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc, QED.Algebra.RowCert.py, coeff_mul_X_zero]
    rfl

private theorem valueAtZero_cons (v r i j : ℕ) (l : ShortPoly) : valueAtZero v (.c r i j l) =
    (if j = 0 then r * 2 ^ (v * i) else 0) + valueAtZero v l := by
  cases j with
  | zero => exact congrArg (· + valueAtZero v l) (Nat.shiftLeft_eq _ _)
  | succ j => exact (Nat.zero_add _).symm

/-- `valueAtZero` is the value at `z = 2 ^ v` and `d = 4`. -/
theorem eval_coeff_zero (v : ℕ) : ∀ p : ShortPoly,
    (p.pol.coeff 0).eval (2 ^ v : ℤ) = valueAtZero v p
  | .z => by simp [ShortPoly.pol, valueAtZero]
  | .c r i j l => by
    rw [coeff_zero_cons, valueAtZero_cons, eval_add, eval_coeff_zero v l]
    split_ifs <;> simp [pow_mul]

/-- The size of a polynomial with natural coefficients at `d = 4`. -/
theorem size_coeff_zero : ∀ p : ShortPoly, Size (p.pol.coeff 0) (valueAtZero 0 p)
  | .z => by simpa [ShortPoly.pol, valueAtZero] using size_C 0
  | .c r i j l => by
    rw [coeff_zero_cons, valueAtZero_cons]
    refine Size.add ?_ (size_coeff_zero l)
    split_ifs
    · simpa using (size_C r).mul (size_X.pow i)
    · simpa using size_C 0

/-- The product of `K` and the powers `E` of the numbers `x f`, `f < n`, other than `i₀`. -/
noncomputable def powerProduct (x : ℕ → ℤ) (i₀ K E n : ℕ) : ℤ :=
  Nat.rec (Int.ofNat K) (fun f s => cif Nat.beq f i₀ then s else
    Nat.rec s (fun _ s => Int.mul (x f) s) (bitField E (Nat.mul 5 f) 5)) n

/-- `powerProduct` is the product of the powers of the factors except the factor `i₀`. -/
theorem powerProduct_eq (x : ℕ → ℤ) (i₀ K E : ℕ) : ∀ n, powerProduct x i₀ K E n =
    K * ∏ f ∈ (Finset.range n).erase i₀, x f ^ factorPower E f
  | 0 => by simp [powerProduct]
  | n + 1 => by
    have h (s : ℤ) : ∀ k, (Nat.rec s (fun _ s => Int.mul (x n) s) k : ℤ) = x n ^ k * s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ']; exact (congrArg _ ih).trans (mul_assoc _ _ _).symm
    have h1 : bitField E (Nat.mul 5 n) 5 = factorPower E n := by
      rw [factorPower, show (32 : ℕ) = 2 ^ 5 from rfl, ← pow_mul]
      exact congrArg (· % 2 ^ 5) (Nat.shiftRight_eq_div_pow E (5 * n))
    have h2 : powerProduct x i₀ K E (n + 1) = cif Nat.beq n i₀ then powerProduct x i₀ K E n else
      Nat.rec (powerProduct x i₀ K E n) (fun _ s => Int.mul (x n) s) (bitField E (Nat.mul 5 n) 5) :=
        rfl
    rw [h2, cif_eq, h, h1, powerProduct_eq x i₀ K E n, Finset.range_add_one]
    split_ifs with h3
    · rw [← Nat.eq_of_beq_eq_true h3, Finset.erase_insert_eq_erase]
    · have h4 : n ≠ i₀ := fun h4 => h3 (by rw [h4]; exact Nat.beq_refl _)
      rw [Finset.erase_insert_of_ne h4,
        Finset.prod_insert (by simp)]
      ring

/-- The denominator of a row of limits. -/
noncomputable def limitDenominator (Fs : ℕ → Factor) (i₀ : ℕ) (r : LimitRow) : ℤ[X] :=
  denominatorPoly Fs i₀ r.K r.E

/-- The value of a factor at `z = 2 ^ v` and `d = 4`. -/
noncomputable def factorValueAt (Fs : ℕ → Factor) (v f : ℕ) : ℤ :=
  Factor.rec (fun p n _ _ => withDifference (valueAtZero v p) (valueAtZero v n) fun x => x) (Fs f)

/-- The sum of the absolute values of the coefficients of a factor at `d = 4`. -/
noncomputable def factorCoefficients (Fs : ℕ → Factor) (f : ℕ) : ℤ :=
  Factor.rec (fun p n _ _ => Int.ofNat (Nat.add (valueAtZero 0 p) (valueAtZero 0 n))) (Fs f)

/-- `factorValueAt` is the value of the factor. -/
theorem factorValueAt_eq (Fs : ℕ → Factor) (v f : ℕ) :
    factorValueAt Fs v f = ((Fs f).pol.coeff 0).eval (2 ^ v : ℤ) := by
  rw [Factor.pol, coeff_sub, eval_sub, eval_coeff_zero, eval_coeff_zero]
  exact withDifference_eq (valueAtZero v (Fs f).p) (valueAtZero v (Fs f).n) fun x => x

/-- The value of the denominator of a row at `2 ^ v`. -/
theorem eval_limitDenominator (Fs : ℕ → Factor) (i₀ v : ℕ) (r : LimitRow) :
    (limitDenominator Fs i₀ r).eval (2 ^ v : ℤ) =
      powerProduct (factorValueAt Fs v) i₀ r.K r.E 64 := by
  rw [powerProduct_eq, limitDenominator, denominatorPoly, eval_mul, eval_natCast, eval_prod]
  simp only [eval_pow, factorValueAt_eq]

/-- The size of the denominator of a row. -/
theorem size_limitDenominator (Fs : ℕ → Factor) (i₀ : ℕ) (r : LimitRow) {b : ℕ}
    (h : powerProduct (factorCoefficients Fs) i₀ r.K r.E 64 = b) : Size (limitDenominator Fs i₀ r)
        b := by
  have h1 (f : ℕ) : factorCoefficients Fs f = ((valueAtZero 0 (Fs f).p + valueAtZero 0 (Fs f).n :
      ℕ) : ℤ) :=
    rfl
  have h2 (f : ℕ) : Size ((Fs f).pol.coeff 0) (valueAtZero 0 (Fs f).p + valueAtZero 0 (Fs f).n) :=
      by
    rw [Factor.pol, coeff_sub, sub_eq_add_neg]
    exact (size_coeff_zero _).add (size_coeff_zero _).neg
  rw [powerProduct_eq] at h
  simp only [h1] at h
  have h3 : r.K * ∏ f ∈ (Finset.range 64).erase i₀,
      (valueAtZero 0 (Fs f).p + valueAtZero 0 (Fs f).n) ^ factorPower r.E f = b := by
    exact_mod_cast h
  have h4 (t : Finset ℕ) : Size (∏ f ∈ t, (Fs f).pol.coeff 0 ^ factorPower r.E f)
      (∏ f ∈ t, (valueAtZero 0 (Fs f).p + valueAtZero 0 (Fs f).n) ^ factorPower r.E f) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using size_C 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact ((h2 a).pow _).mul ih
  rw [← h3, limitDenominator, denominatorPoly]
  exact Size.mul (by simpa using size_C r.K) (h4 _)

/-! ### The columns of a row -/

/-- The columns of the entries increase and are less than `N`. -/
noncomputable def checkRowColumns (N : ℕ) (q : LimitRow) : Bool := allBelow q.n fun p =>
  Nat.blt (q.column p) N && (Nat.ble q.n (Nat.succ p) || Nat.blt (q.column p) (q.column (Nat.succ
      p)))

/-- The columns of an accepted row are below `N`. -/
theorem column_lt_of_check {N : ℕ} {q : LimitRow} (h : checkRowColumns N q = true) (p : ℕ)
    (hp : p < q.n) : q.column p < N := by
  have h1 := allBelow_eq h p hp
  rw [Bool.and_eq_true, Nat.blt_eq] at h1
  exact h1.1

/-- Later entries of an accepted row are in later columns. -/
theorem column_lt_column {N : ℕ} {q : LimitRow} (h : checkRowColumns N q = true) {p : ℕ} :
    ∀ {p' : ℕ}, p < p' → p' < q.n → q.column p < q.column p'
  | 0, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | p' + 1, h1, h2 => by
    have h3 := allBelow_eq h p' (by omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h3
    have h4 := h3.2.resolve_left (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h5 | rfl
    · exact (column_lt_column h h5 (by omega)).trans h4
    · exact h4

/-- The numerator in the column of an entry is this entry. -/
theorem numerator_column {N : ℕ} {q : LimitRow} (h : checkRowColumns N q = true) {p : ℕ}
    (hp : p < q.n) : q.numerator (q.column p) = q.entry p := by
  rw [LimitRow.numerator, Finset.sum_eq_single p]
  · simp
  · intro p' hp' h1
    rw [ite_eq_right]
    intro h2
    rcases Nat.lt_or_gt_of_ne h1 with h3 | h3
    · exact absurd h2 (column_lt_column h h3 hp).ne
    · exact absurd h2 (column_lt_column h h3 (Finset.mem_range.1 hp')).ne'
  · exact fun h1 => absurd (Finset.mem_range.2 hp) h1

/-- The numerator is zero in a column without an entry. -/
theorem numerator_eq_zero {q : LimitRow} {k : ℕ} (h : ∀ p < q.n, q.column p ≠ k) :
    q.numerator k = 0 :=
  Finset.sum_eq_zero fun p hp => ite_eq_right (h p (Finset.mem_range.1 hp))

/-- The number with the bits at the columns of a row. -/
noncomputable def columnMask (q : LimitRow) : ℕ :=
  Nat.rec 0 (fun p s => Nat.lor s (twoPow (q.column p))) q.n

/-- A bit of the mask belongs to an entry. -/
theorem exists_column_of_mask {q : LimitRow} {j : ℕ} (h : (columnMask q).testBit j = true) :
    ∃ p < q.n, q.column p = j := by
  have h1 : ∀ n, (Nat.rec 0 (fun p s => Nat.lor s (twoPow (q.column p))) n : ℕ).testBit j = true →
      ∃ p < n, q.column p = j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h2
      have h3 := (Nat.testBit_or _ (2 ^ q.column n) j).symm.trans h2
      rw [Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · obtain ⟨p, hp, h4⟩ := ih h3
        exact ⟨p, by omega, h4⟩
      · exact ⟨n, by omega, by simpa [Nat.testBit_two_pow] using h3⟩
  exact h1 _ h

/-- The entries of the column `j` of the system belong to stored coefficients: the numbers in the
tree are those of `columnMask`. -/
noncomputable def checkPresent (T : LookupTree ℤ) (j : ℕ) (l : List (ℕ × List (List ℤ))) : Bool :=
  List.rec true (fun q _ s => cif Nat.beq (Nat.mod (Nat.shiftRight (Int.toNat (T.get 0 q.1)) j) 2) 1
    then s else false) l

/-- A coefficient without a place in the row is zero. -/
theorem entL_eq_nil {T : LookupTree ℤ} {i j : ℕ} {q : LimitRow} (hT : T.get 0 i = columnMask q)
    (hj : ∀ p < q.n, q.column p ≠ j) : ∀ {l : List (ℕ × List (List ℤ))},
      checkPresent T j l = true → entL i l = []
  | [], _ => rfl
  | a :: l, h => by
    have h1 : (cif Nat.beq (Nat.mod (Nat.shiftRight (Int.toNat (T.get 0 a.1)) j) 2) 1
      then checkPresent T j l else false) = true := h
    rw [cif_eq] at h1
    split_ifs at h1 with h2
    change (bif Nat.beq a.1 i then a.2.getD 0 [] else entL i l) = []
    have h3 : Nat.beq a.1 i = false := by
      refine Bool.eq_false_iff.2 fun h4 => ?_
      rw [Nat.eq_of_beq_eq_true h4, hT, Int.toNat_natCast] at h2
      obtain ⟨p, hp, h5⟩ := exists_column_of_mask (q := q) (j := j) (by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow]
        exact Nat.eq_of_beq_eq_true h2)
      exact hj p hp h5
    rw [h3, Bool.cond_false]
    exact entL_eq_nil hT hj h1

/-! ### The coefficients -/

/-- An integer, computed before it is used. -/
noncomputable def withInt {α : Type} (x : ℤ) (f : ℤ → α) : α :=
  Int.rec (fun n => evalFirst n fun n => f (Int.ofNat n))
    (fun n => evalFirst n fun n => f (Int.negSucc n)) x

/-- `withInt` does not change the value. -/
theorem withInt_eq {α : Type} (x : ℤ) (f : ℤ → α) : withInt x f = f x := by
  cases x with
  | ofNat n => exact evalFirst_eq n fun n => f (Int.ofNat n)
  | negSucc n => exact evalFirst_eq n fun n => f (Int.negSucc n)

/-- The positive part and the negative part of the value of a list of coefficients at `-Y`, in
natural numbers. -/
noncomputable def flipPart (Y : ℕ) (l : List ℤ) : Bool → ℕ :=
  List.rec (fun _ => 0) (fun c _ ih b => Nat.add
    (Int.rec (fun n => cif b then n else 0) (fun n => cif b then 0 else Nat.succ n) c)
    (Nat.mul Y (ih (cif b then false else true)))) l

/-- The difference of the two parts is the value at `-Y`. -/
theorem flipPart_sub (Y : ℕ) : ∀ l : List ℤ,
    (flipPart Y l true : ℤ) - flipPart Y l false = (polL l).eval (-Y : ℤ)
  | [] => by simp [flipPart]
  | c :: l => by
    rw [polL_cons, eval_add, eval_C, eval_mul, eval_X, ← flipPart_sub Y l]
    have h1 (b : Bool) : flipPart Y (c :: l) b =
      Int.rec (fun n => cif b then n else 0) (fun n => cif b then 0 else Nat.succ n) c +
        Y * flipPart Y l (cif b then false else true) := rfl
    rw [h1, h1]
    cases c with
    | ofNat n =>
      push_cast [Int.ofNat_eq_natCast]
      ring
    | negSucc n =>
      push_cast [Int.negSucc_eq]
      ring

/-- **The test of the coefficients of one slope** at `z = 2 ^ v`, with `y = 2 ^ v - 1`: `lead` is
the leading polynomial, `di` the integer of the slope, `u` the value of its denominator, and the
tree has the values of the denominators of the other rows. -/
noncomputable def checkCoefficients (v L b y : ℕ) (T : LookupTree ℤ) (den : ℕ → ℕ)
    (m : ℕ → List ℤ) (lead : List ℤ) (di : ℕ) (u : ℤ) (q : LimitRow) : Bool :=
  withRow q fun q =>
  evalFirst (limitEntrySize q q.n) fun a =>
  evalFirst (flipSize lead) fun f =>
  withDifference (flipPart y lead true) (flipPart y lead false) fun e =>
  withDifference (q.packed v L q.n) (q.offset v q.n) fun c =>
  withInt (Int.mul (Int.mul (Int.mul (Int.negSucc (Nat.pred (Nat.mul 2 (twoPow v)))) (Int.ofNat
      di)) c)
    u) fun g =>
  cif Int.beq' c 0 then false else allBelow q.n fun p =>
    evalFirst (q.column p) fun j =>
    withDifference (q.packed v L p) (q.offset v p) fun x =>
    withDifference (flipPart y (m j) true) (flipPart y (m j) false) fun r =>
    Int.beq' (Int.mul x (Int.mul (Int.mul e (Int.ofNat (den j))) (T.get 0 j)))
        (Int.mul g r) &&
      Nat.blt (Nat.add (Nat.mul (limitEntrySize q p) (Nat.mul (Nat.mul f (den j)) b))
        (Nat.mul (Nat.mul (Nat.mul 2 di) (flipSize (m j))) (Nat.mul a b))) (twoPow v)

/-- **An accepted coefficient**, as an identity of polynomials in `z`. -/
theorem coefficient_of_check {v L b di y : ℕ} (hy : (y : ℤ) = 2 ^ v - 1) {T : LookupTree ℤ}
    {den : ℕ → ℕ} {m : ℕ → List ℤ} {lead : List ℤ} {q : LimitRow} {U₀ : ℤ[X]} {U : ℕ → ℤ[X]}
    (hv : 0 < v)
    (hq : ∀ p ≤ q.n, 0 < q.width p ∧ q.width p ≤ v ∧ q.places p ≤ 2 ^ L)
    (hU₀ : Size U₀ b) (hU : ∀ p < q.n, Size (U (q.column p)) b)
    (hT : ∀ p < q.n, T.get 0 (q.column p) = (U (q.column p)).eval (2 ^ v))
    (h : checkCoefficients v L b y T den m lead di (U₀.eval (2 ^ v)) q = true) :
    q.entry q.n ≠ 0 ∧ ∀ p < q.n, q.entry p * ((polL lead).comp (1 - X) *
      (den (q.column p) : ℤ[X]) * U (q.column p)) =
        -2 * X * (di : ℤ[X]) * (polL (m (q.column p))).comp (1 - X) * (q.entry q.n * U₀) := by
  simp only [checkCoefficients, withRow_eq, evalFirst_eq, withInt_eq, withDifference_eq,
    cif_eq] at h
  rw [← q.eval_entry _ hv (hq _ le_rfl).2.1 (hq _ le_rfl).2.2] at h
  split_ifs at h with h0
  refine ⟨fun h1 => h0 (by rw [h1, eval_zero]; rfl), fun p hp => ?_⟩
  have h2 := allBelow_eq h p hp
  rw [Bool.and_eq_true, Int.beq'_eq, Nat.blt_eq, hT p hp, flipPart_sub, flipPart_sub, hy,
    neg_sub,
    ← q.eval_entry _ hv (hq p hp.le).2.1 (hq p hp.le).2.2] at h2
  have hn (n : ℕ) : Size (n : ℤ[X]) n := by simpa using size_C n
  have h3 : Size (-2 * X : ℤ[X]) 2 := by simpa using (size_C (-2)).mul size_X
  refine eq_of_eval_two_pow
    ((size_limitEntry q p (hq p hp.le).1).mul (((size_flip lead).mul (hn _)).mul (hU p hp)))
    (((h3.mul (hn di)).mul (size_flip _)).mul ((size_limitEntry q q.n (hq _ le_rfl).1).mul hU₀))
        h2.2 ?_
  have h4 : Int.negSucc (Nat.pred (Nat.mul 2 (twoPow v))) = -2 * 2 ^ v := by
    have h5 : 0 < 2 ^ v := Nat.two_pow_pos v
    change Int.negSucc (2 * 2 ^ v - 1) = _
    rw [Int.negSucc_eq, Nat.cast_sub (by omega)]
    push_cast
    ring
  have h5 := h2.1
  simp only [Int.mul_def, h4, Int.ofNat_eq_natCast] at h5
  simp only [eval_mul, eval_comp, eval_sub, eval_one, eval_X, eval_natCast, eval_neg, eval_ofNat]
  linear_combination h5

/-- The numbers of the denominators, for a tree. -/
noncomputable def denominatorValue (Fs : ℕ → Factor) (i₀ v : ℕ) (r : LimitRow) : ℤ :=
  powerProduct (factorValueAt Fs v) i₀ r.K r.E 64

/-- The coefficients of the denominators of the rows below `N` are bounded by `b`. -/
noncomputable def checkDenominators (N b : ℕ) (Fs : ℕ → Factor) (i₀ : ℕ) (R : ℕ → LimitRow) : Bool
    :=
  allBelow N fun i => Nat.ble (Int.toNat (powerProduct (factorCoefficients Fs) i₀ (R i).K (R i).E
      64)) b

/-- Each coefficient of the system is stored. -/
noncomputable def checkAllPresent (n D : ℕ) (ent : ℕ → List (ℕ × List (List ℤ)))
    (Q : ℕ → LimitRow) : Bool :=
  withTree n (fun i => columnMask (Q i)) (fun _ => 0) D 1 0 fun T =>
    allBelow n fun j => checkPresent T j (ent j)

/-- **The test of the coefficients** for the slopes `i₁, …, i₁ + m - 1`. -/
noncomputable def checkSlopes (N n v L b D i₁ m : ℕ) (Fs : ℕ → Factor) (i₀ : ℕ) (den : ℕ → ℕ)
    (lead : ℕ → List ℤ) (ent : ℕ → List (ℕ × List (List ℤ))) (R Q : ℕ → LimitRow) : Bool :=
  withTree N (fun j => Int.toNat (denominatorValue Fs i₀ v (R j)))
    (fun j => Int.toNat (Int.neg (denominatorValue Fs i₀ v (R j)))) D 1 0 fun T =>
    evalFirst (Nat.pred (twoPow v)) fun y =>
    allBelow m fun i' => evalFirst (Nat.add i₁ i') fun i => checkRowColumns n (Q i) &&
      checkCoefficients v L b y T den (fun j => entL i (ent j)) (lead i) (den i)
        (denominatorValue Fs i₀ v (R (Nat.add N i))) (Q i)

/-- **The fields `factor_ne`, `coefficient` and `relation`.** -/
theorem coefficients_of_checks {N n v L Y B b D i₁ m : ℕ} (hv : 0 < v) (hD : N < 2 ^ D) (hn : n ≤ N)
    {Fs : ℕ → Factor} {i₀ : ℕ} {den : ℕ → ℕ} {lead : ℕ → List ℤ}
    {ent : ℕ → List (ℕ × List (List ℤ))} {R Q : ℕ → LimitRow}
    (hQ : allBelow n (fun i => checkCoefficientShape N v L Y B (Q i)) = true)
    (hb : checkDenominators (N + n) b Fs i₀ R = true) (hm : checkAllPresent n D ent Q = true)
    (hc : checkSlopes N n v L b D i₁ m Fs i₀ den lead ent R Q = true) (i : ℕ) (hi : i < n)
    (hi₁ : i₁ ≤ i) (hi₂ : i < i₁ + m) :
    (Q i).entry (Q i).n ≠ 0 ∧ (∀ j, n ≤ j → (Q i).numerator j = 0) ∧
      ∀ j < n, (Q i).numerator j * ((polL (lead i)).comp (1 - X) * (den j : ℤ[X]) *
        limitDenominator Fs i₀ (R j)) = -2 * X * (den i : ℤ[X]) *
          (polL (entL i (ent j))).comp (1 - X) *
            ((Q i).entry (Q i).n * limitDenominator Fs i₀ (R (N + i))) := by
  have hb' (i) (hi : i < N + n) : Size (limitDenominator Fs i₀ (R i)) b := by
    have h1 := Nat.le_of_ble_eq_true (allBelow_eq hb i hi)
    refine (size_limitDenominator Fs i₀ (R i) (Int.toNat_of_nonneg ?_).symm).mono h1
    rw [powerProduct_eq]
    exact mul_nonneg (Int.natCast_nonneg _) (Finset.prod_nonneg fun f _ =>
      pow_nonneg (Int.natCast_nonneg _) _)
  obtain ⟨T, h1, h2⟩ := withTree_eq (α := Bool) n (fun i => columnMask (Q i)) (fun _ => 0) D 1 0
  rw [checkAllPresent, h1] at hm
  have hT : T.get 0 i = columnMask (Q i) := by simpa using h2 i (by omega) (by omega)
  obtain ⟨T', h3, h4⟩ := withTree_eq (α := Bool) N
    (fun j => Int.toNat (denominatorValue Fs i₀ v (R j)))
    (fun j => Int.toNat (Int.neg (denominatorValue Fs i₀ v (R j)))) D 1 0
  rw [checkSlopes, h3, evalFirst_eq] at hc
  have hc := allBelow_eq hc (i - i₁) (by omega)
  rw [evalFirst_eq, Nat.add_eq, Nat.add_sub_cancel' hi₁] at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hQ := allBelow_eq hQ i hi
  have hQ := (checkCoefficientShape_eq hQ).1
  have hy : ((Nat.pred (twoPow v) : ℕ) : ℤ) = 2 ^ v - 1 := by
    change ((2 ^ v - 1 : ℕ) : ℤ) = _
    rw [Nat.cast_sub (Nat.two_pow_pos v)]
    push_cast
    rfl
  have hT' (j) (hj : j < N) : T'.get 0 j = (limitDenominator Fs i₀ (R j)).eval (2 ^ v) := by
    rw [eval_limitDenominator]
    refine (h4 j (by omega) (by omega)).trans ?_
    rw [one_mul, add_zero]
    exact Int.toNat_sub_toNat_neg _
  have hl (p) (hp : p < (Q i).n) := column_lt_of_check hc1 p hp
  rw [denominatorValue, ← eval_limitDenominator] at hc2
  have key := coefficient_of_check hy (U := fun j => limitDenominator Fs i₀ (R j)) hv
    (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1, (hQ p hp).2.2.1⟩) (hb' (N + i) (by omega)) (fun p hp
        => hb' _ (by have := hl p hp; omega))
    (fun p hp => hT' _ ((hl p hp).trans_le hn)) hc2
  refine ⟨key.1, fun j hj => numerator_eq_zero fun p hp => ?_, fun j hj => ?_⟩
  · have := hl p hp
    omega
  · by_cases h5 : ∃ p < (Q i).n, (Q i).column p = j
    · obtain ⟨p, hp, rfl⟩ := h5
      rw [numerator_column hc1 hp]
      exact key.2 p hp
    · push Not at h5
      rw [numerator_eq_zero h5, entL_eq_nil hT h5 (allBelow_eq hm j hj)]
      simp

end QED.FourLoop.GroupV.Path

end

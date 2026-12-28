/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.MatrixTest
public import QED.FourLoop.Passage.RowLegPoly

/-!
# Identities between linear forms with polynomial coefficients

A form is a sparse list of columns with polynomials in `x` as coefficients. The test `cmbOk` proves
that a combination of forms, with polynomials as multipliers, is zero in every column. It is one
identity of integers: `x` is replaced by `2 ^ B`, and the column `j` by `2 ^ (B * D * j)`. This is
enough because the kernel also computes a bound for all coefficients of the products, which is
smaller than `2 ^ B`, and compares the lengths of the products with `D`.

* `Form`, `Form.sum`: a form and its value;
* `cmbOk`, `cmbOk_sound`: the test and its meaning;
* `cmbOkAt`, `cmbOkAt_sound`: the same with shorter numbers, if only few columns above `N` occur.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open QED.Algebra.RowCert (posI negI posI_sub_negI)
open QED.FourLoop.Passage QED.FourLoop.Passage.Packed QED.FourLoop.Passage.Leg

noncomputable section

/-- A linear form: columns with polynomials in `x`, the lowest power first. -/
abbrev Form := List (ℕ × List ℤ)

/-- A combination of forms, with polynomials as multipliers. -/
abbrev Cmb := List (List ℤ × Form)

section Values

variable {R : Type*} [CommRing R]

/-- The value of a form: `φ` gives the values of the coefficients, `V` those of the columns. -/
def Form.sum (φ : List ℤ → R) (V : ℕ → R) (f : Form) : R := (f.map fun q => φ q.2 * V q.1).sum

/-- The value of a combination. -/
def Cmb.sum (φ : List ℤ → R) (V : ℕ → R) (c : Cmb) : R :=
  (c.map fun q => φ q.1 * Form.sum φ V q.2).sum

/-- The coefficient of the column `j`. -/
def Form.col (f : Form) (j : ℕ) : List ℤ :=
  f.foldr (fun q r => if q.1 = j then addL q.2 r else r) []

/-- The coefficient of the column `j` in a combination. -/
def Cmb.col (c : Cmb) (j : ℕ) : List ℤ :=
  c.foldr (fun q r => addL (mulL q.1 (Form.col q.2 j)) r) []

/-- A rule for the values of polynomials. -/
structure IsEval (φ : List ℤ → R) : Prop where
  nil : φ [] = 0
  add : ∀ a b, φ (addL a b) = φ a + φ b
  mul : ∀ a b, φ (mulL a b) = φ a * φ b

variable {φ : List ℤ → R} {V : ℕ → R}

theorem Form.sum_eq (hφ : IsEval φ) {f : Form} {M : ℕ} (hM : ∀ q ∈ f, q.1 < M) :
    f.sum φ V = ∑ j ∈ Finset.range M, φ (f.col j) * V j := by
  induction f with
  | nil => simp [Form.sum, Form.col, hφ.nil]
  | cons q f ih =>
    have h1 (j : ℕ) : φ (Form.col (q :: f) j) * V j =
        (if q.1 = j then φ q.2 * V j else 0) + φ (Form.col f j) * V j := by
      change φ (if q.1 = j then addL q.2 (Form.col f j) else Form.col f j) * V j = _
      split_ifs
      · rw [hφ.add, add_mul]
      · rw [zero_add]
    simp only [h1, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq (Finset.range M) q.1,
      ite_eq_left (Finset.mem_range.2 (hM q List.mem_cons_self)),
      ← ih fun r hr => hM r (List.mem_cons_of_mem q hr)]
    simp [Form.sum]

theorem Cmb.sum_eq (hφ : IsEval φ) {c : Cmb} {M : ℕ} (hM : ∀ q ∈ c, ∀ r ∈ q.2, r.1 < M) :
    c.sum φ V = ∑ j ∈ Finset.range M, φ (c.col j) * V j := by
  induction c with
  | nil => simp [Cmb.sum, Cmb.col, hφ.nil]
  | cons q c ih =>
    have h1 (j : ℕ) : φ (Cmb.col (q :: c) j) * V j =
        φ q.1 * (φ (Form.col q.2 j) * V j) + φ (Cmb.col c j) * V j := by
      change φ (addL (mulL q.1 (Form.col q.2 j)) (Cmb.col c j)) * V j = _
      rw [hφ.add, hφ.mul]
      ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Form.sum_eq hφ (hM q List.mem_cons_self),
      ← ih fun r hr => hM r (List.mem_cons_of_mem q hr)]
    simp [Cmb.sum]

theorem isEval_evp (x : ℝ) : IsEval fun l => evp l x :=
  ⟨rfl, fun a b => evp_addL a b x, fun a b => evp_mulL a b x⟩

/-- The value of a polynomial at an integer. -/
def evZ (X : ℤ) (l : List ℤ) : ℤ := List.rec 0 (fun c _ ih => Int.add c (Int.mul X ih)) l

theorem evZ_cons (X c : ℤ) (l : List ℤ) : evZ X (c :: l) = c + X * evZ X l := rfl

theorem evZ_scaleL (X c : ℤ) (l : List ℤ) : evZ X (scaleL c l) = c * evZ X l := by
  induction l with
  | nil => exact (Int.mul_zero c).symm
  | cons a l ih =>
    change evZ X ((c * a) :: scaleL c l) = _
    rw [evZ_cons, ih, evZ_cons]; ring

theorem evZ_addL (X : ℤ) (a b : List ℤ) : evZ X (addL a b) = evZ X a + evZ X b := by
  induction a generalizing b with
  | nil => exact (Int.zero_add _).symm
  | cons x a ih =>
    cases b with
    | nil => exact (Int.add_zero _).symm
    | cons y b =>
      change evZ X ((x + y) :: addL a b) = _
      rw [evZ_cons, ih, evZ_cons, evZ_cons]; ring

theorem isEval_evZ (X : ℤ) : IsEval (evZ X) := by
  refine ⟨rfl, evZ_addL X, fun a b => ?_⟩
  induction a with
  | nil => exact (Int.zero_mul _).symm
  | cons x a ih =>
    change evZ X (addL (scaleL x b) (0 :: mulL a b)) = _
    rw [evZ_addL, evZ_scaleL, evZ_cons, ih, evZ_cons]; ring

end Values

/-! ### Bounds -/

theorem length_scaleL (c : ℤ) (l : List ℤ) : (scaleL c l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem length_addL (a b : List ℤ) : (addL a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => exact (Nat.zero_max _).symm
  | cons x a ih =>
    cases b with
    | nil => exact (Nat.max_zero _).symm
    | cons y b =>
      change (addL a b).length + 1 = _
      rw [ih, List.length_cons, List.length_cons, Nat.succ_max_succ]

theorem length_mulL_le (a b : List ℤ) : (mulL a b).length ≤ a.length + b.length := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons x a ih =>
    change (addL (scaleL x b) (0 :: mulL a b)).length ≤ _
    rw [length_addL, length_scaleL, List.length_cons, List.length_cons]
    omega

theorem absSum_cons (c : ℤ) (l : List ℤ) : absSum (c :: l) = c.natAbs + absSum l := rfl

theorem absSum_scaleL (c : ℤ) (l : List ℤ) : absSum (scaleL c l) = c.natAbs * absSum l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change absSum ((c * a) :: scaleL c l) = _
    rw [absSum_cons, ih, absSum_cons, Int.natAbs_mul, Nat.mul_add]

theorem absSum_addL_le (a b : List ℤ) : absSum (addL a b) ≤ absSum a + absSum b := by
  induction a generalizing b with
  | nil => exact (Nat.zero_add _).ge
  | cons x a ih =>
    cases b with
    | nil => exact Nat.le_add_right _ _
    | cons y b =>
      change absSum ((x + y) :: addL a b) ≤ _
      have := ih b
      have := Int.natAbs_add_le x y
      rw [absSum_cons, absSum_cons, absSum_cons]
      omega

theorem absSum_mulL_le (a b : List ℤ) : absSum (mulL a b) ≤ absSum a * absSum b := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons x a ih =>
    refine (absSum_addL_le (scaleL x b) (0 :: mulL a b)).trans ?_
    rw [absSum_scaleL, absSum_cons, absSum_cons, Int.natAbs_zero, zero_add, Nat.add_mul]
    exact Nat.add_le_add_left ih _

/-- The sum of the absolute values of all coefficients of a form. -/
def Form.abs (f : Form) : ℕ := List.rec 0 (fun q _ ih => Nat.add (absSum q.2) ih) f

/-- The bound for all coefficients of a combination. -/
def Cmb.abs (c : Cmb) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (Nat.mul (absSum q.1) (Form.abs q.2)) ih) c

/-- No product of a combination has more than `D` coefficients. -/
def Cmb.fits (D : ℕ) (c : Cmb) : Bool :=
  c.all fun q => and (Nat.ble q.1.length D)
    (q.2.all fun r => Nat.ble (Nat.add q.1.length r.2.length) D)

theorem Form.absSum_col_le (f : Form) (j : ℕ) : absSum (f.col j) ≤ f.abs := by
  induction f with
  | nil => exact le_rfl
  | cons q f ih =>
    change absSum (if q.1 = j then addL q.2 (Form.col f j) else Form.col f j) ≤
      absSum q.2 + Form.abs f
    split_ifs
    · exact (absSum_addL_le _ _).trans (Nat.add_le_add_left ih _)
    · exact ih.trans (Nat.le_add_left _ _)

theorem Cmb.absSum_col_le (c : Cmb) (j : ℕ) : absSum (c.col j) ≤ c.abs := by
  induction c with
  | nil => exact le_rfl
  | cons q c ih =>
    change absSum (addL (mulL q.1 (Form.col q.2 j)) (Cmb.col c j)) ≤
      absSum q.1 * Form.abs q.2 + Cmb.abs c
    exact (absSum_addL_le _ _).trans (Nat.add_le_add
      ((absSum_mulL_le _ _).trans (Nat.mul_le_mul_left _ (Form.absSum_col_le _ j))) ih)

theorem Form.length_col_le {f : Form} {n : ℕ} (h : ∀ r ∈ f, r.2.length ≤ n) (j : ℕ) :
    (f.col j).length ≤ n := by
  induction f with
  | nil => exact Nat.zero_le _
  | cons q f ih =>
    have h1 := ih fun r hr => h r (List.mem_cons_of_mem q hr)
    change (if q.1 = j then addL q.2 (Form.col f j) else Form.col f j).length ≤ n
    split_ifs
    · rw [length_addL]
      exact max_le (h q List.mem_cons_self) h1
    · exact h1

theorem Cmb.length_col_le {D : ℕ} {c : Cmb} (h : c.fits D = true) (j : ℕ) :
    (c.col j).length ≤ D := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons q c ih =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    change (addL (mulL q.1 (Form.col q.2 j)) (Cmb.col c j)).length ≤ D
    rw [length_addL]
    refine max_le ?_ (ih h2)
    obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp h1
    have h0 := Nat.le_of_ble_eq_true h0
    have h3 : ∀ r ∈ q.2, r.2.length ≤ D - q.1.length := fun r hr => by
      have h4 : q.1.length + r.2.length ≤ D := Nat.le_of_ble_eq_true (List.all_eq_true.1 h1 r hr)
      omega
    have h4 := Form.length_col_le h3 j
    have h5 := length_mulL_le q.1 (Form.col q.2 j)
    omega

/-- An integer that is zero modulo `X` and smaller than `X` is zero. -/
theorem split_zero {X a b : ℤ} (hX : 0 < X) (ha : |a| < X) (h : a + X * b = 0) :
    a = 0 ∧ b = 0 := by
  have h1 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-b, by linarith⟩ ha
  subst h1
  rw [zero_add] at h
  exact ⟨rfl, (mul_eq_zero.1 h).resolve_left hX.ne'⟩

/-- A polynomial with small coefficients that is zero at `X` is zero. -/
theorem zeroL_of_evZ {X : ℕ} {l : List ℤ} (h : absSum l < X) (h0 : evZ X l = 0) :
    zeroL l = true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [absSum_cons] at h
    obtain ⟨h1, h2⟩ := split_zero (X := X) (by omega)
      (by rw [Int.abs_eq_natAbs]; omega) h0
    subst h1
    have h3 : zeroL l = true := ih (by omega) h2
    change (Int.beq' 0 0 && zeroL l) = true
    rw [h3, Bool.and_true]
    exact (Int.beq'_eq 0 0).mpr rfl

theorem abs_evZ_lt {X : ℕ} {l : List ℤ} (h : absSum l < X) :
    |evZ X l| ≤ (X : ℤ) ^ l.length - 1 := by
  induction l with
  | nil => simp [evZ]
  | cons c l ih =>
    rw [absSum_cons] at h
    have h1 := ih (by omega)
    have h2 : |c| ≤ (X : ℤ) - 1 := by rw [Int.abs_eq_natAbs]; omega
    rw [evZ_cons, List.length_cons, pow_succ]
    calc |c + X * evZ X l| ≤ |c| + X * |evZ X l| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, Nat.abs_cast]
      _ ≤ (X - 1) + X * ((X : ℤ) ^ l.length - 1) :=
          add_le_add h2 (mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg X))
      _ = _ := by ring

/-- Digits smaller than the base are zero if their number is zero. -/
theorem digits_zero {Y : ℤ} (hY : 0 < Y) (M : ℕ) (a : ℕ → ℤ) (ha : ∀ j, |a j| < Y)
    (h : ∑ j ∈ Finset.range M, a j * Y ^ j = 0) : ∀ j < M, a j = 0 := by
  induction M generalizing a with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ M ih =>
    rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm] at h
    have h1 : ∑ j ∈ Finset.range M, a (j + 1) * Y ^ (j + 1) =
        Y * ∑ j ∈ Finset.range M, a (j + 1) * Y ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1] at h
    obtain ⟨h2, h3⟩ := split_zero hY (ha 0) h
    rintro (_ | j) hj
    · exact h2
    · exact ih (fun j => a (j + 1)) (fun j => ha _) h3 j (Nat.lt_of_succ_lt_succ hj)

/-! ### The test -/

/-- The value of a form at `x = X`, with `2 ^ (E * j)` for the column `j`. -/
def Form.valZ (X : ℤ) (E : ℕ) (f : Form) : ℤ :=
  List.rec 0 (fun q _ ih =>
    Int.add (Int.mul (evZ X q.2) (Int.ofNat (Nat.pow 2 (Nat.mul E q.1)))) ih) f

/-- The value of a combination. -/
def Cmb.valZ (X : ℤ) (E : ℕ) (c : Cmb) : ℤ :=
  List.rec 0 (fun q _ ih => Int.add (Int.mul (evZ X q.1) (Form.valZ X E q.2)) ih) c

/-- The value of a polynomial at a natural number, with `p c` in place of the coefficient `c`: the
positive part for `p = posI` and the negative part for `p = negI`. -/
def evN (p : ℤ → ℕ) (X : ℕ) (l : List ℤ) : ℕ :=
  List.rec 0 (fun c _ ih => Nat.add (p c) (Nat.mul X ih)) l

/-- The positive or the negative part of the value of a form. -/
def Form.valN (p : ℤ → ℕ) (X E : ℕ) (f : Form) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (Nat.mul (evN p X q.2) (Nat.pow 2 (Nat.mul E q.1))) ih) f

/-- One part of the value of a combination: the products of `p` with `p'` and of `n` with `n'`. -/
def Cmb.valN (p n p' n' : ℤ → ℕ) (X E : ℕ) (c : Cmb) : ℕ :=
  List.rec 0 (fun q _ ih => Nat.add (Nat.add
    (Nat.mul (evN p X q.1) (Form.valN p' X E q.2))
    (Nat.mul (evN n X q.1) (Form.valN n' X E q.2))) ih) c

/-- **The test that a combination of forms is zero.** All products have at most `D` coefficients,
which are smaller than `2 ^ B`. The positive part of the value is compared with the negative one. -/
def cmbOk (B D : ℕ) (c : Cmb) : Bool :=
  and (Nat.blt (Cmb.abs c) (Nat.pow 2 B)) (and (Cmb.fits D c)
    (Nat.beq (Cmb.valN posI negI posI negI (Nat.pow 2 B) (Nat.mul B D) c)
      (Cmb.valN posI negI negI posI (Nat.pow 2 B) (Nat.mul B D) c)))

theorem evN_sub (X : ℕ) (l : List ℤ) : (evN posI X l : ℤ) - evN negI X l = evZ X l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change ((posI c + X * evN posI X l : ℕ) : ℤ) - ((negI c + X * evN negI X l : ℕ) : ℤ) = _
    have h := posI_sub_negI c
    rw [evZ_cons, ← ih]
    push_cast
    linear_combination h

theorem Form.valN_sub (X E : ℕ) (f : Form) :
    (f.valN posI X E : ℤ) - f.valN negI X E = f.valZ X E := by
  induction f with
  | nil => rfl
  | cons q f ih =>
    change ((evN posI X q.2 * 2 ^ (E * q.1) + Form.valN posI X E f : ℕ) : ℤ) -
      ((evN negI X q.2 * 2 ^ (E * q.1) + Form.valN negI X E f : ℕ) : ℤ) =
        evZ X q.2 * ((2 ^ (E * q.1) : ℕ) : ℤ) + Form.valZ X E f
    rw [← ih, ← evN_sub]
    push_cast
    ring

theorem Cmb.valN_sub (X E : ℕ) (c : Cmb) :
    (c.valN posI negI posI negI X E : ℤ) - c.valN posI negI negI posI X E = c.valZ X E := by
  induction c with
  | nil => rfl
  | cons q c ih =>
    change ((evN posI X q.1 * Form.valN posI X E q.2 + evN negI X q.1 * Form.valN negI X E q.2 +
      Cmb.valN posI negI posI negI X E c : ℕ) : ℤ) -
        ((evN posI X q.1 * Form.valN negI X E q.2 + evN negI X q.1 * Form.valN posI X E q.2 +
          Cmb.valN posI negI negI posI X E c : ℕ) : ℤ) =
            evZ X q.1 * Form.valZ X E q.2 + Cmb.valZ X E c
    rw [← ih, ← evN_sub, ← Form.valN_sub]
    push_cast
    ring

theorem Form.valZ_eq (X : ℤ) (E : ℕ) (f : Form) :
    f.valZ X E = f.sum (evZ X) fun j => (2 ^ E) ^ j := by
  induction f with
  | nil => rfl
  | cons q f ih =>
    change evZ X q.2 * ((2 ^ (E * q.1) : ℕ) : ℤ) + Form.valZ X E f = _
    rw [ih, Nat.cast_pow, pow_mul]
    simp [Form.sum]

theorem Cmb.valZ_eq (X : ℤ) (E : ℕ) (c : Cmb) :
    c.valZ X E = c.sum (evZ X) fun j => (2 ^ E) ^ j := by
  induction c with
  | nil => rfl
  | cons q c ih =>
    change evZ X q.1 * Form.valZ X E q.2 + Cmb.valZ X E c = _
    rw [ih, Form.valZ_eq]
    simp [Cmb.sum]

/-- The columns of a combination are bounded. -/
theorem Cmb.exists_lt (c : Cmb) : ∃ M, ∀ q ∈ c, ∀ r ∈ q.2, r.1 < M := by
  refine ⟨((c.flatMap fun q => q.2.map Prod.fst).sum) + 1, fun q hq r hr => ?_⟩
  exact Nat.lt_succ_of_le (List.le_sum_of_mem
    (List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨r, hr, rfl⟩⟩))

/-- **A combination that passes the test is zero**, for every `x` and all values of the columns. -/
theorem cmbOk_sound {B D : ℕ} {c : Cmb} (h : cmbOk B D c = true) (x : ℝ) (V : ℕ → ℝ) :
    c.sum (fun l => evp l x) V = 0 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
  have h1 : c.abs < 2 ^ B := Nat.le_of_ble_eq_true h1
  have h3 : c.valZ ((2 ^ B : ℕ) : ℤ) (B * D) = 0 := by
    rw [← Cmb.valN_sub, sub_eq_zero]
    exact_mod_cast Nat.eq_of_beq_eq_true h3
  obtain ⟨M, hM⟩ := c.exists_lt
  rw [Cmb.valZ_eq, Cmb.sum_eq (isEval_evZ _) hM] at h3
  have hs (j : ℕ) : absSum (c.col j) < 2 ^ B := (c.absSum_col_le j).trans_lt h1
  have h4 := digits_zero (Y := 2 ^ (B * D)) (by positivity) M
    (fun j => evZ ((2 ^ B : ℕ) : ℤ) (c.col j)) (fun j => ?_) h3
  · rw [Cmb.sum_eq (isEval_evp x) hM]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [evp_of_zeroL (zeroL_of_evZ (hs j) (h4 j (Finset.mem_range.1 hj))), zero_mul]
  · have h5 := abs_evZ_lt (hs j)
    have h6 : (((2 ^ B : ℕ) : ℤ)) ^ (c.col j).length ≤ 2 ^ (B * D) := by
      rw [pow_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Cmb.length_col_le h2 j)
    change |evZ ((2 ^ B : ℕ) : ℤ) (c.col j)| < 2 ^ (B * D)
    linarith

/-! ### Local numbers of the columns

The numbers in the test are as long as the largest column. So the columns below `N` keep their
numbers, and the few others that occur in one combination are numbered from `N` on, in the order of
a list. -/

/-- The place of `j` in the list. -/
def placeIn (j : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun a _ ih => bif Nat.beq a j then 0 else Nat.succ ih) l

/-- The local number of the column `j`. -/
def locCol (N : ℕ) (l : List ℕ) (j : ℕ) : ℕ :=
  bif Nat.blt j N then j else Nat.add N (placeIn j l)

/-- The column with a local number. -/
def globCol (N : ℕ) (l : List ℕ) (j : ℕ) : ℕ :=
  bif Nat.blt j N then j else l.getD (Nat.sub j N) 0

/-- A combination with local numbers. -/
def Cmb.loc (N : ℕ) (l : List ℕ) (c : Cmb) : Cmb :=
  c.map fun q => (q.1, q.2.map fun r => (locCol N l r.1, r.2))

/-- **The test with local numbers of the columns**: each column is found again from its number. -/
def cmbOkAt (B D N : ℕ) (l : List ℕ) (c : Cmb) : Bool :=
  and (c.all fun q => q.2.all fun r => Nat.beq (globCol N l (locCol N l r.1)) r.1)
    (cmbOk B D (Cmb.loc N l c))

/-- **A combination that passes the test with local numbers is zero.** -/
theorem cmbOkAt_sound {B D N : ℕ} {l : List ℕ} {c : Cmb} (h : cmbOkAt B D N l c = true) (x : ℝ)
    (V : ℕ → ℝ) : c.sum (fun p => evp p x) V = 0 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  rw [← cmbOk_sound h2 x fun j => V (globCol N l j), Cmb.sum, Cmb.sum, Cmb.loc, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  rw [Function.comp_apply, Form.sum, Form.sum, List.map_map]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun r hr => ?_))
  have h3 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h1 q hq) r hr)
  simp only [Function.comp_apply, h3]

end

end QED.FourLoop.LoopB.Passage

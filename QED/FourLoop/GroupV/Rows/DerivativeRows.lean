/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Rows.DerivativeSteps
public import QED.FourLoop.GroupV.Rows.StoredMatrix

/-!
# The rows of all derivatives of a list

`DerivativeRows` has numbered rows. The row `t` has a function `i` and an order `k`, and it belongs
to `theta^k G i`. A row with `k = 0` is tested with the matrix `S` of the combinations
`H j = ∑ i, S j i * G i` (`baseTest`), a row with `k > 0` is the end of a step from a row with the
order `k - 1` (`Rows/DerivativeSteps`).

`DerivativeRows.certificate` gives `ThetaCertificate r i k X` for each row, from the finite tests of
the groups of steps, of the rows with `k = 0` and of the numbers.
-/

open Finset Polynomial
open QED.FourLoop.Passage QED.FourLoop.LoopB.Passage
open QED.FourLoop.Passage.Leg hiding zeroL
open QED.FourLoop.Passage.Packed (scaleL evp_scaleL)
open QED.Quadrature.ComplexPanel (bindN bindN_eq)

@[expose] public section

namespace QED.FourLoop.GroupV.Rows

noncomputable section

/-! ### The test of a row with `k = 0` -/

variable {N n : ℕ} {l : MatrixRows}

/-- A sum over all functions is a sum over the entries of the row. -/
private theorem sum_rowEntry {N : ℕ} (x : ℝ) (f : ℕ → ℝ) {r : Form} {n : ℕ}
    (h : increasingTest N r n = true) :
    ∑ j : Fin N, evp (rowEntry r j) x * f j = (r.map fun p => evp p.2 x * f p.1).sum := by
  obtain ⟨h1, h2⟩ := increasing_of_test h
  rw [← sum_findEntry (fun j l => evp l x * f j) h1 fun p hp => (h2 p hp).2]
  refine sum_congr rfl fun j _ => ?_
  have h3 : rowEntry r j = (findEntry (j : ℕ) r).getD [] := by
    clear h h1 h2
    induction r with
    | nil => rfl
    | cons p r ih =>
      rw [rowEntry_cons, findEntry_cons]
      cases Nat.beq p.1 j
      · exact ih
      · rfl
  rw [h3]
  cases findEntry (j : ℕ) r <;> simp

/-- The products of the test: `d` is a common multiple of the denominators. -/
def baseProducts (l : ℕ → List (ℕ × ℕ × List ℤ)) (d i : ℕ) (X : Further) : Cmb :=
  (scaleL d X.1, [(i, [-1])]) :: X.2.flatMap fun p => (l p.1).map fun e =>
    (scaleL (Nat.div d e.2.1) p.2, [(e.1, e.2.2)])

/-- **The test of the row of `G_i`**; `l j` is the row `j` of `S`. -/
def baseTest (l : ℕ → List (ℕ × ℕ × List ℤ)) (N B D d i : ℕ) (X : Further) : Bool :=
  and (and (Nat.blt 0 d) (increasingTest N X.2 0)) (and
    (X.2.all fun p => (l p.1).all fun e => Nat.beq (Nat.mul (Nat.div d e.2.1) e.2.1) d)
    (cmbOk B D (baseProducts l d i X)))

/-- **The row of `G i`**: the combination of the rows of `S` is `lead * G i`. -/
theorem baseTest_sound {g : ℕ → List (ℕ × ℕ × List ℤ)} (hg : (List.range N).map g = l) {B D d : ℕ}
    {i : Fin n} {X : Further} (h : baseTest g N B D d i X = true)
    (x : ℝ) (a : Fin n) : ∑ j : Fin N, evp (X.get j) x * aeval x (storedMatrix N n l j a) =
      if a = i then evp X.1 x else 0 := by
  simp only [baseTest, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hd : (d : ℝ) ≠ 0 := by
    have : 0 < d := Nat.blt_eq.mp h1
    exact_mod_cast this.ne'
  let f (j : ℕ) : ℝ := ((g j).map fun e => if e.1 = (a : ℕ) then evp e.2.2 x / e.2.1 else 0).sum
  have h5 := sum_rowEntry x f h2
  have h6 : ∑ j : Fin N, evp (X.get j) x * aeval x (storedMatrix N n l j a) =
      ∑ j : Fin N, evp (rowEntry X.2 j) x * f j := sum_congr rfl fun j _ => by
      rw [aeval_storedMatrix, getD_of_map_range hg [] j.2]; rfl
  rw [h6, h5]
  have h7 := cmbOk_sound h4 x (unitAt a)
  rw [baseProducts] at h7
  change productsPart a x _ = 0 at h7
  rw [productsPart_cons, evp_scaleL, formPart_cons] at h7
  have h8 : productsPart a x (X.2.flatMap fun p => (g p.1).map fun e =>
      (scaleL (Nat.div d e.2.1) p.2, [(e.1, e.2.2)])) = d *
        (X.2.map fun p => evp p.2 x * f p.1).sum := by
    generalize X.2 = r at h3
    induction r with
    | nil => simp [productsPart, Cmb.sum]
    | cons p r ih =>
      obtain ⟨h8, h9⟩ := (Bool.and_eq_true _ _).mp h3
      rw [List.flatMap_cons, List.map_cons, List.sum_cons, mul_add, ← ih h9]
      have h10 (c c' : Cmb) : productsPart a x (c ++ c') = productsPart a x c +
          productsPart a x c' := by
        simp [productsPart, Cmb.sum]
      rw [h10]
      congr 1
      simp only [f]
      change ((g p.1).all fun e => Nat.beq (Nat.mul (Nat.div d e.2.1) e.2.1) d) = true at h8
      generalize g p.1 = es at h8
      induction es with
      | nil => simp [productsPart, Cmb.sum]
      | cons e es ih2 =>
        obtain ⟨h11, h12⟩ := (Bool.and_eq_true _ _).mp h8
        rw [List.map_cons, productsPart_cons, ih2 h12, List.map_cons, List.sum_cons, evp_scaleL,
          formPart_cons]
        have h13 : ((d / e.2.1 : ℕ) : ℝ) * e.2.1 = d := by exact_mod_cast Nat.eq_of_beq_eq_true h11
        have h14 : (e.2.1 : ℝ) ≠ 0 := fun h => hd (by rw [← h13, h, mul_zero])
        have h15 : ((Nat.div d e.2.1 : ℕ) : ℝ) = d / e.2.1 := by rw [eq_div_iff h14]; exact h13
        have h16 : formPart a x [] = 0 := rfl
        rw [h16, add_zero, Int.cast_natCast, h15]
        split_ifs
        · field_simp
        · ring
  rw [h8] at h7
  have h16 : formPart a x [] = 0 := rfl
  have h17 : evp [-1] x = -1 := by simp [evp]
  rw [h16, add_zero, h17] at h7
  refine mul_left_cancel₀ hd ?_
  by_cases h18 : a = i
  · subst h18
    simp only [ite_true, Int.cast_natCast] at h7 ⊢
    linear_combination h7
  · rw [ite_eq_right h18]
    rw [ite_eq_right fun h => h18 (Fin.ext h.symm)] at h7
    linear_combination h7

/-! ### All rows -/

/-- **The data of all rows.** -/
structure DerivativeRows where
  /-- the number of the rows -/
  n : ℕ
  /-- the rows -/
  rows : ITree Further
  /-- for each row the function `i`, the order `k`, and two numbers: for `k = 0` a common
  denominator and `0`, for `k > 0` the group and the number of the step to this row -/
  tag : ITree (ℕ × ℕ × ℕ × ℕ)
  /-- the groups of steps: `B`, `D`, the sizes of the columns, the steps, the polynomials `cof` -/
  groups : List (ℕ × ℕ × List (ℕ × ℕ) × List DerivativeStep × List (ℕ × Form))
  /-- the sizes for the rows with `k = 0` -/
  B : ℕ
  D : ℕ

namespace DerivativeRows

section

variable (A : DerivativeRows)

/-- The group with the number `a`. -/
def group (a : ℕ) : StepGroup :=
  (fun g : ℕ × ℕ × List (ℕ × ℕ) × List DerivativeStep × List (ℕ × Form) => ⟨g.1, g.2.1, g.2.2.1,
    g.2.2.2.1, A.rows, g.2.2.2.2⟩)
    (A.groups.getD a (0, 0, [], [], []))

/-- The row with the number `t`. -/
def row (t : ℕ) : Further := A.rows.get t
/-- The function of the row `t`. -/
def index (t : ℕ) : ℕ := (A.tag.get t).1
/-- The order of the row `t`. -/
def order (t : ℕ) : ℕ := (A.tag.get t).2.1

/-- The test of the rows with `k = 0`; `l j` is the row `j` of `S`. -/
def basesTest (l : ℕ → List (ℕ × ℕ × List ℤ)) (N : ℕ) : Bool :=
  (List.range A.n).all fun t => or (not (Nat.beq (A.order t) 0))
    (baseTest l N A.B A.D (A.tag.get t).2.2.1 (A.index t) (A.row t))

/-- The step `s`, from a row of the same function with the order one less, ends at the row `t`. -/
def endsAt (t : ℕ) (s : DerivativeStep) : Bool :=
  and (Nat.beq s.b t) (and (Nat.beq (A.index s.a) (A.index t))
    (and (Nat.beq (Nat.succ (A.order s.a)) (A.order t)) (Nat.blt s.a A.n)))

/-- The test of the numbers: each row with `k > 0` belongs to a step from a row with `k - 1`. -/
def numbersTest (n : ℕ) : Bool :=
  (List.range A.n).all fun t => and (Nat.blt (A.index t) n) (or (Nat.beq (A.order t) 0)
    (and (and (Nat.blt (A.tag.get t).2.2.1 A.groups.length)
      (Nat.blt (A.tag.get t).2.2.2 (A.group (A.tag.get t).2.2.1).steps.length))
      (A.endsAt t (stepAt (A.group (A.tag.get t).2.2.1).steps (A.tag.get t).2.2.2))))

end

variable {A : DerivativeRows} {n : ℕ} {r : RowFunctions (n := n)} {S : List Col} {l : MatrixRows}
    {g : ℕ → List (ℕ × ℕ × List ℤ)}

/-- The test of the numbers for the row `t`. -/
private theorem numbersTest_at (h : A.numbersTest n = true) {t : ℕ} (ht : t < A.n) :
    Nat.blt (A.index t) n = true ∧
    or (Nat.beq (A.order t) 0) (and (and (Nat.blt (A.tag.get t).2.2.1 A.groups.length)
      (Nat.blt (A.tag.get t).2.2.2 (A.group (A.tag.get t).2.2.1).steps.length))
        (A.endsAt t (stepAt (A.group (A.tag.get t).2.2.1).steps (A.tag.get t).2.2.2))) = true :=
  (Bool.and_eq_true _ _).mp (List.all_eq_true.1 h t (List.mem_range.2 ht))

/-- The function of the row `t` exists. -/
theorem index_lt (h : A.numbersTest n = true) {t : ℕ} (ht : t < A.n) : A.index t < n :=
    Nat.blt_eq.mp (numbersTest_at h ht).1

/-- **All rows of the list have their certificate.** -/
theorem exists_certificate (hD : r.D.sys = S) (hS : r.S = storedMatrix r.N n l)
    (hl : (List.range r.N).map g = l) (hN : systemTest S r.N = true) (hn : A.numbersTest n = true)
    (hb : A.basesTest g r.N = true) (hg : ∀ a < A.groups.length, (A.group a).test S r.N = true) :
    ∀ (k t : ℕ) (ht : t < A.n), A.order t = k →
      Nonempty (ThetaCertificate r ⟨A.index t, index_lt hn ht⟩ k (A.row t)) := by
  subst hD
  intro k
  induction k with
  | zero =>
    intro t ht hk
    have h1 := List.all_eq_true.1 hb t (List.mem_range.2 ht)
    rw [hk, Nat.beq_refl, Bool.not_true, Bool.false_or] at h1
    refine ⟨.base fun x a => ?_⟩
    rw [hS]
    exact baseTest_sound (i := ⟨A.index t, index_lt hn ht⟩) hl h1 x a
  | succ k ih =>
    intro t ht hk
    have h1 := (numbersTest_at hn ht).2
    rw [hk] at h1
    change (false || _) = true at h1
    rw [Bool.false_or] at h1
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h1
    have h3 := Nat.blt_eq.mp h3
    have h4 := Nat.blt_eq.mp h4
    generalize (A.tag.get t).2.2.1 = a at h2 h3 h4
    generalize (A.tag.get t).2.2.2 = q at h2 h4
    have h5 := StepGroup.test_sound hN (hg a h3) h4
    generalize stepAt (A.group a).steps q = s at h2 h5
    simp only [endsAt, Bool.and_eq_true] at h2
    obtain ⟨h6, h7, h8, h9⟩ := h2
    have h6 : s.b = t := Nat.eq_of_beq_eq_true h6
    have h7 : A.index s.a = A.index t := Nat.eq_of_beq_eq_true h7
    have h8 : A.order s.a + 1 = A.order t := Nat.eq_of_beq_eq_true h8
    have h9 : s.a < A.n := Nat.blt_eq.mp h9
    obtain ⟨c⟩ := ih s.a h9 (by omega)
    have h10 : (⟨A.index s.a, index_lt hn h9⟩ : Fin n) = ⟨A.index t, index_lt hn ht⟩ := Fin.ext h7
    rw [h10] at c
    change StepIdentities _ _ (A.row s.a) (A.row s.b) _ _ _ at h5
    rw [h6] at h5
    exact ⟨.step c ⟨_, _, _, h5.ne, h5.neg, h5.lead, h5.hcof, h5.row⟩⟩

/-- **The certificate of the row `t`.** -/
def certificate (hD : r.D.sys = S) (hS : r.S = storedMatrix r.N n l)
    (hl : (List.range r.N).map g = l) (hN : systemTest S r.N = true) (hn : A.numbersTest n = true)
    (hb : A.basesTest g r.N = true) (hg : ∀ a < A.groups.length, (A.group a).test S r.N = true)
    (t : ℕ) (ht : t < A.n) : ThetaCertificate r ⟨A.index t, index_lt hn ht⟩ (A.order t) (A.row t) :=
  (exists_certificate hD hS hl hN hn hb hg _ t ht rfl).some

end DerivativeRows

end

end QED.FourLoop.GroupV.Rows

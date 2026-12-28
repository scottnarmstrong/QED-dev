/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelDerived
public import QED.FourLoop.Passage.RowStored

/-!
# Equations with few terms and the stored system

The system of the functions is stored in columns. Here equations, given as linear forms with their
nonzero coefficients only, are compared with the rows of the stored system. All rows are compared in
one test, so that the columns are read only once.

* `walkOk`: the test of the coefficients of one equation;
* `storedOk`: **the test of a list of equations**;
* `RowsVanish`, `stored_vanishes`: the stored equations tend to zero if those of the list do.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.Passage.Leg (eqLead eqCoef entL)
open QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumberB

variable {K N : ℕ} {bad : Finset ℝ}

/-- The form `f`, with increasing columns from `a` on, has the coefficients of the row `i` in the
columns `S`, with the opposite sign. -/
def walkOk (i : ℕ) (S : List Col) : ℕ → Form → Bool :=
  List.rec (motive := fun _ => ℕ → Form → Bool) (fun _ f => f.isEmpty)
    (fun c _ ih a f => List.rec (motive := fun _ => Bool)
      (and (zeroL (entL i c.ent)) (ih (Nat.succ a) []))
      (fun q r _ => bif Nat.beq q.1 a then
          and (zeroL (addL (entL i c.ent) q.2)) (ih (Nat.succ a) r)
        else and (zeroL (entL i c.ent)) (ih (Nat.succ a) (q :: r))) f) S

theorem walkOk_sum (x : ℝ) (V : ℕ → ℝ) (i : ℕ) : ∀ (S : List Col) (a : ℕ) (f : Form),
    walkOk i S a f = true → f.sum (fun l => evp l x) V =
      ∑ k ∈ Finset.range S.length, -evp (eqCoef S i k) x * V (a + k)
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => by exact absurd h Bool.false_ne_true
  | c :: S, a, f, h => by
    have h0 (f' : Form) (h' : walkOk i S (a + 1) f' = true) : f'.sum (fun l => evp l x) V =
        ∑ k ∈ Finset.range S.length, -evp (eqCoef (c :: S) i (k + 1)) x * V (a + (k + 1)) := by
      rw [walkOk_sum x V i S (a + 1) f' h']
      exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_right_comm, Nat.add_assoc]; rfl
    have h1 : eqCoef (c :: S) i 0 = entL i c.ent := rfl
    rw [List.length_cons, Finset.sum_range_succ', h1]
    cases f with
    | nil =>
      obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h
      rw [← h0 _ h3, evp_of_zeroL h2]
      simp
    | cons q r =>
      change (bif Nat.beq q.1 a then and (zeroL (addL (entL i c.ent) q.2)) (walkOk i S (a + 1) r)
        else and (zeroL (entL i c.ent)) (walkOk i S (a + 1) (q :: r))) = true at h
      cases h4 : Nat.beq q.1 a with
      | true =>
        rw [h4, Bool.cond_true] at h
        obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h
        have h5 : evp (entL i c.ent) x + evp q.2 x = 0 := by rw [← evp_addL, evp_of_zeroL h2]
        rw [← h0 _ h3, ← Nat.eq_of_beq_eq_true h4, Nat.add_zero, Form.sum, List.map_cons,
          List.sum_cons, Form.sum]
        linear_combination V q.1 * h5
      | false =>
        rw [h4, Bool.cond_false] at h
        obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h
        rw [← h0 _ h3, evp_of_zeroL h2]
        simp

/-- The test of the equation `q.2` for the function `q.1`. Its first term is the derivative. -/
def storedRow (K : ℕ) (S : List Col) (q : ℕ × Form) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun r f _ => and (Nat.beq r.1 (Nat.add K q.1))
    (and (zeroL (addL (eqLead S q.1) (scaleL (-1) r.2))) (walkOk q.1 S 0 f))) q.2

/-- **The test of the equations `fs`**, each with the number of its function. There are `N`
columns. -/
def storedOk (K N : ℕ) (fs : List (ℕ × Form)) (S : List Col) : Bool :=
  and (Nat.beq S.length N) (fs.all (storedRow K S))

/-- The equation tends to zero if and only if the form does. -/
theorem storedRow_sum {S : List Col} {q : ℕ × Form} (hN : S.length = N)
    (h : storedRow K S q = true) (x : ℝ) (V : ℕ → ℝ) : q.2.sum (fun l => evp l x) V =
      (rowForm (N := N) (K + q.1) (eqLead S q.1) fun j => eqCoef S q.1 j).sum
        (fun l => evp l x) V := by
  subst hN
  obtain ⟨i, f⟩ := q
  cases f with
  | nil => exact absurd h Bool.false_ne_true
  | cons r f =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
    have h4 : evp (eqLead S i) x + evp (scaleL (-1) r.2) x = 0 := by
      rw [← evp_addL, evp_of_zeroL h2]
    rw [evp_scaleL] at h4
    have h5 := walkOk_sum x V i S 0 f h3
    have h6 : r.1 = K + i := Nat.eq_of_beq_eq_true h1
    simp only [Form.sum] at h5
    simp only [Form.sum, rowForm, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn, h5,
      h6, Function.comp_apply, evp_scaleL, Nat.zero_add]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => ((-1 : ℤ) : ℝ) * evp (eqCoef S i j) x * V j) S.length]
    push_cast at h4 ⊢
    simp only [neg_mul, one_mul]
    linear_combination -V (K + i) * h4

/-- All equations of the list tend to zero. -/
def RowsVanish (bad : Finset ℝ) (V : ℝ → ℝ → ℕ → ℝ) : List (ℕ × Form) → Prop
  | [] => True
  | q :: l => q.2.Vanishes bad V ∧ RowsVanish bad V l

theorem RowsVanish.get {V : ℝ → ℝ → ℕ → ℝ} : ∀ {l : List (ℕ × Form)}, RowsVanish bad V l →
    ∀ q ∈ l, q.2.Vanishes bad V
  | _ :: _, h, _, hq => (List.mem_cons.1 hq).elim (fun e => e ▸ h.1) (h.2.get _)

/-- **The stored equation of the function `i` tends to zero** if the equations of the list do and
the function has an equation there. -/
theorem stored_vanishes {V : ℝ → ℝ → ℕ → ℝ} {cs : List ℕ} {fs : List (ℕ × Form)}
    (h : withCols 1 cs (storedOk K N fs) = true) (hv : RowsVanish bad V fs) {i : ℕ}
    (hi : (fs.any fun q => Nat.beq q.1 i) = true) :
    (rowForm (N := N) (K + i) (eqLead (cols 1 cs) i) fun j => eqCoef (cols 1 cs) i j).Vanishes
      bad V := by
  obtain ⟨q, hq, hi⟩ := List.any_eq_true.1 hi
  obtain rfl := Nat.eq_of_beq_eq_true hi
  rw [withCols_eq] at h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have h3 := storedRow_sum (N := N) (Nat.eq_of_beq_eq_true h1) (List.all_eq_true.1 h2 q hq)
  exact (hv.get q hq).congr fun x₀ _ _ => Filter.Eventually.of_forall fun p => h3 p.2 (V p.1 p.2)

end QED.FourLoop.LoopB.NumberB

end

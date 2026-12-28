/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelStored

/-!
# A new order of the functions

The certificates use the functions in the order in which they are listed. The test of a solution
needs another order, in which the functions that are solved for stand together. The new order is a
permutation of the numbers below `K`, stored in two numbers with digits of 16 bits: `T` for the new
place of each function and `S` for the function at each place. The columns from `K` on stay where
they are.

* `renum`: the new place of a column;
* `permOk`: the test that `S` and `T` are inverse to each other, and that the first `N` places stay;
* `Form.renum`: a form in the new order;
* `Form.Vanishes.renum`: **the form in the new order tends to zero** for the functions in the new
  order;
* `rowForm_vanishes_of_renum`: **an equation between the first `N` functions and one of the columns
  from `K` on is the same in both orders**.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.Passage QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.Passage

/-- The digit `c` of `T` in the base `2 ^ 16`. -/
def digit16 (T c : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 16 c)) 65535

/-- The new place of the column `c`. -/
def renum (K T c : ℕ) : ℕ := Bool.rec c (digit16 T c) (Nat.blt c K)

/-- The test of the numbers from `c` on below `c + n`: `S` is the inverse of `T`. -/
def permFrom (K S T n c : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih c => and (and (Nat.blt (digit16 T c) K) (Nat.beq (digit16 S (digit16 T c)) c))
      (ih (Nat.succ c))) n c

/-- The test of the numbers from `c` on below `c + n`: the digits of `S` are the numbers. -/
def fixFrom (S n c : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih c => and (Nat.beq (digit16 S c) c) (ih (Nat.succ c))) n c

/-- `S` is the inverse of `T` below `K`, and the first `N` places stay. -/
def permOk (N K S T : ℕ) : Bool := and (permFrom K S T K 0) (fixFrom S N 0)

theorem permFrom_spec {K S T : ℕ} : ∀ {n c : ℕ}, permFrom K S T n c = true →
    ∀ i, c ≤ i → i < c + n → digit16 T i < K ∧ digit16 S (digit16 T i) = i
  | 0, _, _, _, h1, h2 => absurd h2 (not_lt.2 h1)
  | n + 1, c, h, i, h1, h2 => by
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨h5, h6⟩ := (Bool.and_eq_true _ _).mp h3
    rcases Nat.eq_or_lt_of_le h1 with rfl | h7
    · exact ⟨Nat.blt_eq.mp h5, Nat.eq_of_beq_eq_true h6⟩
    · exact permFrom_spec (n := n) h4 i h7 (by omega)

theorem fixFrom_spec {S : ℕ} : ∀ {n c : ℕ}, fixFrom S n c = true →
    ∀ i, c ≤ i → i < c + n → digit16 S i = i
  | 0, _, _, _, h1, h2 => absurd h2 (not_lt.2 h1)
  | n + 1, c, h, i, h1, h2 => by
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h7
    · exact Nat.eq_of_beq_eq_true h3
    · exact fixFrom_spec (n := n) h4 i h7 (by omega)

theorem renum_lt {K T c : ℕ} (h : c < K) : renum K T c = digit16 T c := by
  rw [renum, Nat.blt_eq.mpr h]

theorem renum_ge {K T c : ℕ} (h : K ≤ c) : renum K T c = c := by
  have h1 : Nat.blt c K = false :=
    Bool.eq_false_iff.2 fun h2 => absurd (Nat.blt_eq.mp h2) (not_lt.2 h)
  rw [renum, h1]

variable {N K S T : ℕ}

theorem renum_renum (h : permOk N K S T = true) (c : ℕ) : renum K S (renum K T c) = c := by
  by_cases hc : c < K
  · obtain ⟨h1, h2⟩ := permFrom_spec ((Bool.and_eq_true _ _).mp h).1 c (Nat.zero_le c) (by omega)
    rw [renum_lt hc, renum_lt h1, h2]
  · rw [renum_ge (not_lt.1 hc), renum_ge (not_lt.1 hc)]

theorem renum_fix (h : permOk N K S T = true) (hN : N ≤ K) {c : ℕ} (hc : c < N) :
    renum K S c = c := by
  rw [renum_lt (hc.trans_le hN)]
  exact fixFrom_spec ((Bool.and_eq_true _ _).mp h).2 c (Nat.zero_le c) (by omega)

/-- The form in the new order. -/
def Form.renum (K T : ℕ) (f : Form) : Form :=
  f.map fun u => (Passage.renum K T u.1, u.2)

variable {bad : Finset ℝ} {V : ℝ → ℝ → ℕ → ℝ}

/-- **A form in the new order tends to zero** if the form does. -/
theorem Form.Vanishes.renum {f : Form} (hf : f.Vanishes bad V) (h : permOk N K S T = true) :
    (Form.renum K T f).Vanishes bad fun d x c => V d x (Passage.renum K S c) := by
  have e : (fun d x : ℝ => (Form.renum K T f).sum (fun l => evp l x)
      fun c => V d x (Passage.renum K S c)) = fun d x => f.sum (fun l => evp l x) (V d x) := by
    funext d x
    simp only [Form.renum, Form.sum, List.map_map, Function.comp_def, renum_renum h]
  rw [Form.Vanishes, e]
  exact hf

/-- **An equation between the first `N` functions and a column from `K` on is the same in both
orders.** -/
theorem rowForm_vanishes_of_renum (h : permOk N K S T = true) (hN : N ≤ K) {i : ℕ} {e : List ℤ}
    {m : Fin N → List ℤ}
    (hf : (rowForm (K + i) e m).Vanishes bad fun d x c => V d x (Passage.renum K S c)) :
    (rowForm (K + i) e m).Vanishes bad V := by
  have e1 : (fun d x : ℝ => (rowForm (K + i) e m).sum (fun l => evp l x)
      fun c => V d x (Passage.renum K S c)) =
        fun d x => (rowForm (K + i) e m).sum (fun l => evp l x) (V d x) := by
    funext d x
    simp only [rowForm, Form.sum, List.map_cons, renum_ge (Nat.le_add_right K i), List.map_ofFn,
      Function.comp_def, renum_fix h hN (Fin.is_lt _)]
  rw [Form.Vanishes, e1] at hf
  exact hf

end QED.FourLoop.LoopB.Passage

end

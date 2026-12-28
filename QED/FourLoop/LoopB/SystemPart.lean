/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelStored
public import QED.FourLoop.LoopB.ExtraRows
public import QED.FourLoop.Passage.RowStored

/-!
# Equations that two systems have in common

A system with further functions contains equations without them. If the same equations are stored
in the system of the first `n` functions, they hold there too. The two systems are compared entry
by entry, without the text of the equations.

* `keepRow`, `samePart`: **the test** that two stored systems have the same equations, for the
  functions below `n` that are not in a list `D`;
* `samePart_vanishes`: **an equation of the longer system holds in the shorter one**.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.NumberB

open Filter Topology
open QED.FourLoop.Passage QED.FourLoop.LoopB.Passage QED.FourLoop.LoopB.Families
open QED.FourLoop.Passage.Leg (eqLead eqCoef entL)
open QED.Algebra.RowCert (Side)

/-- The function `i` is below `n` and not in the list `D`. -/
def keepRow (n : ℕ) (D : List ℕ) (i : ℕ) : Bool :=
  and (Nat.blt i n) (!D.any fun k => Nat.beq k i)

/-- The entries of a column in the rows that are compared. -/
def keepEnt (n : ℕ) (D : List ℕ) (l : List (ℕ × List (List ℤ))) : List (ℕ × List (List ℤ)) :=
  l.filter fun p => keepRow n D p.1

/-- **The test of the common equations** of two systems, from the column `j` on. The columns of the
second one are the first columns; the others have no entry in the rows that are compared. -/
def samePart (n : ℕ) (D : List ℕ) : ℕ → List Col → List Col → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | j, s :: S, [] => and (keepEnt n D s.ent).isEmpty (samePart n D (j + 1) S [])
  | j, s :: S, t :: T => and (decide (keepEnt n D s.ent = keepEnt n D t.ent))
      (and (!keepRow n D j || decide (s.e = t.e)) (samePart n D (j + 1) S T))

theorem entL_keepEnt {n : ℕ} {D : List ℕ} {i : ℕ} (h : keepRow n D i = true) :
    ∀ l : List (ℕ × List (List ℤ)), entL i (keepEnt n D l) = entL i l
  | [] => rfl
  | p :: l => by
    have ih := entL_keepEnt h l
    have h1 (q : ℕ × List (List ℤ)) (m) :
        entL i (q :: m) = bif Nat.beq q.1 i then q.2.getD 0 [] else entL i m := rfl
    by_cases h2 : Nat.beq p.1 i = true
    · have h3 : p.1 = i := Nat.eq_of_beq_eq_true h2
      rw [keepEnt, List.filter_cons_of_pos (by rw [h3]; exact h), h1, h1, h2]
      rfl
    · have h3 : Nat.beq p.1 i = false := Bool.eq_false_iff.2 h2
      rw [h1, h3, Bool.cond_false, ← ih]
      by_cases h4 : keepRow n D p.1 = true
      · rw [keepEnt, List.filter_cons_of_pos
          (p := fun q : ℕ × List (List ℤ) => keepRow n D q.1) h4, h1, h3]
        rfl
      · rw [keepEnt, List.filter_cons_of_neg (p := fun q : ℕ × List (List ℤ) => keepRow n D q.1) h4]
        rfl

theorem samePart_coef {n : ℕ} {D : List ℕ} {i : ℕ} (h : keepRow n D i = true) :
    ∀ (j : ℕ) (S T : List Col), samePart n D j S T = true → ∀ k, eqCoef S i k = eqCoef T i k
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h1, _ => absurd h1 Bool.false_ne_true
  | j, s :: S, [], h1, k => by
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
    cases k with
    | zero =>
      have h4 := entL_keepEnt h s.ent
      rw [List.isEmpty_iff.1 h2] at h4
      exact h4.symm
    | succ k => exact samePart_coef h (j + 1) S [] h3 k
  | j, s :: S, t :: T, h1, k => by
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨_, h3⟩ := (Bool.and_eq_true _ _).mp h3
    cases k with
    | zero =>
      have h4 := entL_keepEnt h s.ent
      rw [of_decide_eq_true h2, entL_keepEnt h t.ent] at h4
      exact h4.symm
    | succ k => exact samePart_coef h (j + 1) S T h3 k

theorem samePart_lead {n : ℕ} {D : List ℕ} : ∀ (j : ℕ) (S T : List Col),
    samePart n D j S T = true → ∀ k < T.length, keepRow n D (j + k) = true →
      eqLead S k = eqLead T k
  | _, _, [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, [], _ :: _, h1, _, _, _ => absurd h1 Bool.false_ne_true
  | j, s :: S, t :: T, h1, k, hk, hi => by
    obtain ⟨_, h3⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h3
    cases k with
    | zero =>
      rw [Nat.add_zero] at hi
      rw [hi, Bool.not_true, Bool.false_or] at h2
      exact congrArg (fun e : List (List ℤ) => e.getD 0 []) (of_decide_eq_true h2)
    | succ k =>
      exact samePart_lead (j + 1) S T h3 k (Nat.lt_of_succ_lt_succ hk)
        (by rwa [Nat.add_right_comm, Nat.add_assoc])

/-- **An equation of the longer system holds in the shorter one**, if the stored systems pass the
test and the first functions are the same. -/
theorem samePart_vanishes {n N : ℕ} {D : List ℕ} {S T : List Col} {bad : Finset ℝ}
    {A : Fin N → Side} {B : Fin n → Side} (h : samePart n D 0 S T = true) (hT : T.length = n)
    (hn : n ≤ N) (hA : ∀ j : Fin n, A (j.castLE hn) = B j) {i : ℕ} (hi : keepRow n D i = true)
    (hv : (rowForm (N + i) (eqLead S i) fun j : Fin N => eqCoef S i j).Vanishes bad
      (extVal A N)) :
    (rowForm (n + i) (eqLead T i) fun j : Fin n => eqCoef T i j).Vanishes bad (extVal B n) := by
  have hin : i < n := Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp hi).1
  refine hv.congr fun x₀ _ _ => Eventually.of_forall fun p => ?_
  have h4 (j : Fin n) : extVal A N p.1 p.2 j = extVal B n p.1 p.2 j := by
    refine (extVal_fun _ p.1 p.2 (j.castLE hn)).trans (.trans ?_ (extVal_fun _ p.1 p.2 j).symm)
    simp only [fam, hA]
  have h5 : extVal A N p.1 p.2 (N + i) = extVal B n p.1 p.2 (n + i) := by
    refine (extVal_slope _ le_rfl p.1 p.2 ⟨i, hin.trans_le hn⟩).trans
      (.trans ?_ (extVal_slope _ le_rfl p.1 p.2 ⟨i, hin⟩).symm)
    simp only [← hA ⟨i, hin⟩, Fin.castLE_mk]
  have h6 (k : ℕ) (hk : n ≤ k) : eqCoef S i k = [] := by
    rw [samePart_coef hi 0 S T h, eqCoef, List.getD_eq_default _ _ (by omega)]
    rfl
  simp only [Form.sum, rowForm, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
  refine congrArg₂ _ ?_ ?_
  · rw [samePart_lead 0 S T h i (by omega) (by rwa [Nat.zero_add]), h5]
  · set g : ℕ → ℝ := fun k => evp (Packed.scaleL (-1) (eqCoef S i k)) p.2 *
      extVal A N p.1 p.2 k with hg
    have h7 : ∑ k ∈ Finset.range n, g k = ∑ k ∈ Finset.range N, g k :=
      Finset.sum_subset (Finset.range_subset_range.2 hn) fun k _ hk => by
        have h8 := h6 k (Nat.not_lt.1 fun h7 => hk (Finset.mem_range.2 h7))
        simp [hg, h8, Packed.evp_scaleL]
    refine (Fin.sum_univ_eq_sum_range g N).trans (h7.symm.trans ?_)
    refine (Fin.sum_univ_eq_sum_range g n).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    simp only [hg, Function.comp_apply]
    rw [samePart_coef hi 0 S T h, h4]

end QED.FourLoop.LoopB.NumberB

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.ConvergentLabels

/-!
# Labels whose numerators leave no term

If no monomial of the lines of a label belongs to its numerators, then the test `convLab` has no
inequality to check. The patterns of `CvSet` need at least one term, so these labels are tested one
by one.

* `emptyOk`: the test of one label, with a stored list of monomials, and `convLab_of_empty`;
* `EmptyAll`: all labels of a list pass `convLab`;
* `hasOr S Z`: the test for the labels of the patterns `S` and of the list `Z`.
-/

@[expose] public section

namespace QED.FourLoop.LoopA.Families

open QED.Algebra.CompactCert (dgt rec_eq)
open QED.DimReg.GaussCert
open QED.FourLoop.LoopB

/-- **The test of a label without a term**: the family `k`, the numerators `z`, the stored list `M`
and the set `p` of the lines. -/
noncomputable def emptyOk (k : ℕ) (z : List ℕ) (M : List (ℕ × ℕ × List (List (List ℕ))))
    (p κ : ℕ) : Bool :=
  Nat.beq (κ / 16 ^ 14) k && (Nat.blt k 2 && (decide (numsL 14 κ = z) && (Nat.ble z.length 2 &&
    (((List.range 14).all fun i => (Nat.testBit p i).beq (Nat.blt 0 (dgt κ i - 6))) &&
      (((List.range 14).all fun a => Nat.blt a (prob.sec k).N || Nat.ble (dgt κ a) 6) &&
        (filtC p M).isEmpty)))))

/-- A label of any family without a term passes the check `Prob.packConv`. -/
theorem packConv_of_empty {P : Prob} {N : ℕ} {bs : ℕ → List (List ℕ)} {p κ : ℕ}
    {M : List (ℕ × ℕ × List (List (List ℕ)))} (hM : P.fullC (κ / 16 ^ N) (numsL N κ) = M)
    (h4 : Nat.ble (numsL N κ).length 2 = true) (hN : (P.sec (κ / 16 ^ N)).N ≤ N)
    (h5 : ((List.range N).all fun i => (Nat.testBit p i).beq (Nat.blt 0 (dgt κ i - 6))) = true)
    (h6 : ((List.range N).all fun a => Nat.blt a (P.sec (κ / 16 ^ N)).N ||
      Nat.ble (dgt κ a) 6) = true) (h7 : (filtC p M).isEmpty = true) :
    P.packConv N bs κ = true := by
  have h8 : P.choices (κ / 16 ^ N) ((List.range (P.sec (κ / 16 ^ N)).N).filter
      fun i => Nat.blt 0 (dgt κ i - 6)) (numsL N κ) = [] := by
    rw [P.choices_eq _ p _ _ fun i hi => (beq_iff_eq.1 (List.all_eq_true.1 h5 i
      (List.mem_range.2 (hi.trans_le hN)))).symm, hM]
    exact List.isEmpty_iff.1 h7
  rw [Prob.choices, List.filter_eq_nil_iff] at h8
  simp only [Prob.packConv, Bool.and_eq_true]
  refine ⟨h6, h4, List.all_eq_true.2 fun ch hch => ?_⟩
  have h9 := h8 _ (List.mem_map_of_mem hch)
  simp only [Bool.not_eq_true, Bool.not_eq_false'] at h9
  rw [Prob.choiceOk]
  simp only [h9, Bool.true_or]

private theorem sec_le : ∀ k < 2, (prob.sec k).N ≤ 14 := by decide

/-- A label without a term passes the test of the convergence. -/
theorem convLab_of_empty {k : ℕ} {z : List ℕ} {M : List (ℕ × ℕ × List (List (List ℕ)))}
    (hM : prob.Stored 14 baseTable k z M) {p κ : ℕ} (h : emptyOk k z M p κ = true) :
    convLab κ = true := by
  unfold emptyOk at h
  obtain ⟨h1, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h2, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h3, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h4, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h5, h⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h6, h7⟩ := (Bool.and_eq_true _ _).mp h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h3 := of_decide_eq_true h3
  have h8 : (prob.sec k).N ≤ 14 := sec_le k (Nat.le_of_ble_eq_true h2)
  have key : prob.packConv 14 baseTable κ = true := by
    refine packConv_of_empty (M := M) (p := p) ?_ ?_ ?_ h5 ?_ h7
    · rw [h1, h3]; exact hM.eq
    · rw [h3]; exact h4
    · rw [h1]; exact h8
    · rw [h1]; exact h6
  rw [convLab, h1, h2, key, Bool.true_and]

/-- **All labels of the list converge.** -/
def EmptyAll (Z : List ℕ) : Prop := ∀ κ ∈ Z, convLab κ = true

theorem EmptyAll.nil : EmptyAll [] := fun _ h => absurd h List.not_mem_nil

theorem EmptyAll.cons {κ : ℕ} {Z : List ℕ} (h : convLab κ = true) (hZ : EmptyAll Z) :
    EmptyAll (κ :: Z) := List.forall_mem_cons.2 ⟨h, hZ⟩

/-- Whether the number is in the list. -/
noncomputable def memN (Z : List ℕ) (κ : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => cif Nat.beq a κ then true else ih) Z

theorem mem_of_memN {κ : ℕ} : ∀ {Z : List ℕ}, memN Z κ = true → κ ∈ Z
  | [], h => absurd h Bool.false_ne_true
  | a :: Z, h => by
    have h' : (cif Nat.beq a κ then true else memN Z κ) = true := h
    rw [rec_eq] at h'
    split_ifs at h' with h1
    · rw [Nat.eq_of_beq_eq_true h1]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_memN h')

/-- The second test is computed only if the first one fails. -/
noncomputable def orElse (a b : Bool) : Bool := cif a then true else b

theorem or_of_orElse {a b : Bool} (h : orElse a b = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

/-- The labels of the patterns `S` and of the list `Z`. -/
noncomputable def hasOr (S : CvSet) (Z : List ℕ) (κ : ℕ) : Bool := orElse (S.has κ) (memN Z κ)

/-- **A label which passes the test passes `convLab`.** -/
theorem convLab_of_hasOr {S : CvSet} {Z : List ℕ} (hS : CvSet.All S) (hZ : EmptyAll Z) (κ : ℕ)
    (h : hasOr S Z κ = true) : convLab κ = true := by
  unfold hasOr at h
  rcases or_of_orElse h with h1 | h2
  · exact CvSet.All.convLab hS κ h1
  · exact hZ κ (mem_of_memN h2)

end QED.FourLoop.LoopA.Families

end

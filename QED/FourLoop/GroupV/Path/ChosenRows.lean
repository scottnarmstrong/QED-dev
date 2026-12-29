/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.ChosenSums

/-!
# The coefficients of a group are enough

In a group of lanes a coefficient counts only if its label has an entry there. The test
`chosenRowHolds` adds the products of the chosen coefficients. If these are all coefficients whose
label has an entry in the group, then the sums are those of `insertionHolds`, and the row passes
this test.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert
open QED.Algebra.RatCert.Replay
open QED.Algebra.CompactCert (force force_eq rec_eq)

noncomputable section

/-- What a product adds to a sum. -/
private theorem productFast_add (L : Label) (g : ℕ) (s : Bool) (x r : ℕ) :
    productFast L g s x r = productFast L g s x 0 + r := by
  simp only [productFast, withGroupValueFast_eq]
  rw [withGroupValue_eq, withGroupValue_eq]
  rcases groupValue L.vs g with _ | ⟨k, s', v⟩
  · simp
  · dsimp only
    split_ifs <;> simp

/-- The product of a coefficient is `0` if its label has no entry in the group. -/
theorem termProduct_of_termOccurs (c : DigitClass) (g : ℕ) (s : Bool)
    (u : StoredValue × Label × ℕ) (h : termOccurs g u = 0) : termProduct c g s u = 0 := by
  obtain ⟨V, L, a⟩ := u
  have h1 : occursIn g L = false := by
    cases h2 : occursIn g L with
    | false => rfl
    | true => simp [termOccurs, h2] at h
  have h3 (s : Bool) (x : ℕ) : productFast L g s x 0 = 0 := by
    rw [productFast, withGroupValueFast]
    rw [occursIn] at h1
    cases h2 : labelFromGroup g L with
    | z => rfl
    | c => simp [h2] at h1
  simp only [termProduct, h3]
  cases Nat.ble (numeratorBias c V a) (numeratorDigits c V a) <;> rfl

/-- The sum over a record is the sum of the products of its coefficients. -/
private theorem recordSum_eq (c : DigitClass) (g : ℕ) (s : Bool) (V : StoredValue) :
    ∀ (labs : List Label) (a : ℕ), recordSum c g s V labs a =
      ((labs.zipIdx a).map fun u => termProduct c g s (V, u)).sum
  | [], _ => rfl
  | L :: labs, a => by
    have h : recordSum c g s V (L :: labs) a =
        cif Nat.ble (numeratorBias c V a) (numeratorDigits c V a) then
          productFast L g s (Nat.sub (numeratorDigits c V a) (numeratorBias c V a))
            (force (Nat.succ a) (recordSum c g s V labs))
        else productFast L g (Bool.not s) (Nat.sub (numeratorBias c V a) (numeratorDigits c V a))
          (force (Nat.succ a) (recordSum c g s V labs)) := by
      change GroupValues.rec (motive := fun _ => ℕ) (force (Nat.succ a) (recordSum c g s V labs))
        (fun _ _ _ _ _ _ => cif Nat.ble (numeratorBias c V a) (numeratorDigits c V a) then
          productFast L g s (Nat.sub (numeratorDigits c V a) (numeratorBias c V a))
            (force (Nat.succ a) (recordSum c g s V labs))
        else productFast L g (Bool.not s) (Nat.sub (numeratorBias c V a) (numeratorDigits c V a))
          (force (Nat.succ a) (recordSum c g s V labs))) (labelFromGroup g L) = _
      cases hl : labelFromGroup g L with
      | z =>
        simp only [productFast, withGroupValueFast, hl]
        cases Nat.ble (numeratorBias c V a) (numeratorDigits c V a) <;> rfl
      | c => rfl
    rw [h, List.zipIdx_cons, List.map_cons, List.sum_cons, ← recordSum_eq c g s V labs (a + 1)]
    simp only [termProduct, force_eq]
    rw [productFast_add L g s, productFast_add L g (!s)]
    cases Nat.ble (numeratorBias c V a) (numeratorDigits c V a) <;> rfl

/-- The sum over all records is the sum of the products of all coefficients. -/
theorem recordsSum_eq (c : DigitClass) (g : ℕ) (s : Bool) :
    ∀ parts : List (StoredValue × List Label),
      recordsSum c g s parts = ((rowTerms parts).map (termProduct c g s)).sum
  | [] => rfl
  | q :: parts => by
    have h : recordsSum c g s (q :: parts) = recordSum c g s q.1 q.2 0 + recordsSum c g s parts :=
      rfl
    rw [h, recordsSum_eq c g s parts, recordSum_eq, rowTerms, rowTerms, List.flatMap_cons,
      List.map_append, List.sum_append, List.map_map]
    rfl

/-- **A row that passes the test with the chosen coefficients passes the test.** The chosen
coefficients must be as many as there are coefficients whose label has an entry in the group. -/
theorem insertionHolds_of_chosen {F : ℕ → Factor} {P : PackParams} {g : ℕ} {R : ChosenRow}
    (hR : R.terms.toList [] = rowTerms R.row.parts)
    (hc : chosenSum (termOccurs g) R.terms (R.choice g) =
      ((rowTerms R.row.parts).map (termOccurs g)).sum)
    (h : chosenRowHolds F P g R = true) : insertionHolds F P g R.row = true := by
  have h1 (s : Bool) : chosenSum (termProduct (R.row.cls g) g s) R.terms (R.choice g) =
      recordsSum (R.row.cls g) g s R.row.parts := by
    rw [recordsSum_eq, ← hR]
    exact chosenSum_eq_of_count (termProduct_of_termOccurs _ g s) (hR ▸ hc)
  rwa [chosenRowHolds, h1, h1] at h

end

end QED.FourLoop.GroupV.Path

end

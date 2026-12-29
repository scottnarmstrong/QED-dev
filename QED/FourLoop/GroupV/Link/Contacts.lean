/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Entries

/-!
# A counterterm on an electron line as mass insertions
-/

@[expose] public section

open QED.ThreeLoopE.SetETrace
open QED.OrderNine (Ct)

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- A counterterm between two lines is a sum of one line and of two lines. -/
theorem contact_between_lines : ContactBetweenLines := by
  intro D p c b r hp
  let a := countertermCoeff D.d₂ r
  let m := countertermCoeff D.dm r
  let P := seCtProp c p b
  change (-P) * seCtIns a m c p b * (-P) = -(a • -P) + (m - a) • (-P) ^ 2
  have h := congrArg (fun x : SeCtDual => -x) (seCtSlot_one hp a m c b)
  change -(-(P * seCtIns a m c p b * P)) =
    -((-a) • P ^ (0 + 1) + (a - m) • P ^ (1 + 1)) at h
  simpa only [Nat.reduceAdd, pow_one, pow_two, neg_mul, mul_neg, neg_neg, neg_add,
    smul_neg, ← neg_smul, neg_sub] using h

/-- The coefficient of a power above the number of contacts vanishes. -/
private theorem lineCoeff_eq_zero_of_length_lt (D : Ct) (L : List ℕ) {k : ℕ}
    (hk : L.length < k) : insertionCoeff D L k = 0 := by
  induction L generalizing k with
  | nil =>
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    simp [insertionCoeff, unitCoefficients, hk0]
  | cons r L ih =>
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ k =>
      have hk' : L.length < k := Nat.lt_of_succ_lt_succ hk
      simp [insertionCoeff, ih hk', ih (Nat.lt_trans hk' (Nat.lt_succ_self k))]

/-- The first contact is on the right of the others in the ordered product. -/
private theorem string_cons (Y : SeCtDual) (B : ℕ → SeCtDual) (r : ℕ) (L : List ℕ) :
    lineWithContacts Y B (r :: L) = lineWithContacts Y B L * (B r * Y) := by
  simp only [lineWithContacts, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton,
    mul_assoc]

/-- Multiplication by a contact and a propagator gives two consecutive powers. -/
private theorem pow_mul_contact {Y B : SeCtDual} {a u : ℂ}
    (h : Y * B * Y = a • Y + u • Y ^ 2) (k : ℕ) :
    Y ^ (k + 1) * (B * Y) = a • Y ^ (k + 1) + u • Y ^ (k + 2) := by
  calc
    _ = Y ^ k * (Y * B * Y) := by simp only [pow_succ Y k, mul_assoc]
    _ = _ := by rw [h, mul_add, mul_smul_comm, mul_smul_comm, ← pow_succ, ← pow_add]

/-- The coefficient recurrence shifts the terms that gain a propagator by one index. -/
private theorem lineCoeff_sum_cons (D : Ct) (Y : SeCtDual) (r : ℕ) (L : List ℕ) :
    (∑ k ∈ Finset.range (L.length + 1),
      ((-countertermCoeff D.d₂ r * insertionCoeff D L k) • Y ^ (k + 1) +
        (insertionSeries D r * insertionCoeff D L k) • Y ^ (k + 2))) =
    ∑ k ∈ Finset.range ((r :: L).length + 1), insertionCoeff D (r :: L) k • Y ^ (k + 1) := by
  simp only [List.length_cons, insertionCoeff, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ _ (L.length + 1)]
    simp [lineCoeff_eq_zero_of_length_lt D L (Nat.lt_succ_self L.length)]
  · rw [Finset.sum_range_succ' _ (L.length + 1)]
    simp

/-- A line with a list of counterterms as a sum of powers of the propagator; from the statements it
depends on. -/
theorem lineWithContacts_eq_of : ContactBetweenLines → LineWithContactsEq := by
  intro hD D p c b L hp
  let Y := -seCtProp c p b
  change lineWithContacts Y (contactVertex D p c b) L =
    ∑ k ∈ Finset.range (L.length + 1), insertionCoeff D L k • Y ^ (k + 1)
  induction L with
  | nil => simp [lineWithContacts, insertionCoeff, unitCoefficients]
  | cons r L ih =>
    have hc : Y * contactVertex D p c b r * Y = (-countertermCoeff D.d₂ r) • Y +
        insertionSeries D r • Y ^ 2 := by
      simpa only [neg_smul] using hD D p c b r hp
    rw [string_cons, ih, Finset.sum_mul, ← lineCoeff_sum_cons]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, pow_mul_contact hc k, smul_add, smul_smul, smul_smul,
      mul_comm (insertionCoeff D L k) (-countertermCoeff D.d₂ r),
          mul_comm (insertionCoeff D L k) (insertionSeries D r)]

end

end QED.FourLoop.GroupV.Link

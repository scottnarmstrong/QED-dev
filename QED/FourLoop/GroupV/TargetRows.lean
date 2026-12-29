/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Hosts
public import QED.Algebra.CompactCert.Label

/-!
# The stored rows of a target

A row is a number of 256 bits: 64 bits label, 8 bits mark, seven fields of 24 bits with the
coefficients of
`(d - 4) ^ i`, each with `2 ^ 23` added. The mark is 0, or 1 plus the place of the entry of `zeros`
that shows that
the label belongs to a zero sector. A chunk is a number with 32 rows; a row `0` is not there. The
rows of
one host are one block, sorted by the label.
-/

open Finset
open QED.Algebra.CompactCert (dgt)

@[expose] public section

namespace QED.FourLoop.GroupV.TargetRows

/-! ### Reading -/

/-- The number of the row `i` of the chunk `s`. -/
def rowAt (s i : ℕ) : ℕ := s / 2 ^ (256 * i) % 2 ^ 256

/-- The numbers of the 32 rows of a chunk. -/
def chunkRows (s : ℕ) : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
      26, 27, 28,
    29, 30, 31].map (rowAt s)

/-- The numbers of the rows of a list of chunks. -/
def rowNumbers (l : List ℕ) : List ℕ :=
  List.rec [] (fun s _ ih => List.rec ih (fun r _ ih' => bif Nat.beq r 0 then ih' else r :: ih')
      (chunkRows s)) l

/-- The label of a row. -/
def label (r : ℕ) : ℕ := r % 2 ^ 64
/-- The mark of a row: `0`, or one plus the place of an entry of `zeros`. -/
def zeroMark (r : ℕ) : ℕ := r / 2 ^ 64 % 2 ^ 8
/-- The coefficient of `(d - 4) ^ i`. -/
def coefficient (r i : ℕ) : ℤ := Int.subNatNat (r / 2 ^ (72 + 24 * i) % 2 ^ 24) (2 ^ 23)
/-- The seven coefficients of a row. -/
def coefficients (r : ℕ) : List ℤ :=
    [coefficient r 0, coefficient r 1, coefficient r 2, coefficient r 3, coefficient r 4,
    coefficient r 5, coefficient r 6]
/-- A row: the label and the coefficients. -/
def labelledCoefficients (r : ℕ) : ℕ × List ℤ := (label r, coefficients r)

/-- The coefficients have at most 23 bits. -/
theorem abs_coefficient_le (r i : ℕ) : |coefficient r i| ≤ 2 ^ 23 := by
  have h : r / 2 ^ (72 + 24 * i) % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by positivity)
  rw [coefficient, Int.subNatNat_eq_coe, abs_le]
  constructor <;> push_cast <;> omega

/-! ### The tests of a block -/

/-- The labels increase strictly, beginning after `a`. -/
def labelsIncrease (a : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun r _ ih a => bif Nat.blt a (label r) then ih (label r) else false) l a

/-- The label belongs to the host `k` and the powers of the last three variables are not positive;
a mark `m` gives an entry of `Z` for the label. -/
def isRowOfHost (k : ℕ) (Z : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  Nat.beq (label r / 16 ^ 14) k && (Nat.ble (dgt (label r) 11) 6 && (Nat.ble (dgt (label r) 12) 6 &&
    (Nat.ble (dgt (label r) 13) 6 &&
        (Nat.beq (zeroMark r) 0 || ((Z[zeroMark r - 1]?).elim false fun z =>
      (List.range 11).all fun i => z.1.testBit i || Nat.ble (dgt (label r) i) 6)))))

/-- **A block**: the rows of the host `k`. -/
structure Block (k : Fin 17) (l : List ℕ) : Prop where
  sorted : labelsIncrease 0 (rowNumbers l) = true
  ok : (rowNumbers l).all (isRowOfHost k (zeros k)) = true

/-- The meaning of the test `labelsIncrease`. -/
theorem pairwise_of_labelsIncrease : ∀ (l : List ℕ) (a : ℕ), labelsIncrease a l = true →
    (∀ r ∈ l, a < label r) ∧ l.Pairwise fun r r' => label r < label r'
  | [], _, _ => by simp
  | r :: l, a, h => by
    have h' : (bif Nat.blt a (label r) then labelsIncrease (label r) l else false) = true := h
    cases h1 : Nat.blt a (label r) with
    | false => rw [h1] at h'; exact absurd h' (by simp)
    | true =>
      rw [h1] at h'
      obtain ⟨h2, h3⟩ := pairwise_of_labelsIncrease l (label r) h'
      have h1 := Nat.blt_eq.mp h1
      refine ⟨fun x hx => ?_, List.pairwise_cons.2 ⟨h2, h3⟩⟩
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [h1, h1.trans (h2 x hx)]

end QED.FourLoop.GroupV.TargetRows

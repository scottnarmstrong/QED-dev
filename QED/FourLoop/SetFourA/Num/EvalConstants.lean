/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalImag
public import QED.FourLoop.SetFourA.Num.EvalLane
public import QED.FourLoop.SetFourA.Num.EvalLog
public import QED.FourLoop.SetFourA.Num.EvalPolar
import Mathlib.Tactic.NormNum

/-!
# All constants for one precision

`Constants` contains the tables and the coefficient lists for one number of binary places. If
`Constants.ok` evaluates to `true`, all functions of the evaluation have the stated errors.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

noncomputable section

/-- The tables and the coefficients for one precision. -/
structure Constants where
  /-- The tables of logarithms and arctangents, with the number of binary places. -/
  table : Table
  /-- The coefficients of `arctan x / x` for `x ^ 2 ≤ 1 / 16`. -/
  angleTerms : Series
  /-- The coefficients of the vacuum polarization at small momentum. -/
  polarTerms : Series
  /-- The Bernoulli series for `‖L‖ ^ 2 ≤ 39 / 2 ^ 14`. -/
  bernoulliTiny : PairSeries
  /-- The Bernoulli series for `‖L‖ ^ 2 ≤ 39 / 2 ^ 8`. -/
  bernoulliSmall : PairSeries
  /-- The Bernoulli series for `‖L‖ ^ 2 ≤ 39 / 2 ^ 5`. -/
  bernoulliMedium : PairSeries
  /-- The Bernoulli series for `‖L‖ ^ 2 ≤ 13 / 4`. -/
  bernoulliFull : PairSeries

/-- The number of binary places. -/
def Constants.bits (C : Constants) : ℕ := C.table.bits

/-- The largest precision for which the constants are proved. It is limited only by the length of
the table of the Bernoulli numbers, see `largestBits_le`. -/
def largestBits : ℕ := 336

/-- The table of the Bernoulli numbers is long enough for the largest precision. -/
theorem largestBits_le : 2 * largestBits ≤ 7 * bernoulliCount := by decide

/-- The test of all constants. The precision has to be between 1 and `largestBits`. -/
def Constants.ok (C : Constants) : Bool :=
  C.table.ok && (Nat.ble 1 C.bits && (Nat.ble C.bits largestBits &&
    (C.angleTerms.same (oddSeriesOf C.bits ((C.bits + 4) / 4)) &&
      (C.polarTerms.same (polarSeriesOf C.bits ((C.bits + 3) / 4)) &&
        (Nat.ble 1 (bernoulliTerm C.bits 0) &&
          (C.bernoulliTiny.same (bernoulliSeries C.bits (C.bits / 14)) &&
            (C.bernoulliSmall.same (bernoulliSeries C.bits (C.bits / 8)) &&
              (C.bernoulliMedium.same (bernoulliSeries C.bits (C.bits / 5)) &&
                C.bernoulliFull.same (bernoulliSeries C.bits ((2 * C.bits - 1) / 7))))))))))

/-- Constants that pass the test. -/
structure Constants.Valid (C : Constants) : Prop where
  table : C.table.Valid
  pos : 1 ≤ C.bits
  le : C.bits ≤ largestBits
  angleTerms : C.angleTerms = oddSeriesOf C.bits ((C.bits + 4) / 4)
  polarTerms : C.polarTerms = polarSeriesOf C.bits ((C.bits + 3) / 4)
  bernoulliTerm : 0 < bernoulliTerm C.bits 0
  bernoulliTiny : C.bernoulliTiny = bernoulliSeries C.bits (C.bits / 14)
  bernoulliSmall : C.bernoulliSmall = bernoulliSeries C.bits (C.bits / 8)
  bernoulliMedium : C.bernoulliMedium = bernoulliSeries C.bits (C.bits / 5)
  bernoulliFull : C.bernoulliFull = bernoulliSeries C.bits ((2 * C.bits - 1) / 7)

theorem Constants.valid_of_ok {C : Constants} (h : C.ok = true) : C.Valid := by
  unfold Constants.ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨Table.valid_of_ok h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3,
    Series.eq_of_same h4, Series.eq_of_same h5, Nat.le_of_ble_eq_true h6,
    PairSeries.eq_of_same h7, PairSeries.eq_of_same h8, PairSeries.eq_of_same h9,
    PairSeries.eq_of_same h10⟩

variable {C : Constants}

theorem Constants.Valid.bits_le (h : C.Valid) : C.bits ≤ 512 := h.le.trans (by decide)

/-- The logarithm, with an error of at most 10 units. -/
theorem Constants.Valid.log (h : C.Valid) {x : ℕ} (hx : x ≠ 0)
    (h1 : C.bits ≤ binaryExponent x + 512) (h2 : binaryExponent x ≤ C.bits + 512) :
    |(logShifted C.table x : ℝ)
      - 2 ^ C.bits * (512 * Real.log 2 + Real.log (scaled C.bits x))| ≤ 10 :=
  logShifted_error h.table hx h1 h2

/-- The arctangent, with an error of at most 6 units. -/
theorem Constants.Valid.arctan (h : C.Valid) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |(arctanQuot C.table n d : ℝ) - 2 ^ C.bits * Real.arctan (n / d)| ≤ 6 :=
  arctanQuot_error h.table n hd

/-- The quotient `arctan x / x` from `x ^ 2 ≤ 1 / 16`, with an error of at most 4 units. -/
theorem Constants.Valid.arctanSeries (h : C.Valid) {y : ℕ} (hy : 16 * y ≤ 2 ^ C.bits) {x : ℝ}
    (hx : x ≠ 0) (hxy : x ^ 2 = scaled C.bits y) :
    |(Eval.arctanSeries C.bits C.angleTerms y : ℝ) - 2 ^ C.bits * (Real.arctan x / x)| ≤ 4 := by
  rw [h.angleTerms]
  exact arctanSeries_error (by omega) hy hx hxy

/-- The vacuum polarization at small momentum, with an error of at most 2 units. -/
theorem Constants.Valid.polar (h : C.Valid) {a : ℕ} (ha : 4 * a ≤ 2 ^ C.bits) :
    |(polarSeries C.bits C.polarTerms a : ℝ)
      - 2 ^ C.bits * polarIntegral (scaled C.bits a)| ≤ 2 := by
  have h1 := h.pos
  rw [h.polarTerms]
  exact polarSeries_error (by omega) (by omega) ha

/-- The imaginary part of the Bernoulli series, with an error of at most 110 units. -/
theorem Constants.Valid.bernoulli (h : C.Valid) {a b : ℕ}
    (hab : scaled C.bits a ^ 2 + scaled C.bits b ^ 2 ≤ 13 / 4) :
    |(bernoulliPair C.bits C.bernoulliFull a b : ℝ)
      - 2 ^ C.bits * (8 + bernoulliIm (scaled C.bits a) (scaled C.bits b))| ≤ 110 := by
  have h1 := h.pos
  have h2 := h.le
  have h3 := largestBits_le
  rw [h.bernoulliFull]
  exact bernoulliPair_full (by omega) (by omega) h.bernoulliTerm hab

end

end QED.FourLoop.SetFourA.Num.Eval
end

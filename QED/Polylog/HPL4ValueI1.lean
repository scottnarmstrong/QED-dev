/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4ValueI1W4
public import QED.Polylog.HPL4ValueI1W5

/-!
# The constant of the last integral of the three-loop master `I1`, as words at `1`

The finite parts over `g` of the two charts of the last integrand add up to a combination of words
in the letters `0, 1, -1, qa, qb` at `y = g / (1 + g) = 1`, with factors `ζ(2)`, `ζ(3)`, `ζ(5)`.
`i1Words_eq` evaluates this combination. The words of weight four and five are in
`HPL4ValueI1W4` and `HPL4ValueI1W5`, the others in this file (generated data, checked by the
kernel). `combEval_congr` compares two combinations with the same words.
-/

@[expose] public section

open Real QED.Polylog.HPL

namespace QED.Polylog.HPL4

/-- Two integer combinations of words that agree after collecting have the same value. -/
theorem combEval_congr {c d : List (ℤ × List Letter4)}
    (h : (Trie4.add (.ofList 1 c) (.ofList (-1) d)).isZero = true) (φ : List Letter4 → ℝ) :
    combEval φ c = combEval φ d := by
  have := Trie4.val_of_isZero h φ
  rw [Trie4.val_add, Trie4.val_ofList, Trie4.val_ofList] at this
  push_cast at this
  linarith

/-- The words of weight 2 of the total. -/
def i1W2 : List (ℤ × List Letter4) := [
  (-1, [.zero, .one]), (-8, [.zero, .qb]), (6, [.zero, .negOne])]

/-- The value of `i1W2`. -/
theorem i1W2_eval : combEval (fun w => hpl4 w 1) i1W2 =
    HplCertK.val [(3, ⟨1, 5⟩)] :=
  Cert4.eval_eq
    { scale := 1
      rows := [
    ⟨-2, .sq [.zero, .negOne], []⟩]
      rest := [
  (-1, [.zero, .one]), (4, [.zero, .negOne])] } (by decide +kernel)

/-- Twice the words of weight 3 of the total. -/
def i1W3 : List (ℤ × List Letter4) := [
  (15, [.zero, .zero, .one]), (-11, [.zero, .zero, .negOne]), (-6, [.zero, .one, .one]),
  (16, [.zero, .qb, .one]), (-10, [.zero, .negOne, .one]), (-16, [.zero, .negOne, .qb]),
  (8, [.zero, .negOne, .negOne]), (-6, [.negOne, .zero, .one]), (-16, [.negOne, .zero, .qb]),
  (12, [.negOne, .zero, .negOne])]

/-- The value of `i1W3`. -/
theorem i1W3_eval : combEval (fun w => hpl4 w 1) i1W3 =
    HplCertK.val [(5, ⟨1, 3⟩), (6, ⟨1, 5⟩)] :=
  Cert4.eval_eq
    { scale := 1
      rows := [
    ⟨-8, .mob [.zero, .qb, .one], []⟩,
    ⟨-8, .mob [.zero, .qb, .negOne], []⟩,
    ⟨-4, .sq [.zero, .negOne], [.negOne]⟩]
      rest := [
  (15, [.zero, .zero, .one]), (-11, [.zero, .zero, .negOne]), (-6, [.zero, .one, .one]),
  (-2, [.zero, .negOne, .one]), (8, [.zero, .negOne, .negOne]), (-6, [.negOne, .zero, .one]),
  (8, [.negOne, .zero, .negOne])] } (by decide +kernel)

/-- Four times the words of weight 3 with the factor `ζ(2)`. -/
def i1W3Z2 : List (ℤ × List Letter4) := [
  (7, [.zero, .zero, .one]), (16, [.zero, .zero, .qb]), (-7, [.zero, .zero, .negOne]),
  (58, [.zero, .one, .one]), (-48, [.zero, .one, .qb]), (-30, [.zero, .one, .negOne]),
  (-48, [.zero, .qb, .one]), (16, [.zero, .qb, .negOne]), (-30, [.zero, .negOne, .one]),
  (16, [.zero, .negOne, .qb]), (6, [.zero, .negOne, .negOne]), (26, [.negOne, .zero, .one]),
  (-32, [.negOne, .zero, .qb]), (-26, [.negOne, .zero, .negOne]),
  (-8, [.negOne, .negOne, .negOne])]

/-- The value of `i1W3Z2`. -/
theorem i1W3Z2_eval : combEval (fun w => hpl4 w 1) i1W3Z2 =
    HplCertK.val [(5, ⟨26, 0⟩), (6, ⟨3, 1⟩), (8, ⟨-4, 2⟩)] :=
  Cert4.eval_eq
    { scale := 1
      rows := [
    ⟨2, .sq [.zero, .zero, .negOne], []⟩,
    ⟨-12, .sq [.zero, .one, .negOne], []⟩,
    ⟨-12, .sq [.zero, .negOne, .one], []⟩,
    ⟨-8, .sq [.zero, .negOne], [.negOne]⟩]
      rest := [
  (7, [.zero, .zero, .one]), (-5, [.zero, .zero, .negOne]), (58, [.zero, .one, .one]),
  (-42, [.zero, .one, .negOne]), (-42, [.zero, .negOne, .one]), (-10, [.zero, .negOne, .negOne]),
  (26, [.negOne, .zero, .one]), (-34, [.negOne, .zero, .negOne]),
  (-8, [.negOne, .negOne, .negOne])] } (by decide +kernel)

/-- Twice the words of lower weight with the factor `ζ(2)`. -/
def i1WZ2 : List (ℤ × List Letter4) := [
  (-2, []), (-7, [.zero, .one]), (7, [.zero, .negOne]), (8, [.negOne]), (-2, [.negOne, .negOne])]

/-- The value of `i1WZ2`. -/
theorem i1WZ2_eval : combEval (fun w => hpl4 w 1) i1WZ2 =
    HplCertK.val [(1, ⟨-2, 0⟩), (2, ⟨8, 0⟩), (3, ⟨-7, 11⟩), (4, ⟨-1, 0⟩)] :=
  Cert4.eval_eq
    { scale := 1
      rows := []
      rest := [
  (-2, []), (-7, [.zero, .one]), (7, [.zero, .negOne]), (8, [.negOne]), (-2, [.negOne, .negOne])] }
    (by decide +kernel)

/-- Twice the words with the factor `ζ(3)`. -/
def i1WZ3 : List (ℤ × List Letter4) := [
  (2, []), (3, [.zero, .one]), (-3, [.zero, .negOne]), (-1, [.negOne]), (1, [.negOne, .negOne])]

/-- The value of `i1WZ3`. -/
theorem i1WZ3_eval : combEval (fun w => hpl4 w 1) i1WZ3 =
    HplCertK.val [(1, ⟨2, 0⟩), (2, ⟨-1, 0⟩), (3, ⟨1, 3⟩), (4, ⟨1, 1⟩)] :=
  Cert4.eval_eq
    { scale := 1
      rows := []
      rest := [
  (2, []), (3, [.zero, .one]), (-3, [.zero, .negOne]), (-1, [.negOne]), (1, [.negOne, .negOne])] }
    (by decide +kernel)

/-- Forty times the words with the factor `ζ(2)²`. -/
def i1WZ22 : List (ℤ × List Letter4) := [
  (89, []), (-205, [.negOne])]

/-- The value of `i1WZ22`. -/
theorem i1WZ22_eval : combEval (fun w => hpl4 w 1) i1WZ22 =
    HplCertK.val [(1, ⟨89, 0⟩), (2, ⟨-205, 0⟩)] :=
  Cert4.eval_eq
    { scale := 1
      rows := []
      rest := [
  (89, []), (-205, [.negOne])] } (by decide +kernel)

/-- **The value of the words of the last integral.** -/
theorem i1Words_eq :
    1 / 4 * combEval (fun w => hpl4 w 1) i1W5 + 1 / 2 * combEval (fun w => hpl4 w 1) i1W4 +
      1 / 2 * combEval (fun w => hpl4 w 1) i1W3 + combEval (fun w => hpl4 w 1) i1W2 +
      π ^ 2 / 6 * (1 / 4 * combEval (fun w => hpl4 w 1) i1W3Z2 +
        1 / 2 * combEval (fun w => hpl4 w 1) i1WZ2) +
      zeta3 * (1 / 2 * combEval (fun w => hpl4 w 1) i1WZ3) +
      (π ^ 2 / 6) ^ 2 * (1 / 40 * combEval (fun w => hpl4 w 1) i1WZ22) -
      3 / 2 * (π ^ 2 / 6 * zeta3) - 105 / 16 * zeta5 =
    -1 / 240 * log 2 ^ 5 + 1 / 3 * (π ^ 2 / 6) * log 2 ^ 3 + 1 / 12 * log 2 ^ 4 -
      61 / 80 * (π ^ 2 / 6) ^ 2 * log 2 + π ^ 2 / 6 * log 2 ^ 2 + 463 / 80 * (π ^ 2 / 6) ^ 2 +
      43 / 16 * (π ^ 2 / 6) * zeta3 + 9 / 2 * (π ^ 2 / 6) * log 2 - 9 / 8 * zeta3 * log 2 +
      9 / 8 * zeta3 - 283 / 16 * zeta5 + 2 * Li 4 (1 / 2) := by
  rw [i1W5_eval, i1W4_eval, i1W3_eval, i1W2_eval, i1W3Z2_eval, i1WZ2_eval, i1WZ3_eval,
    i1WZ22_eval]
  hpl_cert_simp
  ring

end QED.Polylog.HPL4

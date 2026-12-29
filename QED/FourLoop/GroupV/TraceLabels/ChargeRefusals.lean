/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.ChargeFactors
public import QED.FourLoop.GroupV.SetTerms

/-! # Vertices with the charge reading: right and wrong data

`cases` are vertices with the charge reading on the hosts 0, 1 and 2. All must pass `chargeTest`,
and each word must have one external vertex, as `chargeTerms_sum` asks. The same vertices with wrong
data must be refused, each of them.

The place of the external vertex is not among the wrong data: it belongs to the factor, and
`factorLabels_charge` is right for a factor with any place. -/

@[expose] public section

open QED.FourLoop.GroupV.Word QED.FourLoop.GroupV QED.FourLoop.LineTrace

namespace QED.FourLoop.GroupV.TraceLabels.ChargeRefusals

/-- Host, word, place of the vertex, unit points before and behind it, number of lines, photons. -/
def cases : List (Fin 17 × List Photon × ℕ × ℕ × ℕ × ℕ × List (Word.Point 4)) := [
  (0, [0, 0], 1, 0, 0, 2, [.photon 0]),
  (0, [0, 0], 1, 0, 1, 3, [.photon 0]),
  (0, [0, 0], 1, 0, 2, 4, [.photon 0]),
  (0, [0, 0], 1, 1, 0, 3, [.photon 0]),
  (0, [0, 0], 1, 1, 1, 4, [.photon 0]),
  (0, [0, 0], 1, 2, 0, 4, [.photon 0]),
  (0, [0, 1, 0, 1], 1, 0, 0, 4, [.photon 0, .photon 1]),
  (0, [0, 1, 0, 1], 1, 0, 1, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 0, 1], 1, 1, 0, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 0, 1], 2, 0, 0, 4, [.photon 0, .photon 1]),
  (0, [0, 1, 0, 1], 2, 0, 1, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 0, 1], 2, 1, 0, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 0, 1], 3, 0, 0, 4, [.photon 0, .photon 1]),
  (0, [0, 1, 0, 1], 3, 0, 1, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 0, 1], 3, 1, 0, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 0, 2, 1, 2], 1, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 0, 2, 1, 2], 2, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 0, 2, 1, 2], 3, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 0, 2, 1, 2], 4, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 0, 2, 1, 2], 5, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 0, 2, 2, 1], 1, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 0, 2, 2, 1], 2, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 0, 2, 2, 1], 3, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 0, 2, 2, 1], 4, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 0, 2, 2, 1], 5, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [0, 1, 1, 0], 1, 0, 0, 4, [.photon 0, .photon 1]),
  (0, [0, 1, 1, 0], 1, 0, 1, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 1, 0], 1, 1, 0, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 1, 0], 2, 0, 0, 4, [.photon 0, .photon 1]),
  (0, [0, 1, 1, 0], 2, 0, 1, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 1, 0], 2, 1, 0, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 1, 0], 3, 0, 0, 4, [.photon 0, .photon 1]),
  (0, [0, 1, 1, 0], 3, 0, 1, 5, [.photon 0, .photon 1]),
  (0, [0, 1, 1, 0], 3, 1, 0, 5, [.photon 0, .photon 1]),
  (0, [1, 0, 0, 2, 1, 2], 1, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 0, 0, 2, 1, 2], 2, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 0, 0, 2, 1, 2], 3, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 0, 0, 2, 1, 2], 4, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 0, 0, 2, 1, 2], 5, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 0, 0, 2, 2, 1], 1, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 0, 0, 2, 2, 1], 2, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 0, 0, 2, 2, 1], 3, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 0, 0, 2, 2, 1], 4, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 0, 0, 2, 2, 1], 5, 0, 0, 6, [.photon 0, .photon 1, .photon 2]),
  (0, [1, 1], 1, 0, 0, 2, [.photon 1]),
  (0, [1, 1], 1, 0, 1, 3, [.photon 1]),
  (0, [1, 1], 1, 1, 0, 3, [.photon 1]),
  (0, [1, 2, 1, 2], 1, 0, 0, 4, [.photon 1, .photon 2]),
  (0, [1, 2, 1, 2], 2, 0, 0, 4, [.photon 1, .photon 2]),
  (0, [1, 2, 1, 2], 3, 0, 0, 4, [.photon 1, .photon 2]),
  (0, [1, 2, 2, 1], 1, 0, 0, 4, [.photon 1, .photon 2]),
  (0, [1, 2, 2, 1], 2, 0, 0, 4, [.photon 1, .photon 2]),
  (0, [1, 2, 2, 1], 3, 0, 0, 4, [.photon 1, .photon 2]),
  (0, [2, 2], 1, 0, 0, 2, [.photon 2]),
  (1, [0, 0], 1, 0, 0, 2, [.photon 0]),
  (1, [1, 2, 3, 1, 2, 3], 1, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (1, [1, 2, 3, 1, 2, 3], 2, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (1, [1, 2, 3, 1, 2, 3], 3, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (1, [1, 2, 3, 1, 2, 3], 4, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (1, [1, 2, 3, 1, 2, 3], 5, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (1, [1, 2, 3, 3, 2, 1], 1, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (1, [1, 2, 3, 3, 2, 1], 2, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (1, [1, 2, 3, 3, 2, 1], 3, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (1, [1, 2, 3, 3, 2, 1], 4, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (1, [1, 2, 3, 3, 2, 1], 5, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [0, 0], 1, 0, 0, 2, [.photon 0]),
  (2, [1, 2, 3, 1, 3, 2], 1, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [1, 2, 3, 1, 3, 2], 2, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [1, 2, 3, 1, 3, 2], 3, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [1, 2, 3, 1, 3, 2], 4, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [1, 2, 3, 1, 3, 2], 5, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [1, 2, 3, 3, 1, 2], 1, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [1, 2, 3, 3, 1, 2], 2, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [1, 2, 3, 3, 1, 2], 3, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [1, 2, 3, 3, 1, 2], 4, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [1, 2, 3, 3, 1, 2], 5, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 1, 3, 1, 3, 2], 1, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 1, 3, 1, 3, 2], 2, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 1, 3, 1, 3, 2], 3, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 1, 3, 1, 3, 2], 4, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 1, 3, 1, 3, 2], 5, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 3, 1, 3, 2, 1], 1, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 3, 1, 3, 2, 1], 2, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 3, 1, 3, 2, 1], 3, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 3, 1, 3, 2, 1], 4, 0, 0, 6, [.photon 1, .photon 2, .photon 3]),
  (2, [2, 3, 1, 3, 2, 1], 5, 0, 0, 6, [.photon 1, .photon 2, .photon 3])]
theorem cases_length : cases.length = 86 := by decide +kernel

/-- A case. -/
abbrev Case := Fin 17 × List Photon × ℕ × ℕ × ℕ × ℕ × List (Word.Point 4)
/-- The number of lines and the photons of a case. -/
def Case.lines (x : Case) : ℕ := x.2.2.2.2.2.1
def Case.photons (x : Case) : List (Word.Point 4) := x.2.2.2.2.2.2
/-- The test for a case, with the number of lines `n` and the photons `v`. -/
def test (x : Case) (n : ℕ) (v : List (Word.Point 4)) : Bool :=
  chargeTest (hostPhotons x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 n v

theorem right : (cases.all fun x => test x (Case.lines x) (Case.photons x)) = true := by
  decide +kernel
/-- Each word has one external vertex, and its two traces are closed. -/
theorem closed : (cases.all fun x =>
    (factorWords (.vertex false x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)).all fun v =>
      decide ((v.map toLinePoint).count .probe = 1) &&
        allClosed (chargeTerms (fun _ => 0) 1 (v.map toLinePoint))) = true := by decide +kernel

/-- Wrong: a line too many, a line too few. -/
theorem more_lines : (cases.any fun x => test x (Case.lines x + 1) (Case.photons x)) =
    false := by decide +kernel
theorem less_lines : (cases.any fun x => test x (Case.lines x - 1) (Case.photons x)) =
    false := by decide +kernel
/-- Wrong: a photon too few, all four photons. -/
theorem less_photons : (cases.any fun x => test x (Case.lines x) (Case.photons x).tail) =
    false := by decide +kernel
theorem more_photons : (cases.any fun x => test x (Case.lines x)
    [.photon 0, .photon 1, .photon 2, .photon 3]) = false := by decide +kernel

end QED.FourLoop.GroupV.TraceLabels.ChargeRefusals

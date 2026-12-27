/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRChk
public import QED.FourLoop.SetOneD.ElectronFrame

/-!
# Pieces of the density with two photons: definitions and statements

A table `S : Data` in nine variables, the two photon parameters, the six electron parameters and
`y`, describes a second derivative in `s = y ^ 2`, times 8. `piece S s` is the function of `s`
without its terms of order zero and one at `s = 0`, divided by `s`: Taylor's formula with the
remainder as an integral. In the intended tables term 0 is a word with two photons and the other
terms are the subtraction terms of its inner loops.

* `PieceStatement`: a majorant of the table gives the hypotheses of `Dominated` for the piece, also
  at the parameters of a flavour of mass `M`;
* `LinkA S l`: term 0 of the table `S` is the word `l`;
* `RestStatement`: then the piece of term 0 is `wordRest l` divided by `s`.

These are statements. `PieceStatement` and `RestStatement` are proved in ElectronPieceBound.lean as
`pieceStatement` and `restStatement`, and `LinkA` for the 8 tables in the files
`ElectronLink001122.lean` to `ElectronLink012021.lean`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ThreeLoopE.SetEPC (pMaj)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-- The nine variables of a table: the photon parameters, the electron parameters and `y`. -/
def nine (p : (ℝ × ℝ) × (Fin 6 → ℝ)) (y : ℝ) : Fin 9 → ℝ :=
  ![p.1.1, p.1.2, p.2 0, p.2 1, p.2 2, p.2 3, p.2 4, p.2 5, y]

/-- **The piece of a table.** The table is 8 times a second derivative in `s = y ^ 2`; the piece is
the function without its terms of order zero and one in `s`, divided by `s`. -/
def piece (S : Data) (s : ℝ) (p : (ℝ × ℝ) × (Fin 6 → ℝ)) : ℝ :=
  (∫ u in (0 : ℝ)..s, (s - u) * (S.dens 4 (nine p √u)).re) / (8 * s)

/-- The parameters of a flavour of mass `M`: the photon parameters are multiplied by `M ^ 2`. -/
def heavy (M : ℝ) (p : (ℝ × ℝ) × (Fin 6 → ℝ)) : (ℝ × ℝ) × (Fin 6 → ℝ) :=
  ((M ^ 2 * p.1.1, M ^ 2 * p.1.2), p.2)

/-- **From a majorant of the table to the hypotheses of `Dominated`**, as a statement, with the
majorant `rayMajor 6 (1 / 34)` and growth `(1 + s) ^ (1 / 2)`, at mass one and at the parameters of
a flavour of mass `M`. It is proved as `pieceStatement` in ElectronPieceBound.lean. -/
def PieceStatement : Prop :=
  ∀ (S : Data) (K : ℝ), 0 ≤ K →
    (∀ α : Fin 9 → ℝ, (∀ i, 0 < α i) → ‖S.dens 4 α‖ ≤ K * pMaj (1 / 34) α) →
    (∀ s, 0 < s → Measurable (piece S s)) ∧
    (∀ p ∈ allParams 6, ContinuousOn (fun s => piece S s p) (Ioi 0)) ∧
    (∀ p ∈ allParams 6, ∀ s, 0 < s →
      |piece S s p| ≤ K / 6 * (1 + s) ^ (1 / 2 : ℝ) * rayMajor 6 (1 / 34) p) ∧
    ∀ M : ℝ, 0 < M → IntegrableOn (fun p => rayMajor 6 (1 / 34) (heavy M p)) (allParams 6) ∧
      ∀ p ∈ allParams 6, ∀ s, 0 < s → |piece S (s / M ^ 2) (heavy M p)| ≤
        K / 6 * max 1 M⁻¹ * (1 + s) ^ (1 / 2 : ℝ) * rayMajor 6 (1 / 34) (heavy M p)

/-- The table with the term number `i` alone. -/
def only (S : Data) (i : ℕ) : Data := { S with terms := [S.tm i] }

/-- **Term 0 of the table `S` is the word `l`**: 8 times the second derivative of its density in the
squared external momentum `y ^ 2`, at electron mass one. -/
def LinkA (S : Data) (l : List (Letter 2)) : Prop :=
  ∀ p ∈ allParams 6, ∀ y : ℝ, 0 < y →
    8 * iteratedDeriv 2
        (expCurve (wordRate l ![p.1.1, p.1.2] p.2) (wordCoeff l ![p.1.1, p.1.2] p.2)) (y ^ 2) =
      ((only S 0).dens 4 (nine p y)).re

/-- **The piece of term 0 is the rest of the word**, as a statement. It is proved as `restStatement`
in ElectronPieceBound.lean. -/
def RestStatement : Prop :=
  ∀ (S : Data) (l : List (Letter 2)), LinkA S l → ∀ p ∈ allParams 6, ∀ s, 0 < s →
    wordRest l ![p.1.1, p.1.2] s p.2 / s = piece (only S 0) s p

end

end QED.FourLoop.QuenchedLoop.Electron
end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.CopyForm
public import QED.FourLoop.SetOneD.ElectronSymmetry
public import QED.FourLoop.SetOneD.ElectronTable001122
public import QED.FourLoop.SetOneD.ElectronTable001212
public import QED.FourLoop.SetOneD.ElectronTable001221
public import QED.FourLoop.SetOneD.ElectronTable010122
public import QED.FourLoop.SetOneD.ElectronTable010212
public import QED.FourLoop.SetOneD.ElectronTable011022
public import QED.FourLoop.SetOneD.ElectronTable012012
public import QED.FourLoop.SetOneD.ElectronTable012021

/-!
# The loops with two photons as a sum over the tables: definitions and statements

Term 0 of the table of a class is its word, the other terms are the subtraction terms of the inner
loops. The 30 words with two photons are the words of the 8 classes with permuted electron
parameters, half of them with exchanged photons. So their sum is a sum over the 8 tables, at the
photon parameters `t` and at `t.swap`, with the multiplicities `classCount`.

* `InnerLink φ`: the integrals of the subtraction terms are the singular parts in
  `Copies.restTwo φ`;
* `TableBound K`: the 8 tables have the majorant of `PieceStatement`, with the constant `K`;
* `PieceSum φ`: the remainder `Copies.restTwo φ` is the sum of the integrals of the 16 pieces.

These are statements. `Copies.pieceSum` in CopyTwoBound.lean proves `PieceSum φ` from `TableBound K`
and `InnerLink φ`.
`TableBound K` holds for some `K` (`tableBound`, ElectronTableBound.lean), and `InnerLink massRatio`
is proved as `innerLink` (GroupTheoremFinal.lean).
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine QED.FourLoop.Nested
open QED.ThreeLoopE.SetEPC (pMaj)
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-- The word of a class. -/
def classWord (i : Fin 8) : List (Letter 2) := classWords.getD i []

/-- The table of a class, in the order of `classWords`. -/
def classTable : Fin 8 → Data :=
  ![W001122.data, W001212.data, W001221.data, W010122.data, W010212.data, W011022.data,
    W012012.data, W012021.data]

/-- Half the number of words in a class. -/
def classCount : Fin 8 → ℕ := ![2, 2, 2, 4, 2, 1, 1, 1]

/-- The table without term 0. -/
def inner (S : Data) : Data := { S with terms := S.terms.tail }

/-- The piece of a table, integrated over the electron parameters. -/
def pieceInt (S : Data) (t : ℝ × ℝ) (s : ℝ) : ℝ := ∫ α in posT 6, piece S s (t, α)

/-- The sum over the classes of a function of the table and the photon parameters, symmetric in the
two photons, with the normalization of the loops with two photons. -/
def classSum (F : Data → ℝ × ℝ → ℝ) (t : ℝ × ℝ) : ℝ :=
  1 / 96 * ∑ i, (classCount i : ℝ) * (F (classTable i) t + F (classTable i) t.swap)

/-- **The subtraction terms are the singular parts**, as a statement: their sum, integrated over the
electron parameters, is what `Copies.restTwo φ` adds to `Copies.twoPart`. For `φ = massRatio` it is
proved as `innerLink` in GroupTheoremFinal.lean. -/
def InnerLink (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ quadrant, ∀ s, 0 < s → classSum (fun S t => pieceInt (inner S) t s) t =
    -(Copies.singular t.1 * Copies.onePart t.2 s + Copies.singular t.2 * Copies.onePart t.1 s) / 2 +
      Copies.singular t.1 * Copies.singular t.2 * Copies.nonePart 2 s +
      Copies.singularTwo φ t * Copies.nonePart 1 s

/-- **The majorant of the 8 tables**, as a statement with the constant `K`. That it holds for some
`K` is `tableBound` in ElectronTableBound.lean. -/
def TableBound (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ i, ∀ α : Fin 9 → ℝ, (∀ j, 0 < α j) → ‖(classTable i).dens 4 α‖ ≤ K * pMaj (1 / 34) α

/-- **The loops with two photons without their singular parts as the sum of 16 pieces**, as a
statement. `Copies.pieceSum` in CopyTwoBound.lean proves it from `TableBound K` and `InnerLink φ`.
-/
def PieceSum (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ quadrant, ∀ s, 0 < s → Copies.restTwo φ t s = classSum (fun S t => pieceInt S t s) t

end

end QED.FourLoop.QuenchedLoop.Electron
end

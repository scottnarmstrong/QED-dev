/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelPacks
public import QED.Algebra.RowCert.LabelTermParts
public import QED.FourLoop.SetFour.TraceLists
public import QED.FourLoop.LoopB.NumB.Target.Tables

/-!
# The statements for the parts of the certificate of the target

The tables are tested in parts, each in a file of its own.

* `box`: the parameters of the numbers;
* `PartR`: a part of the rows is accepted;
* `PartL`: the labels in a range are accepted, that is, their terms cancel;
* `PartG`: a group of the target is a block of the certificate.
-/

@[expose] public section

open QED.Algebra.RowCert hiding Tab
open QED.Algebra.RowCert.ByLabel QED.DimReg.GaussCert QED.FourLoop.LoopB.Families
open QED.FourLoop.LoopB.NumberB

namespace QED.FourLoop.LoopB.NumB.Target

open QED.FourLoop.TraceModel (packTarget)

noncomputable section

/-- The parameters of the numbers: fields of `one.boxW` bits for `14` powers of `d - 4`, with
coefficients below `2 ^ (one.boxH - 1)`. -/
noncomputable def box : QED.Algebra.RowCert.Box := ⟨one.boxW, one.boxH, 1, 1, 14⟩

/-- The labels of the piece `i`. -/
def goalOf (i : ℕ) : List (ℕ × QED.FourLoop.TraceKernel.Tab) :=
  [Trace.target.getD i (0, .nil)]

/-- The template with the number `o`. -/
abbrev tpl (o : ℕ) : Src := one.L.at one.L.d (2 ^ one.dS / 2) o

/-- The term with the number `q`. -/
abbrev term (q : ℕ) : ByLabel.Term := one.T.at one.T.d 2048 q

/-- The rows of the part `t` of the table are accepted; it starts with the row `j`, and the sum of
the weights goes from `s` to `s'`. -/
abbrev PartR (t : BT ByLabel.Row) (j s s' : ℕ) : Prop :=
  RowsPart box.cfg (infs partsOneTwo targetFinalMoves one.n 0 one.nO tpl) one.rows one.R.d
    t 7 j s s'

/-- The labels above `A` and at most `B` are accepted, and their terms have the weight `W`. -/
abbrev PartL (A B W : ℕ) : Prop :=
  LabelPiece (act box.cfg one.R one.R.d (2 ^ one.d / 2) one.T one.T.d) box.cfg.isZ
    (zeroR zeroLab) ((one.rows + 1) * 2 ^ 20) A B W

/-- The first block of the piece `i` is its group of labels. -/
abbrev PartG (i : ℕ) : Prop :=
  blockSrcOk box term tpl one.nR (i * 74) (packTarget (goalOf i)) = true

end

end QED.FourLoop.LoopB.NumB.Target

end

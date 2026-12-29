/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.TwoBlocks
public import QED.FourLoop.GroupV.RemainingRows.RemainingRecords
public import QED.FourLoop.GroupV.RemainingRows.FinalTest

/-!
# The pieces of one table

The comparisons of `ComparedPiece` and `ComparedBlocks` for the two formats of the tables, in the
form in which the command `remaining_rows` of the file `RemainingRowsLoader` states them, and joined
for all tables of a list (`Usual.Tables`, `Wide.Tables`). Each
hypothesis about data is an equation of a Boolean test with `true`, which the kernel evaluates.

In the usual format the records are compared with the rows of a target `D`. In the wide format all
entries outside the vanishing sectors are exceptions, and there are no rows.
-/

open QED.FourLoop.GroupV.TargetRows (Data)
open QED.FourLoop.GroupV.Relations (JoinTable)

@[expose] public section

namespace QED.FourLoop.GroupV.RemainingRows

/-! ### The usual format -/

namespace Usual

/-- The records `a` to `b - 1` of the table `T` agree with the rows `p` to `q - 1` of the target `D`
up to the exceptions `ea` and `et`. -/
abbrev Piece (D : Data) (T : JoinTable) (a b p q : ℕ) (ea : List Entry) (et : List ℕ) : Prop :=
  ComparedPiece (tableRecords T) (fun k v => Relations.zd v k)
    (scaledCoefficient 11 tableDenominator) 16 (allChunks D) a b p q ea et

/-- The records `a` to `b - 1` and `a'` to `b' - 1` of the table `T` agree with the rows `p` to
`q - 1` of the target `D` up to the exceptions `ea` and `et` and the queue `P`. -/
abbrev Blocks (D : Data) (T : JoinTable) (a b a' b' p q : ℕ) (ea : List Entry) (et P : List ℕ) :
    Prop :=
  ComparedBlocks (tableRecords T) (fun k v => Relations.zd v k)
    (scaledCoefficient 11 tableDenominator) 16 (allChunks D) a b a' b' p q ea et P

/-- **The tests of one step**: the records `b` to `d - 1` of the first block against the rows `q` to
`s - 1`, then the records `b'` to `d' - 1` of the second block against the queue `P` and the rows
`et₁` that were left. The rows `X` become exceptions, and `P'` is the new queue. -/
structure StepTests (D : Data) (T : JoinTable) (b d b' d' q s : ℕ) (P et₁ X P' : List ℕ)
    (ea₁ ea₂ : List Entry) : Prop where
  records : Nat.ble b d = true
  records' : Nat.ble b' d' = true
  rows : Nat.ble q s = true
  first : compareRows matchesTableRow
    (ComparedPiece.recordEntries (tableRecords T) (Nat.sub d b) b)
    (fastRowsBetween (allChunks D) q s) ea₁ et₁ = true
  noMark : haveNoMark (List.append P et₁) = true
  second : compareRows matchesTableRow
    (ComparedPiece.recordEntries (tableRecords T) (Nat.sub d' b') b') (List.append P et₁) ea₂
    (List.append X P') = true

variable {D : Data} {T : JoinTable} {a b d a' b' d' p q s : ℕ} {ea ea' ea₁ ea₂ : List Entry}
  {et et' P X et₁ P' : List ℕ}

/-- At the beginning nothing is compared. -/
theorem Blocks.start (D : Data) (T : JoinTable) (a a' p : ℕ) :
    Blocks D T a a a' a' p p [] [] [] := ComparedBlocks.start a a' p

/-- One step whose tests hold. -/
theorem Blocks.step (h : Blocks D T a b a' b' p q ea et P)
    (t : StepTests D T b d b' d' q s P et₁ X P' ea₁ ea₂) :
    Blocks D T a d a' d' p s (List.append ea (List.append ea₁ ea₂)) (List.append et X) P' :=
  ComparedBlocks.step zd_eq_of_matchesTableRow h t.records t.records' t.rows t.first t.noMark
    t.second

/-- Both blocks are done: they are one piece, and the queue belongs to the exceptions. -/
theorem Blocks.toPiece (h : Blocks D T a b b d p q ea et P) :
    Piece D T a d p q ea (List.append et P) := ComparedBlocks.toComparedPiece h

/-- A piece without rows of the target: all entries are exceptions. -/
theorem Piece.of_compare (hab : Nat.ble a b = true) (hpq : Nat.ble p q = true)
    (h : compareRows matchesTableRow (ComparedPiece.recordEntries (tableRecords T) (Nat.sub b a) a)
      (fastRowsBetween (allChunks D) p q) ea et = true) : Piece D T a b p q ea et :=
  ComparedPiece.of_compare zd_eq_of_matchesTableRow hab hpq h

/-- A piece whose labels belong to vanishing sectors. -/
theorem Piece.of_areZeroLabels (hab : Nat.ble a b = true)
    (h : areZeroLabels (ComparedPiece.recordEntries (tableRecords T) (Nat.sub b a) a) = true) :
    Piece D T a b p p [] [] := ComparedPiece.of_areZeroLabels hab h

/-- Two neighbouring pieces. -/
theorem Piece.append (h : Piece D T a b p q ea et) (h' : Piece D T b d q s ea' et') :
    Piece D T a d p s (List.append ea ea') (List.append et et') := ComparedPiece.append h h'

/-- The tables `Ts`, from the records `tots` on, agree with the rows `p` to `q - 1` of the target
`D` up to the exceptions `ea` and `et`. -/
abbrev Tables (D : Data) (Ts : List JoinTable) (tots : List ℕ) (p q : ℕ) (ea : List Entry)
    (et : List ℕ) : Prop :=
  ComparedTables tableRecords JoinTable.stop (fun k v => Relations.zd v k)
    (scaledCoefficient 11 tableDenominator) 16 (allChunks D) Ts tots p q ea et

/-- No tables and no rows. -/
theorem Tables.nil (D : Data) (p : ℕ) : Tables D [] [] p p [] [] := ComparedTables.nil p

/-- One more table before the others. -/
theorem Tables.cons {Ts : List JoinTable} {tots : List ℕ} (h : Piece D T a T.stop p q ea et)
    (h' : Tables D Ts tots q s ea' et') :
    Tables D (T :: Ts) (a :: tots) p s (ea ++ ea') (et ++ et') := ComparedTables.cons h h'

end Usual

/-! ### The wide format -/

namespace Wide

/-- The sum over the records `a` to `b - 1` of the table `T` is the sum over the exceptions `ea`. -/
abbrev Piece (T : JoinTable) (a b : ℕ) (ea : List Entry) : Prop :=
  ComparedPiece (tableRecords T) (fun k v => Relations.Wide.zd v k) (fun _ _ => 0) 17 [] a b 0 0
    ea []

variable {T : JoinTable} {a b d : ℕ} {ea ea' : List Entry}

/-- All entries are exceptions. -/
theorem Piece.of_compare (hab : Nat.ble a b = true)
    (h : compareRows (fun _ _ => false)
      (ComparedPiece.recordEntries (tableRecords T) (Nat.sub b a) a) [] ea [] = true) :
    Piece T a b ea :=
  ComparedPiece.of_compare (fun _ _ h => absurd h Bool.false_ne_true) hab rfl h

/-- A piece whose labels belong to vanishing sectors. -/
theorem Piece.of_areZeroLabels (hab : Nat.ble a b = true)
    (h : areZeroLabels (ComparedPiece.recordEntries (tableRecords T) (Nat.sub b a) a) = true) :
    Piece T a b [] := ComparedPiece.of_areZeroLabels hab h

/-- Two neighbouring pieces. -/
theorem Piece.append (h : Piece T a b ea) (h' : Piece T b d ea') :
    Piece T a d (List.append ea ea') := ComparedPiece.append h h'

/-- The sum over the tables `Ts`, from the records `tots` on, is the sum over the exceptions
`ea`. -/
abbrev Tables (Ts : List JoinTable) (tots : List ℕ) (ea : List Entry) : Prop :=
  ComparedTables tableRecords JoinTable.stop (fun k v => Relations.Wide.zd v k) (fun _ _ => 0) 17 []
    Ts tots 0 0 ea []

/-- No tables. -/
theorem Tables.nil : Tables [] [] [] := ComparedTables.nil 0

/-- One more table before the others. -/
theorem Tables.cons {Ts : List JoinTable} {tots : List ℕ} (h : Piece T a T.stop ea)
    (h' : Tables Ts tots ea') : Tables (T :: Ts) (a :: tots) (ea ++ ea') := ComparedTables.cons h h'

end Wide

end QED.FourLoop.GroupV.RemainingRows

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.NextRecordNumbers
public meta import QED.FourLoop.GroupV.RemainingRows.NextRecordNumbers
public import QED.FourLoop.GroupV.RemainingRows.NextRemainingRowsLoader
public meta import QED.FourLoop.GroupV.RemainingRows.NextRemainingRowsLoader

/-!
# A command for the remaining rows of one table, with one comparison for each row

Let `h` be a theorem `HasChunkCounts D counts` about the numbers of chunks of a stored target `D`.
`remaining_rows_by_number N J x against h` declares the same constants as the command
`remaining_rows_next N J x against D`, see `NextRemainingRowsLoader.lean`, and the theorem `N.piece`
has the same statement. The tests are different: the records of the first block are written as
numbers of rows of the target, and each row is compared by one comparison of two numbers
(`Next.Piece.of_records`). Records with a row that is not minus a row of the target, and all records
after the first block, are compared as before. An optional number `step n` at the end is the
largest number of records in one test of the first block.

The command only finds the numbers. Each test is a theorem that the kernel checks.
-/

public meta section

open Lean Meta Elab Command

namespace QED.FourLoop.GroupV.NextRowNumberLoader

open RemainingRows Relations RemainingRowsLoader NextRemainingRowsLoader

/-! ### The target -/

/-- What the command reads from the theorem about the numbers of chunks: the target, these numbers,
the theorem, and all chunks. -/
structure Target where
  expr : Expr
  counts : Expr
  hasCounts : Expr
  chunks : Array Nat

/-- The target of a theorem `HasChunkCounts D counts`. -/
def readTarget (h : Name) : MetaM Target := do
  let type := (← getConstInfo h).type
  unless type.isAppOfArity ``HasChunkCounts 2 do
    throwError "remaining_rows_by_number: {h} does not have the form `HasChunkCounts D counts`"
  let D := type.getArg! 0
  let mut chunks := #[]
  for host in List.finRange 17 do
    chunks := chunks ++ (← natListValue (mkApp2 (mkConst ``TargetRows.Data.B) D (toExpr host)))
  return ⟨D, type.getArg! 1, mkConst h, chunks⟩

/-- The row `i` of the target. -/
def Target.row (D : Target) (i : Nat) : Nat := TargetRows.rowAt D.chunks[i / 32]! (i % 32)

/-- The number of rows of the target, with the empty ones. -/
def Target.size (D : Target) : Nat := 32 * D.chunks.size

/-- The first row between `lo` and `hi` with a label after `y`; empty rows are passed over. -/
partial def Target.rowAfter (D : Target) (y lo hi : Nat) : Nat := Id.run do
  if hi ≤ lo then return lo
  let middle := (lo + hi) / 2
  let mut m := middle
  while m < hi && D.row m == 0 do m := m + 1
  if m < hi && TargetRows.label (D.row m) ≤ y then D.rowAfter y (m + 1) hi
    else D.rowAfter y lo middle

/-- The rows `p` to `q - 1` that count: they are not empty and have no mark. -/
def Target.rowsThatCount (D : Target) (p q : Nat) : Array Nat :=
  ((Array.range' p (q - p)).map D.row).filter fun t => t != 0 && TargetRows.zeroMark t == 0

/-! ### The records -/

/-- What the command reads from a record. -/
structure RecordParts where
  /-- the arguments of `labsU` -/
  labelArgs : Array Expr
  /-- the arguments of `multipliers` -/
  multiplierArgs : Array Expr
  /-- the numbers of the rows, or none if the record does not have the form of `ClosingRecord` -/
  rows : Option (Array Nat)
  deriving Inhabited

/-- The arguments of the function `f` in `e`, after the definitions in front of it are opened. -/
partial def argumentsOf (f : Name) (e : Expr) : MetaM (Array Expr) := do
  if e.isAppOf f then return e.getAppArgs
  match ← unfoldDefinition? e with
  | some e => argumentsOf f e
  | none => throwError "remaining_rows_by_number: no application of {f}"

/-- The number of rows and the labels of the record `c`, as the table stores them. -/
def readLabelArgs (T : Table) (c : Nat) : MetaM (Array Expr) := do
  let kinds := mkApp (mkConst ``JoinFile.kinds) (mkApp (mkConst ``JoinTable.data) T.expr)
  let kind ← value (mkApp3 (mkConst ``KT.node) kinds (mkConst ``lev) (mkRawNatLit c))
  unless kind.isAppOfArity ``KT.close 2 do
    throwError "remaining_rows_by_number: the record {c} has no labels"
  return kind.getAppArgs

/-- The parts of the record `c` of a table. -/
def readParts (T : Table) (c : Nat) : MetaM RecordParts := do
  let labelArgs ← readLabelArgs T c
  let tree := mkApp (mkConst ``JoinFile.tree) (mkApp (mkConst ``JoinTable.data) T.expr)
  let d ← value (mkApp2 (mkConst ``dat) tree (mkRawNatLit c))
  unless d.isAppOfArity ``Dat.mk 8 do throwError "remaining_rows_by_number: no record {c}"
  let multiplierArgs ← argumentsOf ``Next.multipliers (d.getArg! 7)
  let #[n, u, _, g, b, k, D, M] ← (labelArgs ++ multiplierArgs.extract 1 7).mapM natValue
    | throwError "remaining_rows_by_number: the record {c} has a wrong number of arguments"
  let record : ClosingRecord := ⟨n, u, g, b, k, M⟩
  let hasForm := areHosts T.hosts && D == 1 && 1 ≤ b && b ≤ 23 && 19 ≤ k && k ≤ 24
  return ⟨labelArgs, multiplierArgs, if hasForm then some record.rows.toArray else none⟩

/-- The end of the block of records with increasing labels that begins with the first remaining
record, and its last label. A record whose labels all belong to vanishing sectors ends the
block. -/
def readFirstBlock (T : Table) : MetaM (Nat × Nat) := do
  let mut last := 0
  for i in [T.first:T.stop] do
    let args ← readLabelArgs T i
    let Y := RemainingRows.hostLabels (← natValue args[1]!)
    let labels := (Array.range (← natValue args[0]!)).map fun r =>
      let L := rowLabel Y r
      T.hosts.getD (L >>> 56) 0 <<< 56 ||| L % 2 ^ 56
    if !areIncreasing last labels || labels.all isZeroLabel then return (i, last)
    last := labels.back!
  return (T.stop, last)

/-- The record as an expression of the type `ClosingRecord`. -/
def RecordParts.expr (r : RecordParts) : Expr :=
  let m := r.multiplierArgs
  mkAppN (mkConst ``ClosingRecord.mk)
    #[r.labelArgs[0]!, r.labelArgs[1]!, m[2]!, m[3]!, m[4]!, m[6]!]

/-- The list of the records `rs`, and the proof that they are the records of the table `T` from the
record `a` on (`Next.AreRecords`). -/
def recordsWithProof (T K : Expr) (a : Nat) (rs : Array RecordParts) : Expr × Expr := Id.run do
  let type := mkConst ``ClosingRecord
  let mut list := listExpr type #[]
  let mut proof := mkConst ``True.intro
  for j in (List.range rs.size).reverse do
    let r := rs[j]!
    let i := mkRawNatLit (a + j)
    let isRecord := mkAppN (mkConst ``Next.IsRecord.mk) #[T, K, i, r.expr,
      mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``VR)
        (mkAppN (mkConst ``Next.multipliers) r.multiplierArgs),
      mkApp2 (mkConst ``Eq.refl [1]) (listType natType) (mkAppN (mkConst ``labsU) r.labelArgs)]
    proof := mkApp4 (mkConst ``And.intro) (mkApp4 (mkConst ``Next.IsRecord) T K i r.expr)
      (mkApp4 (mkConst ``Next.AreRecords) T K list (mkRawNatLit (a + j + 1))) isRecord proof
    list := mkApp3 (mkConst ``List.cons [.zero]) type r.expr list
  return (list, proof)

/-! ### The comparison -/

/-- Finds the numbers `rs` one after the other in the rows `row` to `q - 1` of the target. The
result is the first row after them, and the rows between them that count; none if a number is
missing. -/
def matchRows (D : Target) (rs : Array Nat) (q row : Nat) : Option (Nat × Array Nat) := Id.run do
  let mut i := row
  let mut left := #[]
  for R in rs do
    let start := i
    while i < q && (D.row i == 0 || TargetRows.label (D.row i) < TargetRows.label R) do i := i + 1
    if start < i then left := left ++ D.rowsThatCount start i
    if i < q && D.row i % 2 ^ 192 == R then i := i + 1 else return none
  return some (i, left)

/-- The longest run of records from `c` on whose rows are rows of the target from `row` on, with at
most `step` records and before the record `b`: the first record and the first row after it, and the
rows of the target between its rows. -/
def matchRecords (D : Target) (record : Nat → RecordParts) (step c b q row : Nat) :
    Nat × Nat × Array Nat := Id.run do
  let mut d := c
  let mut s := row
  let mut left := #[]
  while d < min b (c + step) do
    let some rs := (record d).rows | break
    let some (s', between) := matchRows D rs q s | break
    left := left ++ between
    s := s'
    d := d + 1
  return (d, s, left)

/-- The first block of a table, which ends with the record `c - 1`, against the rows `p` to `q - 1`
of the target, and the rows that are left. -/
def compareFirstBlock (S : Setting) (D : Target) (T : Table) (step c p q : Nat) :
    MetaM (Tested × Array Nat) := do
  let lit := mkRawNatLit
  let head := #[S.target, S.denominator, T.expr]
  let records ← (Array.range' T.first (c - T.first)).mapM (readParts T)
  let record (i : Nat) := records[i - T.first]!
  let mut done : Tested := ⟨T.first, p, entriesExpr #[], rowsExpr #[],
    mkAppN (mkConst ``Next.Piece.nil) (head ++ #[lit T.first, lit p])⟩
  let mut row := p
  let mut allLeft := #[]
  while done.stop < c || row < q do
    let b := done.stop
    let (d₁, s₁, left₁) := matchRecords D record step b c q row
    let byNumber := b < d₁ || b = c
    -- the record `b` has a row of another form: this record is tested by its entries
    let d := if byNumber then d₁ else b + 1
    let entries ← if byNumber then pure #[] else readRecord T b
    let s := if d = c then q else if byNumber then s₁ else D.rowAfter entries.back!.1 row q
    let (e, left) := if byNumber then (#[], left₁ ++ D.rowsThatCount s₁ s)
      else exceptionsBy S.isEqual entries (D.rowsThatCount row s)
    let range := #[lit b, lit d, lit row, lit s]
    let proof := if byNumber then
        let (list, areRecords) := recordsWithProof T.expr S.denominator b (records.extract
          (b - T.first) (d - T.first))
        mkAppN (mkConst ``Next.Piece.of_records) (head ++ range ++ #[rowsExpr left, D.counts, list,
          S.isDenominator, D.hasCounts, testProof, testProof, areRecords, testProof])
      else mkAppN (mkConst ``Next.Piece.of_entries) (head ++ range ++ #[rowsExpr left, D.counts,
        entriesExpr e, S.isDenominator, D.hasCounts, testProof, testProof, testProof])
    let name := S.name ++ .mkSimple s!"rows{b}"
    declareTheorem name (mkAppN (mkConst ``Next.Piece)
      (head ++ range ++ #[entriesExpr e, rowsExpr left])) proof
    done := ⟨d, p, appendExpr entryType done.entries (entriesExpr e),
      appendExpr natType done.rows (rowsExpr left),
      mkAppN (mkConst ``Next.Piece.append) (head ++ #[lit T.first, lit b, lit d, lit p, lit row,
        lit s, done.entries, entriesExpr e, done.rows, rowsExpr left, done.proof, mkConst name])⟩
    allLeft := allLeft ++ left
    row := s
  return (done, allLeft)

/-- The second block of a table: the records after `start` as long as their labels increase, against
the rows `left` of the target that are left after the first block. -/
def compareSecondBlock (S : Setting) (T : Table) (record : Nat → Array (Nat × Nat))
    (step p q : Nat) (start : Tested) (left : Array Nat) : MetaM Tested := do
  let lit := mkRawNatLit
  let head := #[S.target, S.denominator, T.expr]
  let mut stop := start.stop
  let mut last := 0
  for i in [start.stop:T.stop] do
    let labels := (record i).map (·.1)
    if !areIncreasing last labels || labels.all isZeroLabel then break
    last := labels.back!
    stop := i + 1
  let mut done := start
  let mut left := left
  while done.stop < stop && 0 < left.size do
    let b := done.stop
    let d := min (b + step) stop
    let (e, left') := exceptionsBy S.isEqual ((Array.range' b (d - b)).flatMap record) left
    let entries := appendExpr entryType done.entries (entriesExpr e)
    let name := S.name ++ .mkSimple s!"second{b}"
    declareTheorem name (mkAppN (mkConst ``Next.Piece)
        (head ++ #[lit T.first, lit d, lit p, lit q, entries, rowsExpr left']))
      (mkAppN (mkConst ``Next.Piece.of_second_block) (head ++ #[lit T.first, lit b, lit p, lit q,
        done.rows, lit d, done.entries, entriesExpr e, rowsExpr left', S.isDenominator, done.proof,
        testProof, testProof, testProof]))
    done := ⟨d, p, entries, rowsExpr left', mkConst name⟩
    left := left'
  return done

/-- See the head of the file. -/
syntax (name := remainingRowsByNumber) "remaining_rows_by_number " ident ident num
  &" against " ident (&" step " num)? : command

/-- Finds the exceptions of one table and declares its tests and the theorem `N.piece`. -/
def testTable (n j : Ident) (x : Nat) (h : Ident) (step : Nat) : MetaM Unit := do
  let N := (← getCurrNamespace) ++ n.getId
  let J := (← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom j (j.getId ++ `tables))).getPrefix
  let tables ← listValue (mkConst (J ++ `tables))
  let totals ← natListValue (mkConst (J ++ `totals))
  unless 0 < x && x ≤ tables.size do
    throwError "remaining_rows_by_number: there are {tables.size} tables"
  let x := x - 1
  let T ← readTable tables totals x
  declareDef (N ++ `table) (mkConst ``JoinTable) T.expr
  let T := { T with expr := mkConst (N ++ `table) }
  let D ← readTarget (← realizeGlobalConstNoOverloadWithInfo h)
  let K := (← listValue (mkConst (J ++ `tableDenominators)))[x]!
  let k ← natValue K
  unless k * 2 ^ 23 ≤ 2 ^ (Next.coefficientBits - 18) do
    throwError "remaining_rows_by_number: the denominator of the table {x + 1} has \
      {Nat.log2 k + 1} bits, the comparison with the target has room for \
      {Next.coefficientBits - 41} bits"
  let constant := nextConstant k
  let isDenominator := N ++ `isDenominator
  declareTheorem isDenominator (mkApp (mkConst ``IsDenominatorNext) K)
    (mkApp2 (mkConst ``isDenominatorNext_of_ble) K testProof)
  let S : Setting := {
    name := N
    target := D.expr
    denominator := K
    isDenominator := mkConst isDenominator
    isEqual := matchesRow Next.coefficientBits Next.orderCount 19 nextBias k constant }
  -- the first row of this table
  let mut p := 0
  for i in (List.range x).reverse do
    let T' ← readTable tables totals i
    let (c, last) ← readFirstBlock T'
    if c > T'.first then p := D.rowAfter last 0 D.size; break
  let (c, last) ← readFirstBlock T
  let q := if x + 1 = tables.size then D.size
    else if c > T.first then D.rowAfter last 0 D.size else p
  let (first, left) ← compareFirstBlock S D T step c p q
  let others ← (Array.range' c (T.stop - c)).mapM (readRecord T)
  let record (i : Nat) := others[i - c]!
  let t ← testRecords S T record 16 q (← compareSecondBlock S T record 16 p q first left)
  let lit := mkRawNatLit
  declareDef (N ++ `entries) (listType entryType) t.entries
  declareDef (N ++ `rows) (listType natType) t.rows
  declareTheorem (N ++ `piece) (mkAppN (mkConst ``Next.Piece) #[S.target, S.denominator, T.expr,
    lit T.first, lit T.stop, lit p, lit q, mkConst (N ++ `entries), mkConst (N ++ `rows)]) t.proof

elab_rules : command
  | `(remaining_rows_by_number $n:ident $j:ident $x:num against $h:ident $[step $s:num]?) =>
    liftTermElabM <| withOptions (Elab.async.set · false) <|
      testTable n j x.getNat h ((s.map (·.getNat)).getD 1024)

end QED.FourLoop.GroupV.NextRowNumberLoader

end

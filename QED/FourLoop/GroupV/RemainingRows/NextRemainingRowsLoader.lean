/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.NextTargetIdentity
public meta import QED.FourLoop.GroupV.RemainingRows.NextTargetIdentity
public import QED.FourLoop.GroupV.RemainingRows.RemainingRowsLoader
public meta import QED.FourLoop.GroupV.RemainingRows.RemainingRowsLoader

/-!
# A command for the remaining rows of one table with the orders -19 to 4

Let `J` be the result of the command `next_joined_tables` for tables in the format `Relations.Next`, with
the tables `J.tables`, their common denominators `J.tableDenominators` and the numbers `J.totals` of
their first remaining records. `remaining_rows_next N J x against D` compares the remaining rows of
the table with the number `x`, beginning with 1, with rows of the target `D`. The rows of the target
are divided among the tables: a table begins after the last label of the first block of the table
before.

The command declares `N.table`, the exceptions `N.entries` and `N.rows`, and `N.piece`, the theorem
`Next.Piece` for all remaining records of the table. The common denominator of the table is the one
in the list `J.tableDenominators`; `N.isDenominator` says that it fulfils the conditions of the
comparison, see `IsDenominatorNext`. An optional number `step n` at the end is the largest number of
records in one test.

The command only finds the numbers. Each test is a theorem that the kernel checks.
-/

public meta section

open Lean Meta Elab Command

namespace QED.FourLoop.GroupV.NextRemainingRowsLoader

open RemainingRows Relations RemainingRowsLoader

/-- What all functions need: the namespace of the result, the target, the common denominator, the
theorem about it, and the comparison of a multiplier with a row. -/
structure Setting where
  name : Name
  target : Expr
  denominator : Expr
  isDenominator : Expr
  isEqual : Nat → Nat → Bool

/-- The exceptions of a comparison. -/
def exceptionsBy (isEqual : Nat → Nat → Bool) (entries : Array (Nat × Nat)) (rows : Array Nat) :
    Array (Nat × Nat) × Array Nat := Id.run do
  let rows := rows.filter fun t => t != 0 && TargetRows.zeroMark t == 0
  let mut left := #[]
  let mut leftRows := #[]
  let mut i := 0
  for (y, v) in entries do
    while i < rows.size && TargetRows.label rows[i]! < y do
      leftRows := leftRows.push rows[i]!
      i := i + 1
    if i < rows.size && TargetRows.label rows[i]! == y then
      unless isEqual v rows[i]! do
        left := left.push (y, v)
        leftRows := leftRows.push rows[i]!
      i := i + 1
    else left := left.push (y, v)
  return (left, leftRows ++ rows.extract i rows.size)

/-- The first two blocks of a table against the rows `p` to `q - 1` of the target. The first block
ends with the record `c - 1`. -/
def compareBlocks (S : Setting) (T : Table) (record : Nat → Array (Nat × Nat))
    (step : Nat) (rows : Array Nat) (c p q : Nat) : MetaM Tested := do
  let lit := mkRawNatLit
  let head := #[S.target, S.denominator, T.expr]
  let top := 2 ^ 64
  -- the end of the second block
  let mut stop := c
  let mut last := 0
  for i in [c:T.stop] do
    let r := record i
    if !areIncreasing last (r.map (·.1)) || r.all (isZeroLabel ·.1) then break
    last := r.back!.1
    stop := i + 1
  let collect (a b : Nat) := (Array.range' a (b - a)).flatMap record
  let mut b := T.first
  let mut b' := c
  let mut row := p
  let mut queue : Array Nat := #[]
  let mut ea := entriesExpr #[]
  let mut et := rowsExpr #[]
  let mut proof := mkAppN (mkConst ``Next.Blocks.start) (head ++ #[lit T.first, lit c, lit p])
  while b < c || b' < stop || row < q do
    -- records of the first block, fewer if they reach over many rows
    let mut d := min (b + step) c
    let mut entries := collect b d
    let mut s := if d < c then firstRowAfter rows entries.back!.1 else q
    while s > row + 64 * step && d > b + 1 do
      d := b + (d - b) / 2
      entries := collect b d
      s := firstRowAfter rows entries.back!.1
    if s > row + 64 * step then
      -- many rows before the next label
      let next := if entries.size = 0 then q else firstRowAfter rows (entries[0]!.1 - 1)
      if next > row + 32 * step then
        d := b
        entries := #[]
        s := min next (row + 64 * step)
    let (e₁, t₁) := exceptionsBy S.isEqual entries (rows.extract row s)
    -- records of the second block up to the label that is reached
    let reached := if s ≥ q then top else TargetRows.label rows[s]!
    let mut d' := b'
    while d' < min stop (b' + step) && (record d').back!.1 < reached do d' := d' + 1
    let (e₂, t₂) := exceptionsBy S.isEqual (collect b' d') (queue ++ t₁)
    let next := if d' < stop then (record d')[0]!.1 else top
    let (gone, left) := t₂.partition fun t => TargetRows.label t < next
    if d = b && d' = b' && s = row then
      throwError "remaining_rows_next: no progress at the records {b} and {b'}"
    let (E₁, E₂) := (entriesExpr e₁, entriesExpr e₂)
    let args := head ++ #[lit b, lit d, lit b', lit d', lit row, lit s, rowsExpr queue,
      rowsExpr t₁, rowsExpr gone, rowsExpr left, E₁, E₂]
    let name := S.name ++ .mkSimple s!"step{b}_{b'}_{row}"
    declareTheorem name (mkAppN (mkConst ``Next.StepTests) args)
      (mkAppN (mkConst ``Next.StepTests.mk) (args ++ Array.replicate 6 testProof))
    proof := mkAppN (mkConst ``Next.Blocks.step) (head ++ #[lit T.first, lit b, lit d, lit c,
      lit b', lit d', lit p, lit row, lit s, ea, E₁, E₂, et, rowsExpr queue, rowsExpr gone,
      rowsExpr t₁, rowsExpr left, S.isDenominator, proof, mkConst name])
    ea := appendExpr entryType ea (appendExpr entryType E₁ E₂)
    et := appendExpr natType et (rowsExpr gone)
    b := d
    b' := d'
    row := s
    queue := left
  proof := mkAppN (mkConst ``Next.Blocks.toPiece) (head ++ #[lit T.first, lit c, lit stop, lit p,
    lit q, ea, et, rowsExpr queue, proof])
  return ⟨stop, p, ea, appendExpr natType et (rowsExpr queue), proof⟩

/-- The records from the end of `start` on, without rows of the target, in tests of at most `step`
records. Records whose labels all belong to vanishing sectors have tests of their own. -/
def testRecords (S : Setting) (T : Table) (record : Nat → Array (Nat × Nat)) (step row : Nat)
    (start : Tested) : MetaM Tested := do
  let lit := mkRawNatLit
  let head := #[S.target, S.denominator, T.expr]
  let isZero (c : Nat) := (record c).all (isZeroLabel ·.1)
  let noRows := rowsExpr #[]
  let mut done := start
  while done.stop < T.stop do
    let c := done.stop
    let mut d := c + 1
    while d < T.stop && d < c + step && isZero d == isZero c do d := d + 1
    let range := #[lit c, lit d]
    let ea := if isZero c then entriesExpr #[] else
      entriesExpr ((Array.range' c (d - c)).flatMap record)
    let proof := if isZero c then
        mkAppN (mkConst ``Next.Piece.of_areZeroLabels)
          (head ++ range ++ #[lit row, testProof, testProof])
      else mkAppN (mkConst ``Next.Piece.of_compare)
        (head ++ range ++ #[lit row, lit row, ea, noRows, S.isDenominator] ++
          Array.replicate 3 testProof)
    let name := S.name ++ .mkSimple s!"records{c}"
    declareTheorem name (mkAppN (mkConst ``Next.Piece)
      (head ++ range ++ #[lit row, lit row, ea, noRows])) proof
    done := ⟨d, done.firstRow, appendExpr entryType done.entries ea,
      appendExpr natType done.rows noRows,
      mkAppN (mkConst ``Next.Piece.append) (head ++ #[lit T.first, lit c, lit d,
        lit done.firstRow, lit row, lit row, done.entries, ea, done.rows, noRows, done.proof,
        mkConst name])⟩
  return done

/-- See the head of the file. -/
syntax (name := remainingRowsNext) "remaining_rows_next " ident ident num &" against " ident
  (&" step " num)? : command

/-- Finds the exceptions of one table and declares its tests and the theorem `N.piece`. -/
def testTable (n j : Ident) (x : Nat) (d : Ident) (step : Nat) : MetaM Unit := do
  let N := (← getCurrNamespace) ++ n.getId
  let J := (← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom j (j.getId ++ `tables))).getPrefix
  let tables ← listValue (mkConst (J ++ `tables))
  let totals ← natListValue (mkConst (J ++ `totals))
  unless 0 < x && x ≤ tables.size do
    throwError "remaining_rows_next: there are {tables.size} tables"
  let x := x - 1
  let T ← readTable tables totals x
  declareDef (N ++ `table) (mkConst ``JoinTable) T.expr
  let T := { T with expr := mkConst (N ++ `table) }
  let D ← realizeGlobalConstNoOverloadWithInfo d
  let K := (← listValue (mkConst (J ++ `tableDenominators)))[x]!
  let k ← natValue K
  unless k * 2 ^ 23 ≤ 2 ^ (Next.coefficientBits - 18) do
    throwError "remaining_rows_next: the denominator of the table {x + 1} has {Nat.log2 k + 1} \
      bits, the comparison with the target has room for {Next.coefficientBits - 41} bits"
  let constant := nextConstant k
  let isDenominator := N ++ `isDenominator
  declareTheorem isDenominator (mkApp (mkConst ``IsDenominatorNext) K)
    (mkApp2 (mkConst ``isDenominatorNext_of_ble) K testProof)
  let S : Setting := {
    name := N
    target := mkConst D
    denominator := K
    isDenominator := mkConst isDenominator
    isEqual := matchesRow Next.coefficientBits Next.orderCount 19 nextBias k constant }
  let records ← (Array.range' T.first (T.stop - T.first)).mapM fun c => readRecord T c
  let record (c : Nat) := records[c - T.first]!
  let rows ← readRows D
  -- the first row of this table
  let mut p := 0
  for i in (List.range x).reverse do
    let T' ← readTable tables totals i
    let (c, last) ← readBlock T' T'.first
    if c > T'.first then p := firstRowAfter rows last; break
  let (c, last) ← readBlock T T.first
  let q := if x + 1 = tables.size then rows.size
    else if c > T.first then firstRowAfter rows last else p
  let t ← testRecords S T record step q (← compareBlocks S T record step rows c p q)
  let lit := mkRawNatLit
  declareDef (N ++ `entries) (listType entryType) t.entries
  declareDef (N ++ `rows) (listType natType) t.rows
  declareTheorem (N ++ `piece) (mkAppN (mkConst ``Next.Piece) #[S.target, S.denominator, T.expr,
    lit T.first, lit T.stop, lit p, lit q, mkConst (N ++ `entries), mkConst (N ++ `rows)]) t.proof

elab_rules : command
  | `(remaining_rows_next $n:ident $j:ident $x:num against $d:ident $[step $s:num]?) =>
    liftTermElabM <| withOptions (Elab.async.set · false) <|
      testTable n j x.getNat d ((s.map (·.getNat)).getD 16)

end QED.FourLoop.GroupV.NextRemainingRowsLoader

end

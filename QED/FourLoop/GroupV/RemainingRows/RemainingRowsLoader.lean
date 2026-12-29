/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.RemainingRows.TablePieces
public meta import QED.FourLoop.GroupV.RemainingRows.TablePieces
public import Lean.Elab.Command
public meta import Lean.Elab.Command

/-!
# A command for the remaining rows of one table

Let `J` be the result of the command `joined_tables`, with the tables `J.tables` and the numbers
`J.totals` of their first remaining records.

* `remaining_rows N J x against D` compares the remaining rows of the table with the number `x`,
  beginning with 1, with the rows of the target `D`. The rows of the target are divided among the
  tables: a table begins after the last label of the first block of the table before.
* `remaining_rows N J x` is the command for the wide format, without a target.

Both declare `N.table`, the exceptions `N.entries`, for the usual format also `N.rows`, and
`N.piece`, the theorem `Usual.Piece` or `Wide.Piece` for all remaining records of the table. An
optional number `step n` at the end is the largest number of records in one test.

The command only finds the numbers. Each test is a theorem that the kernel checks.
-/

public meta section

open Lean Meta Elab Command

namespace QED.FourLoop.GroupV.RemainingRowsLoader

open RemainingRows Relations

/-! ### Reading and writing expressions -/

/-- The value of an expression, computed by the kernel. -/
def value (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) {} e)

/-- The value of a natural number. -/
partial def natValue (e : Expr) : MetaM Nat := do
  match ← value e with
  | .lit (.natVal n) => return n
  | e =>
    if e.isConstOf ``Nat.zero then return 0
    else if e.isAppOfArity ``Nat.succ 1 then return (← natValue e.appArg!) + 1
    else throwError "remaining_rows: this is no number"

/-- The entries of a list. -/
partial def listValue (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e ← value e
  if e.isAppOf ``List.cons then listValue (e.getArg! 2) (acc.push (e.getArg! 1))
  else if e.isAppOf ``List.nil then return acc
  else throwError "remaining_rows: this is no list"

/-- The value of a list of natural numbers. -/
def natListValue (e : Expr) : MetaM (Array Nat) := do (← listValue e).mapM natValue

/-- The type of natural numbers. -/
def natType : Expr := mkConst ``Nat

/-- The type of entries. -/
def entryType : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) natType natType

/-- The type of lists of `t`. -/
def listType (t : Expr) : Expr := mkApp (mkConst ``List [.zero]) t

/-- A list as an expression. -/
def listExpr (t : Expr) (l : Array Expr) : Expr :=
  l.foldr (mkApp3 (mkConst ``List.cons [.zero]) t) (mkApp (mkConst ``List.nil [.zero]) t)

/-- A list of numbers as an expression. -/
def rowsExpr (l : Array Nat) : Expr := listExpr natType (l.map mkRawNatLit)

/-- A list of entries as an expression. -/
def entriesExpr (l : Array (Nat × Nat)) : Expr :=
  listExpr entryType <| l.map fun a => mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natType natType
    (mkRawNatLit a.1) (mkRawNatLit a.2)

/-- Two lists, one after the other. -/
def appendExpr (t a b : Expr) : Expr := mkApp3 (mkConst ``List.append [.zero]) t a b

/-- The proof of a Boolean test by evaluation. -/
def testProof : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Declares a definition whose value other files see. -/
def declareDef (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl (forceExpose := true) <| .defnDecl
    { name := n, levelParams := [], type := type, value := value, hints := .abbrev,
      safety := .safe }

/-- Declares a theorem. -/
def declareTheorem (n : Name) (type value : Expr) : CoreM Unit :=
  addDecl <| .thmDecl { name := n, levelParams := [], type := type, value := value }

/-! ### The records and the rows -/

/-- What the command reads from a table: the table itself, the hosts of its labels, the first
remaining record, and the first record after the end. -/
structure Table where
  expr : Expr
  hosts : List Nat
  first : Nat
  stop : Nat

/-- The number `i` of the joined tables, counted from 0. -/
def readTable (tables : Array Expr) (totals : Array Nat) (i : Nat) : MetaM Table := do
  let e := tables[i]!
  let hosts ← natListValue (mkApp (mkConst ``JoinFile.fam) (mkApp (mkConst ``JoinTable.data) e))
  return ⟨e, hosts.toList, totals[i]!, ← natValue (mkApp (mkConst ``JoinTable.stop) e)⟩

/-- The labels of the record `c`. -/
def readLabels (T : Table) (c : Nat) : MetaM (Array Nat) := do
  let kinds := mkApp (mkConst ``JoinFile.kinds) (mkApp (mkConst ``JoinTable.data) T.expr)
  let node := mkApp3 (mkConst ``KT.node) kinds (mkConst ``lev) (mkRawNatLit c)
  return (← natListValue (mkApp (mkConst ``KT.labs) node)).map (hostLabel T.hosts) |>.take 32

/-- The entries of the record `c`: labels and multipliers. The multipliers are not read, and are 0
here, if all labels belong to vanishing sectors; no test uses them. -/
def readRecord (T : Table) (c : Nat) : MetaM (Array (Nat × Nat)) := do
  let labels ← readLabels T c
  if labels.all isZeroLabel then return labels.map (·, 0)
  let tree := mkApp (mkConst ``JoinFile.tree) (mkApp (mkConst ``JoinTable.data) T.expr)
  let v ← value (mkApp (mkConst ``Dat.v) (mkApp2 (mkConst ``dat) tree (mkRawNatLit c)))
  labels.mapIdxM fun r y =>
    return (y, ← natValue (mkApp2 (mkConst ``VR.sel) v (mkRawNatLit r)))

/-- The labels increase, and the first one is after `last`. -/
def areIncreasing (last : Nat) (labels : Array Nat) : Bool :=
  (labels.foldl (fun (ok, last) y => (ok && last < y, y)) (true, last)).1

/-- The end of the block of records with increasing labels that begins with the record `c`, and its
last label. A record whose labels all belong to vanishing sectors ends the block. -/
def readBlock (T : Table) (c : Nat) : MetaM (Nat × Nat) := do
  let mut last := 0
  for i in [c:T.stop] do
    let labels ← readLabels T i
    if !areIncreasing last labels || labels.all isZeroLabel then return (i, last)
    last := labels.back!
  return (T.stop, last)

/-- All rows of the target. -/
def readRows (D : Name) : MetaM (Array Nat) := do
  let chunks ← natListValue (mkApp (mkConst ``allChunks) (mkConst D))
  return chunks.flatMap fun s => (TargetRows.chunkRows s).toArray

/-- The number of the first row with a label after `y`; empty rows are passed over. -/
def firstRowAfter (rows : Array Nat) (y : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := rows.size
  while lo < hi do
    let m0 := (lo + hi) / 2
    let mut m := m0
    while m < hi && rows[m]! == 0 do m := m + 1
    if m < hi && TargetRows.label rows[m]! ≤ y then lo := m + 1 else hi := m0
  return lo

/-- The exceptions of a comparison. -/
def exceptions (entries : Array (Nat × Nat)) (rows : Array Nat) :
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
      unless matchesTableRow v rows[i]! do
        left := left.push (y, v)
        leftRows := leftRows.push rows[i]!
      i := i + 1
    else left := left.push (y, v)
  return (left, leftRows ++ rows.extract i rows.size)

/-! ### The pieces -/

/-- A tested piece from the first remaining record on: the first record after it, its first row,
the exceptions, and the proof. -/
structure Tested where
  stop : Nat
  firstRow : Nat
  entries : Expr
  rows : Expr
  proof : Expr

/-- The first two blocks of a table in the usual format against the rows `p` to `q - 1` of the
target. The first block ends with the record `c - 1`. -/
def compareBlocks (N : Name) (D : Expr) (T : Table) (record : Nat → Array (Nat × Nat))
    (step : Nat) (rows : Array Nat) (c p q : Nat) : MetaM Tested := do
  let lit := mkRawNatLit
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
  let mut proof := mkAppN (mkConst ``Usual.Blocks.start) #[D, T.expr, lit T.first, lit c, lit p]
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
    let (e₁, t₁) := exceptions entries (rows.extract row s)
    -- records of the second block up to the label that is reached
    let reached := if s ≥ q then top else TargetRows.label rows[s]!
    let mut d' := b'
    while d' < min stop (b' + step) && (record d').back!.1 < reached do d' := d' + 1
    let (e₂, t₂) := exceptions (collect b' d') (queue ++ t₁)
    let next := if d' < stop then (record d')[0]!.1 else top
    let (gone, left) := t₂.partition fun t => TargetRows.label t < next
    if d = b && d' = b' && s = row then
      throwError "remaining_rows: no progress at the records {b} and {b'}"
    let (E₁, E₂) := (entriesExpr e₁, entriesExpr e₂)
    let args := #[D, T.expr, lit b, lit d, lit b', lit d', lit row, lit s, rowsExpr queue,
      rowsExpr t₁, rowsExpr gone, rowsExpr left, E₁, E₂]
    let name := N ++ .mkSimple s!"step{b}_{b'}_{row}"
    declareTheorem name (mkAppN (mkConst ``Usual.StepTests) args)
      (mkAppN (mkConst ``Usual.StepTests.mk) (args ++ Array.replicate 6 testProof))
    proof := mkAppN (mkConst ``Usual.Blocks.step) #[D, T.expr, lit T.first, lit b, lit d, lit c,
      lit b', lit d', lit p, lit row, lit s, ea, E₁, E₂, et, rowsExpr queue, rowsExpr gone,
      rowsExpr t₁, rowsExpr left, proof, mkConst name]
    ea := appendExpr entryType ea (appendExpr entryType E₁ E₂)
    et := appendExpr natType et (rowsExpr gone)
    b := d
    b' := d'
    row := s
    queue := left
  proof := mkAppN (mkConst ``Usual.Blocks.toPiece) #[D, T.expr, lit T.first, lit c, lit stop, lit p,
    lit q, ea, et, rowsExpr queue, proof]
  return ⟨stop, p, ea, appendExpr natType et (rowsExpr queue), proof⟩

/-- The records from `c` on without rows of the target, in tests of at most `step` records. Records
whose labels all belong to vanishing sectors have tests of their own. The target `D` is `none` for
the wide format; `start` is what was tested before. -/
def testRecords (N : Name) (D : Option Expr) (T : Table) (record : Nat → Array (Nat × Nat))
    (step row : Nat) (start : Option Tested) : MetaM Tested := do
  let lit := mkRawNatLit
  let isZero (c : Nat) := (record c).all (isZeroLabel ·.1)
  let piece := if D.isSome then ``Usual.Piece else ``Wide.Piece
  let head := D.toArray.push T.expr
  let mut done := start
  let mut c := (start.map (·.stop)).getD T.first
  let none' := (entriesExpr #[], rowsExpr #[])
  while c < T.stop do
    let mut d := c + 1
    while d < T.stop && d < c + step && isZero d == isZero c do d := d + 1
    let zero := isZero c
    let ea := if zero then none'.1 else
      entriesExpr ((Array.range' c (d - c)).flatMap record)
    let name := N ++ .mkSimple s!"records{c}"
    let range := #[lit c, lit d]
    let rowRange := if D.isSome then #[lit row, lit row] else #[]
    let type := mkAppN (mkConst piece)
      (head ++ range ++ rowRange ++ #[ea] ++ (if D.isSome then #[none'.2] else #[]))
    let proof := match D, zero with
      | some D, true => mkAppN (mkConst ``Usual.Piece.of_areZeroLabels)
          #[D, T.expr, lit c, lit d, lit row, testProof, testProof]
      | some D, false => mkAppN (mkConst ``Usual.Piece.of_compare)
          #[D, T.expr, lit c, lit d, lit row, lit row, ea, none'.2, testProof, testProof, testProof]
      | none, true => mkAppN (mkConst ``Wide.Piece.of_areZeroLabels)
          #[T.expr, lit c, lit d, testProof, testProof]
      | none, false => mkAppN (mkConst ``Wide.Piece.of_compare)
          #[T.expr, lit c, lit d, ea, testProof, testProof]
    declareTheorem name type proof
    done := some <| match done with
      | none => ⟨d, row, ea, none'.2, mkConst name⟩
      | some t =>
        let a := lit T.first
        let proof := match D with
          | some D => mkAppN (mkConst ``Usual.Piece.append) #[D, T.expr, a, lit c, lit d,
              lit t.firstRow, lit row, lit row, t.entries, ea, t.rows, none'.2,
              t.proof, mkConst name]
          | none => mkAppN (mkConst ``Wide.Piece.append)
              #[T.expr, a, lit c, lit d, t.entries, ea, t.proof, mkConst name]
        ⟨d, t.firstRow, appendExpr entryType t.entries ea,
          appendExpr natType t.rows none'.2, proof⟩
    c := d
  match done with
  | some t => return t
  | none => throwError "remaining_rows: no remaining records"

/-- `remaining_rows N J x against D` and `remaining_rows N J x` test the remaining rows of the table
with the number `x` of the joined tables `J`, see the head of the file. -/
syntax (name := remainingRows) "remaining_rows " ident ident num (&" against " ident)?
  (&" step " num)? : command

/-- Finds the exceptions of one table and declares its tests and the theorem `N.piece`. -/
def testTable (n j : Ident) (x : Nat) (d : Option Ident) (step : Nat) : MetaM Unit := do
  let N := (← getCurrNamespace) ++ n.getId
  let J := (← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom j (j.getId ++ `tables))).getPrefix
  let tables ← listValue (mkConst (J ++ `tables))
  let totals ← natListValue (mkConst (J ++ `totals))
  unless 0 < x && x ≤ tables.size do throwError "remaining_rows: there are {tables.size} tables"
  let x := x - 1
  let T ← readTable tables totals x
  declareDef (N ++ `table) (mkConst ``JoinTable) T.expr
  let T := { T with expr := mkConst (N ++ `table) }
  let records ← (Array.range' T.first (T.stop - T.first)).mapM fun c => readRecord T c
  let record (c : Nat) := records[c - T.first]!
  let lit := mkRawNatLit
  match d with
  | none =>
    let t ← testRecords N none T record step 0 none
    declareDef (N ++ `entries) (listType entryType) t.entries
    declareTheorem (N ++ `piece) (mkAppN (mkConst ``Wide.Piece)
      #[T.expr, lit T.first, lit T.stop, mkConst (N ++ `entries)]) t.proof
  | some d =>
    let D ← realizeGlobalConstNoOverloadWithInfo d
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
    let start ← compareBlocks N (mkConst D) T record step rows c p q
    let t ← testRecords N (some (mkConst D)) T record step q (some start)
    declareDef (N ++ `entries) (listType entryType) t.entries
    declareDef (N ++ `rows) (listType natType) t.rows
    declareTheorem (N ++ `piece) (mkAppN (mkConst ``Usual.Piece) #[mkConst D, T.expr, lit T.first,
      lit T.stop, lit p, lit q, mkConst (N ++ `entries), mkConst (N ++ `rows)]) t.proof

elab_rules : command
  | `(remaining_rows $n:ident $j:ident $x:num $[against $d:ident]? $[step $s:num]?) =>
    liftTermElabM <| withOptions (Elab.async.set · false) <|
      testTable n j x.getNat d ((s.map (·.getNat)).getD 16)

end QED.FourLoop.GroupV.RemainingRowsLoader

end

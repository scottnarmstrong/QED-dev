/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Path.EliminationText
public meta import QED.FourLoop.GroupV.Path.UpperTests

/-!
# Reading the data of the eliminated rows

The commands of this file write the constants for the tests of `UpperTests.lean`. Every constant
goes through the kernel with `addDecl`. Nothing has to be trusted here: the tests say what the
constants are. A line of a text can also have several of the lines described here, with two spaces
between them. Fields of an entry are separated by commas, entries by semicolons, and `-` is the
empty list.

* `path_upper_relations "…"`: the labels and the relations. The lines are `l`, `k`, `p`, `r`, `q`
  and `O` of `path_sector` in `SectorText.lean`. The labels have the numbers 0, 1, 2, … in their
  order, and the line `O` gives the numbers of the relations. The definitions are the tables `label`
  and `relation` and the meanings `sources`, a table of lists for at most 2,000 relations each; the
  list `k` begins with the relation `first k`. The theorems `table0`, `labels0`, … say that the
  tables have the entries of the lists.
* `path_upper_rows R "…"`: the rows, with `R` relations. A polynomial is a list of rows, one for
  each power of `d - 4`, with the coefficients of the powers of `z`; the rows are separated by
  semicolons. The lines are
  `F f poly` (a factor of the denominators),
  `P w nz nh ht zm em nr` (the digits of the next row),
  `E degZ degE bits k powers factor side places` (the row: the multiple is written out as
  `i,j,c;…`, and it is `k` times the powers `f,n;…`; the entries `label:i,j,c;…` of the row are
  separated by `|`),
  `W r k powers poly` (the multiplier of the relation `r` in the last row, as a polynomial divided
  by `k` and the powers),
  `J start…` (the first column of each part, and the number of all columns),
  `K low…` (a bound for the packed labels before each part, and one for all of them),
  `B j b z` (a block of digits for the part `j` of the last row) and
  `c j block label k powers poly n` (a function that remains, in the order of the labels; it takes
  `n` rows of the block).
  The multipliers and the functions are multiplied by the multiple of the row. The definitions are
  `params`, `row`, `vector`, `part`, `record`, `low`, `start`, `used` and `used'`, and the
  theorems `vectors0`, `vectors1`, … say that the columns have the entries of `vector`.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- The type of the functions from the natural numbers. -/
def fromNat (T : Expr) : Expr := mkForall `i .default (mkConst ``Nat) T

/-- A table with the entries of a list. -/
def addTable (n : Name) (T : Expr) (d : Expr) (a : Array Expr) : CoreM Unit := do
  let t := n.appendAfter "Tree"
  addDef t (mkApp (F "LookupTree") T) (tree T a 0 1)
  addDef n (fromNat T) (mkApp3 (q "LookupTree" "get") T d (mkConst t))

/-- See the head of the file. -/
elab "path_upper_relations " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut S : State := {}
  let mut labels : Array Expr := #[]
  for l in entries s.getString do
    unless l.isEmpty do
      let w := l.splitOn " "
      S ← relationLine ns S w
      if let "l" :: n :: id :: _ := w then
        unless id.toNat? == some labels.size do throwError "the label {n} has a wrong number"
        labels := labels.push (mkConst (ns ++ .mkSimple n))
  let label := F "Label"
  let relation := F "Relation"
  let source := F "RelationSource"
  addTable (ns ++ `label) label (labels.getD 0 (mkApp3 (q "Label" "mk") (mkRawNatLit 0)
    (mkRawNatLit 0) (q "GroupValues" "z"))) labels
  addTable (ns ++ `relation) relation (S.relations.getD 0 (mkApp3 (q "Relation" "mk")
    (q "ShortTerms" "z") (q "ShortTerms" "z") (q "GroupList" "z"))) S.relations
  let lists := listType (listType relation)
  let mut all : Array Expr := #[]
  let mut first : Array Expr := #[mkRawNatLit 0]
  for i in [0:(S.sources.size + 1999) / 2000] do
    let n := ns ++ .mkSimple s!"sources{i}"
    all := all.push (mkConst n)
    first := first.push (mkRawNatLit (min S.sources.size (2000 * i + 2000)))
    many n source (S.sources.extract (2000 * i) (2000 * i + 2000))
    let maps := mkApp4 (mkConst ``List.map [.zero, .zero]) (listType source) (listType relation)
      (mkApp3 (mkConst ``List.map [.zero, .zero]) source relation (q "RelationSource" "r"))
      (mkConst n)
    addEq (ns ++ .mkSimple s!"table{i}") lists (mkApp3 (pathConst "relationTable")
      (mkConst (ns ++ `relation)) maps (mkRawNatLit (2000 * i))) maps
    addEq (ns ++ .mkSimple s!"labels{i}") (listType (listType label))
      (mkApp2 (pathConst "relationEntries") (mkConst (ns ++ `label)) maps)
      (mkApp (pathConst "relationKeys") maps)
  addTable (ns ++ `sources) (listType (listType source))
    (mkApp (mkConst ``List.nil [.zero]) (listType source)) all
  addTable (ns ++ `first) (mkConst ``Nat) (mkRawNatLit 0) first

/-- An integer. -/
def int (s : String) : CoreM Int := match s.toInt? with
  | some n => pure n
  | none => throwError "not an integer: {s}"

/-- An integer as an expression. -/
def intE (n : Int) : Expr := match n with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-- The value of a polynomial, a list of rows, at powers of two: `2 ^ b` for `z` and `2 ^ (b z)` for
`d - 4`. -/
def valueAt (p : Array (Array Int)) (b z : Nat) : Int :=
  let row (r : Array Int) : Int := r.foldr (fun c x => x * (2 ^ b : Nat) + c) 0
  p.foldr (fun r x => x * (2 ^ (b * z) : Nat) + row r) 0

/-- A polynomial. -/
def rowsOf (s : String) : CoreM (Array (Array Int)) :=
  (s.splitOn ";").toArray.mapM fun r => (r.splitOn ",").toArray.mapM int

/-- Powers of factors. -/
def powersOf (s : String) : CoreM (List (Nat × Nat)) := (semi s).mapM fun x =>
  match (x.splitOn ",").map (·.toNat?) with
  | [some f, some n] => pure (f, n)
  | _ => bad [s]

/-- A pair. -/
def pairE (S T a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) S T a b

/-- The type of the pairs. -/
def pairType (S T : Expr) : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) S T

/-- The type of the terms of a polynomial. -/
def termType : Expr := pairType (mkConst ``Nat) (pairType (mkConst ``Nat) (mkConst ``Int))

/-- A polynomial with its terms, as an expression. -/
def polyE (s : String) : CoreM Expr := do
  let mut a : Array Expr := #[]
  for x in semi s do
    let [i, j, c] := x.splitOn "," | bad [x]
    let t := pairE (mkConst ``Nat) (mkConst ``Int) (← lit j) (intE (← int c))
    a := a.push (pairE (mkConst ``Nat) (pairType (mkConst ``Nat) (mkConst ``Int)) (← lit i) t)
  return listOf termType a

/-- A function that remains: label, block, polynomial, integer and powers of its cofactor. -/
structure Rest where
  /-- the packed label -/
  key : Nat
  /-- the number of the block -/
  block : Nat
  /-- the numerator -/
  num : Array (Array Int)
  /-- the integer of the cofactor -/
  int : Nat
  /-- the powers of the cofactor -/
  powers : List (Nat × Nat)
  /-- the number of the powers of `d - 4` -/
  rows : Nat

/-- What the lines of the rows have given so far. -/
structure RowState where
  /-- the factors -/
  factors : Std.HashMap Nat (Array (Array Int)) := {}
  /-- values of powers of factors -/
  values : Std.HashMap (Nat × Nat × Nat × Nat) Int := {}
  /-- the parameters of the rows -/
  params : Array Expr := #[]
  /-- the digits of the last row: `w`, `nz` -/
  digits : Nat × Nat := (0, 0)
  /-- the integer of the multiple of the last row -/
  int : Nat := 1
  /-- the powers of the multiple of the last row -/
  powers : List (Nat × Nat) := []
  /-- the rows -/
  rows : Array Expr := #[]
  /-- the values of the multipliers: relation, row, value -/
  vectors : Std.HashMap Nat (Array (Nat × Int)) := {}
  /-- the first columns of the parts -/
  start : Array Nat := #[]
  /-- the bounds of the packed labels of the parts -/
  low : Array Nat := #[]
  /-- the blocks of the parts of the rows: `b`, `z` -/
  blocks : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
  /-- the functions of the parts of the rows -/
  rests : Std.HashMap (Nat × Nat) (Array Rest) := {}

/-- The integer and the powers that are missing in a denominator. -/
def RowState.cofactor (S : RowState) (k : Nat) (p : List (Nat × Nat)) :
    CoreM (Nat × List (Nat × Nat)) := do
  unless k > 0 && S.int % k == 0 do throwError "the integer {k} does not divide {S.int}"
  unless p.all fun u => S.powers.any fun v => v.1 == u.1 && u.2 ≤ v.2 do
    throwError "powers {p} that are not in {S.powers}"
  return (S.int / k, S.powers.map fun v => (v.1, v.2 - ((p.lookup v.1).getD 0)))

/-- A polynomial times its cofactor at powers of two. -/
def RowState.value (S : RowState) (num : Array (Array Int)) (k : Nat) (p : List (Nat × Nat))
    (b z : Nat) : CoreM (Int × RowState) := do
  let mut S := S
  let mut x := valueAt num b z * k
  for (f, n) in p do
    unless n == 0 do
      let some q := S.factors[f]? | throwError "no factor {f}"
      let v := match S.values[(f, n, b, z)]? with
        | some v => v
        | none => valueAt q b z ^ n
      S := { S with values := S.values.insert (f, n, b, z) v }
      x := x * v
  return (x, S)

/-- A line of the rows. -/
def rowLine (ns : Name) (S : RowState) (l : String) : CoreM RowState := do
  match l.splitOn " " with
  | ["F", f, p] => return { S with factors := S.factors.insert (← nat f) (← rowsOf p) }
  | ["P", w, nz, nh, ht, zm, em, nr] => do
    let a ← [w, nz, nh, ht, zm, em, "1", nr].mapM lit
    return { S with params := S.params.push (mkAppN (q "PackParams" "mk") a.toArray),
                    digits := (← nat w, ← nat nz) }
  | ["E", dz, de, bits, k, p, f, side, places] => do
    let mut e : Array Expr := #[]
    for x in if side == "-" then [] else side.splitOn "|" do
      let [κ, p] := x.splitOn ":" | bad [x]
      e := e.push (pairE (mkConst ``Nat) (listType termType) (← lit κ) (← polyE p))
    let pl ← (semi places).toArray.mapM lit
    let c := mkApp2 (q "DigitClass" "mk") (mkRawNatLit S.digits.1) (mkRawNatLit S.digits.2)
    let n := ns ++ .mkSimple s!"row{S.rows.size}"
    addDef n (pathConst "UpperRow") (mkAppN (mkConst `QED.FourLoop.GroupV.Path.UpperRow.mk)
      #[← polyE f, ← lit dz, ← lit de, listOf (pairType (mkConst ``Nat) (listType termType)) e,
        listOf (mkConst ``Nat) pl, ← lit bits, c])
    return { S with rows := S.rows.push (mkConst n), int := ← nat k, powers := ← powersOf p }
  | ["W", r, k, p, num] => do
    let (k', p') ← S.cofactor (← nat k) (← powersOf p)
    let (x, S) ← S.value (← rowsOf num) k' p' S.digits.1 S.digits.2
    let r ← nat r
    return { S with vectors := S.vectors.insert r
                      ((S.vectors.getD r #[]).push (S.rows.size - 1, x)) }
  | "J" :: a => return { S with start := (← a.mapM nat).toArray }
  | "K" :: a => return { S with low := (← a.mapM nat).toArray }
  | ["B", j, b, z] => do
    let i := (← nat j, S.rows.size - 1)
    return { S with blocks := S.blocks.insert i ((S.blocks.getD i #[]).push (← nat b, ← nat z)) }
  | ["c", j, B, κ, k, p, num, a] => do
    let i := (← nat j, S.rows.size - 1)
    let (k', p') ← S.cofactor (← nat k) (← powersOf p)
    let t : Rest := ⟨← nat κ, ← nat B, ← rowsOf num, k', p', ← nat a⟩
    return { S with rests := S.rests.insert i ((S.rests.getD i #[]).push t) }
  | l => bad l

/-- The number of bits of `n - 1`. -/
def logUp (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- The numbers `x i`, each with `s` bits. -/
partial def joinParts (s : Nat) (x : Array Nat) (a b : Nat) : Nat :=
  if b ≤ a + 1 then x.getD a 0 else
    let m := (a + b) / 2
    joinParts s x a m + (joinParts s x m b) <<< (s * (m - a))

/-- The record of the part `j` of the row `g`. -/
def recordOf (S : RowState) (j g : Nat) (n : Name) : CoreM RowState := do
  let mut S := S
  let a := S.rests.getD (j, g) #[]
  let mut e : Array Nat := Array.replicate a.size 0
  let mut B := q "DigitBlocks" "z"
  let blocks := S.blocks.getD (j, g) #[]
  for i in [0:blocks.size] do
    let c := blocks.size - 1 - i
    let some (b, z) := blocks[c]? | throwError "no block"
    let mut rows : Array Nat := #[]
    for u in [0:a.size] do
      let some t := a[u]? | throwError "no function"
      if t.block == c then
        let (x, S') ← S.value t.num t.int t.powers b z
        S := S'
        let ones := (2 ^ (b * z * t.rows) - 1) / (2 ^ b - 1)
        let y := x + (ones * 2 ^ (b - 1) : Nat)
        unless 0 ≤ y && y < (2 ^ (b * z * t.rows) : Nat) do throwError "the block {c} is too small"
        unless rows.size + t.rows < 65536 do throwError "the block {c} is too large"
        e := e.set! u (t.key + 1 <<< 384 + c <<< 448 + rows.size <<< 464 + t.rows <<< 480)
        rows := rows.push y.toNat
        for _ in [1:t.rows] do rows := rows.push 0
    let x := joinParts (b * z) rows 0 rows.size
    let m := mkAppN (q "DigitBlock" "mk") #[mkRawNatLit b, mkRawNatLit z,
      mkRawNatLit (logUp z + logUp rows.size), mkRawNatLit (logUp rows.size), mkRawNatLit x]
    B := mkApp2 (q "DigitBlocks" "c") m B
  addDef n (F "StoredValue") (mkApp3 (q "StoredValue" "mk") (mkRawNatLit a.size) B
    (mkRawNatLit (joinParts 512 e 0 e.size)))
  return S

/-- The terms of a list: coefficient, or nothing for the number 1, and label. -/
partial def termsOf (e : Expr) (a : Array (Option Expr × Expr) := #[]) :
    CoreM (Array (Option Expr × Expr)) :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``QED.Algebra.RatCert.Replay.ShortTerms.z, _ => return a
  | some ``QED.Algebra.RatCert.Replay.ShortTerms.o, #[L, t] => termsOf t (a.push (none, L))
  | some ``QED.Algebra.RatCert.Replay.ShortTerms.c, #[k, L, t] => termsOf t (a.push (some k, L))
  | _, _ => throwError "not a list of terms: {e}"

/-- See the head of the file. -/
elab "path_upper_rows " count:num s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let nat := mkConst ``Nat
  let label := F "Label"
  let mut S : RowState := {}
  for l in entries s.getString do
    unless l.isEmpty do S ← rowLine ns S l
  let G := S.rows.size
  let R := count.getNat
  let some p0 := S.params[0]? | throwError "no rows"
  let some r0 := S.rows[0]? | throwError "no rows"
  addTable (ns ++ `params) (F "PackParams") p0 S.params
  addTable (ns ++ `row) (pathConst "UpperRow") r0 S.rows
  let none' := mkApp3 (q "Label" "mk") (mkRawNatLit 0) (mkRawNatLit 0) (q "GroupValues" "z")
  let mut vs : Array Expr := #[]
  for r in [0:R] do
    let v := (S.vectors.getD r #[]).foldr (fun (g, x) e => mkAppN (q "GroupValues" "c")
      #[mkRawNatLit g, mkRawNatLit 1, mkConst (if x ≥ 0 then ``Bool.true else ``Bool.false),
        mkRawNatLit x.natAbs, e]) (q "GroupValues" "z")
    let n := ns ++ .mkSimple s!"vector{r}"
    addDef n label (mkApp3 (q "Label" "mk") (mkRawNatLit r) (mkRawNatLit 0) v)
    vs := vs.push (mkConst n)
  addTable (ns ++ `vector) label (vs.getD 0 none') vs
  let J := S.start.size - 1
  let N := S.start.getD J 0
  let mut cols : Array (Array (Option Expr × Nat × Nat) × Array (Option Expr × Nat × Nat)) :=
    Array.replicate N (#[], #[])
  if R > 0 then
    let some (.defnInfo d) := (← getEnv).find? (ns ++ `relationTree) | throwError "no relations"
    let rec entry (t : Expr) (r fuel : Nat) : CoreM Expr := match fuel, t.getAppArgs with
      | k + 1, #[_, v, a, b] => if r == 0 then pure v else
        entry (if r % 2 == 1 then a else b) ((r - 1) / 2) k
      | _, _ => throwError "no relation {r}"
    for r in [0:R] do
      let #[p, n, _] := (← valueOf (← entry d.value r 64)).getAppArgs | throwError "no relation"
      for (l, sign) in [(p, true), (n, false)] do
        let mut s := 0
        for (k, L) in ← termsOf l do
          let i ← numberIn L 0
          unless i < N do throwError "a label without a column"
          cols := cols.modify i fun c => if sign then (c.1.push (k, r, s), c.2) else
            (c.1, c.2.push (k, r, s))
          s := s + 1
  let column := pathConst "UpperColumn"
  let terms (a : Array (Option Expr × Nat × Nat)) : Expr := a.foldr (fun (k, r, _) e =>
    let L := vs.getD r none'
    match k with
    | none => mkApp2 (q "ShortTerms" "o") L e
    | some k => mkApp3 (q "ShortTerms" "c") k L e) (q "ShortTerms" "z")
  let places (a : Array (Option Expr × Nat × Nat)) : Expr :=
    listOf nat (a.map fun u => mkRawNatLit u.2.2)
  let mut parts : Array Expr := #[]
  let mut used : Array Nat := #[0]
  let mut used' : Array Nat := #[0]
  let mut records : Array Expr := #[]
  for j in [0:J] do
    let a := cols.extract (S.start.getD j 0) (S.start.getD (j + 1) 0)
    let n := ns ++ .mkSimple s!"part{j}"
    many n column (a.map fun c => mkAppN (mkConst `QED.FourLoop.GroupV.Path.UpperColumn.mk)
      #[terms c.1, terms c.2, places c.1, places c.2])
    parts := parts.push (mkConst n)
    used := used.push (used.back! + a.foldl (fun m c => m + c.1.size) 0)
    used' := used'.push (used'.back! + a.foldl (fun m c => m + c.2.size) 0)
    addEq (ns ++ .mkSimple s!"vectors{j}") (listType (listType (listType label)))
      (mkApp2 (pathConst "columnEntries") (mkConst (ns ++ `vector)) (mkConst n))
      (mkApp (pathConst "columnKeys") (mkConst n))
    for g in [0:G] do
      let m := ns ++ .mkSimple s!"record{j}_{g}"
      S ← recordOf S j g m
      records := records.push (mkConst m)
  let numbers (n : Name) (a : Array Nat) : CoreM Unit :=
    addTable (ns ++ n) nat (mkRawNatLit 0) (a.map mkRawNatLit)
  addTable (ns ++ `part) (listType (listType column))
    (mkApp (mkConst ``List.nil [.zero]) (listType column)) parts
  numbers `low S.low
  numbers `start S.start
  numbers `used used
  numbers `used' used'
  let some c0 := records[0]? | throwError "no records"
  addTable (ns ++ `recordAt) (F "StoredValue") c0 records
  addDef (ns ++ `record) (fromNat (fromNat (F "StoredValue")))
    (mkLambda `j .default nat (mkLambda `g .default nat (mkApp (mkConst (ns ++ `recordAt))
      (mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) (mkRawNatLit G) (mkBVar 1))
        (mkBVar 0)))))

end QED.FourLoop.GroupV.Path.Text

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedJoin
public import QED.FourLoop.LoopB.LabelText
public meta import QED.FourLoop.LoopB.LabelText

/-!
# The tables of a verified solution, from a short text

The commands of this file write the tables of `SolvedData` and the rows `SRow`. Nothing has to be
trusted here: the tests of `SolvedTest.lean` and `SolvedJoin.lean` compare the data.

A text consists of words. A polynomial `a,b,c` is `a + b x + c x²`. The columns are those of the
solution: first the members and the free labels, below the number `Y.N` of the layout `Y`, then the
open label `j` in the column `Y.N + j`. The layout is a definition of the form `Lay.of B D N d c`.

* `solved_part P Y "…"` or `solved_part P Y t₁ t₂ …`: at most 256 entries of the tables, for the
  numbers `i` from a multiple of 256 on. The text is given directly, or by definitions
  `tᵢ : String` one after the other, cut between two words. The words of an entry are
  `;i e c=p c=p … / c=p … / L j:p … / k:l … / k=u …`.
  The first group is the expression of the open label `i`, with the denominator `e` and the
  numerators `p` in the columns `c`. The second is the relation `i`, the third its factor `L` and
  the multipliers of the open labels `j` in it. The last two have the rows `i` of the triangular
  factors of its block: the entries `l` of the lower one without the diagonal, and the entries
  `u` of the upper one with the diagonal, as natural numbers with the numbers `k` of the columns;
* `solved_data S Y m W h [P₀, P₁, …] "…"`: the definition `S : SolvedData` from its parts, which
  have the numbers from `0`, from `256` and so on. For each block the text has the words
  `;b p x₀`: the first number, the modulus and the integer at which the matrix is taken;
* `solved_rows Q Y K "…"`: the list `Q : List SRow`. The words of a row are
  `;i L g a c=p … / j:p … / c=p …`.
  Here `i` is the function, with its derivative in the column `K + i`, and `L` and `g` are the
  factors. The first group ends with the form of the certificate, the second has the multipliers of
  the open labels, and the third the row: `a` times the derivative and the entries `p` in the
  columns `c` below `Y.N`.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text.Solved

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage

/-- An integer as a term. -/
def intTerm : ℤ → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (natE n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (natE n)

/-- The type of a polynomial. -/
def polT : Expr := mkApp (mkConst ``List [.zero]) (mkConst ``Int)

/-- A polynomial as a term. -/
def polTerm (p : Pol) : Expr := listE (mkConst ``Int) (p.toList.map intTerm)

/-- The entries of a text, each as its groups of words. -/
def entriesText (s : List String) : Array (Array (Array String)) :=
  (s.flatMap words).foldl (init := #[]) fun l w =>
    if w.startsWith ";" then l.push #[#[(w.drop 1).toString]] else
      if w == "/" then l.modify (l.size - 1) (·.push #[]) else
        l.modify (l.size - 1) fun e => e.modify (e.size - 1) (·.push w)

/-- The number and the polynomial of a word, which are separated by `c`. -/
def pairOf (c w : String) : CoreM (ℕ × Pol) := do
  let [j, p] := w.splitOn c | throwError "wrong word {w}"
  return (j.toNat!, polyOf p)

/-- A form as a term. -/
def formTerm (ws : Array String) : CoreM Expr := do
  let l ← ws.toList.mapM (pairOf "=")
  return listE (prodE (mkConst ``Nat) polT) (l.map fun u =>
    pairE (mkConst ``Nat) polT (natE u.1) (polTerm u.2))

/-- The multipliers of the open labels as a term. -/
def multTerm (ws : Array String) : CoreM Expr := do
  let l ← ws.toList.mapM (pairOf ":")
  return listE (prodE polT (mkConst ``Nat)) (l.map fun u =>
    pairE polT (mkConst ``Nat) (polTerm u.2) (natE u.1))

/-- A row of a triangular factor as a term; `c` stands between a column and its entry. -/
def factorTerm (c : String) (ws : Array String) : CoreM Expr := do
  let n := mkConst ``Nat
  let l ← ws.toList.mapM fun w => do
    let [k, a] := w.splitOn c | throwError "wrong word {w}"
    return pairE n n (natE k.toNat!) (natE a.toNat!)
  return listE (prodE n n) l

/-- The numbers `B`, `D`, `N`, `d`, `c` of a layout. -/
def readLay (Y : Name) : CoreM (Array ℕ) := do
  let e ← valOf Y
  unless e.isAppOfArity ``Lay.of 5 do throwError "{Y} is not of the form Lay.of B D N d c"
  e.getAppArgs.mapM fun a => natOf a

/-- The sum of the numbers `v * 2 ^ (o - b)` for the pairs `(o, v)` of an increasing list, as a
balanced tree of sums. The partial sums of one level have together the size of the result. -/
partial def treeTerm (b : ℕ) (l : Array (ℕ × ℕ)) : Expr :=
  let sh (e : Expr) (k : ℕ) := if k = 0 then e else mkApp2 (mkConst ``Nat.shiftLeft) e (natE k)
  if h : l.size = 0 then natE 0 else
    if l.size = 1 then sh (natE l[0].2) (l[0].1 - b) else
      let m := l.extract (l.size / 2) l.size
      mkApp2 (mkConst ``Nat.add) (treeTerm b (l.extract 0 (l.size / 2)))
        (sh (treeTerm m[0]!.1 m) (m[0]!.1 - b))

/-- The number which stores the entries `ws` of a form below the column `N`, as a term which the
kernel evaluates: the number of the zero form, plus the positive and minus the negative
coefficients. The layout `Y` has the numbers `y`. -/
def layTerm (Y : Expr) (y : Array ℕ) (ws : Array String) : CoreM Expr := do
  let mut l : Array (ℕ × Pol) := #[]
  for w in ws do
    let (i, p) ← pairOf "=" w
    if y[2]! ≤ i then throwError "the column {i} is not below {y[2]!}"
    if l.any (·.1 == i) then throwError "the column {i} occurs twice"
    if y[3]! < p.size then throwError "the polynomial {p} has a degree above {y[3]! - 1}"
    if p.any fun a => 2 ^ y[4]! < a.natAbs then throwError "a coefficient of {p} is too large"
    l := l.push (i, p)
  let part (f : ℤ → ℕ) : Expr := treeTerm 0 <| ((l.qsort (·.1 < ·.1)).map fun (i, p) =>
    (y[0]! * y[1]! * i, p.foldr (fun a v => v * 2 ^ y[0]! + f a) 0)).filter (·.2 != 0)
  return mkApp2 (mkConst ``Nat.sub) (mkApp2 (mkConst ``Nat.add) (mkApp (mkConst ``Lay.b) Y)
    (part Int.toNat)) (part fun a => (-a).toNat)

/-- A block of a table with at most 256 entries. -/
def blockTerm (F : Name) (t x : Expr) (a : Array Expr) : CoreM Unit := do
  let (T, _, _) := tableE t x a
  addDef F (tableT t).2 T.appArg!

/-- The table with these blocks: its value as a function of the number. -/
def tableFun (F : Name) (t x : Expr) (bl : Array Expr) : CoreM Expr := do
  let d := Nat.clog 2 bl.size
  let rec go : ℕ → ℕ → Expr
    | 0, i => if h : i < bl.size then mkApp2 (mkConst ``BT.lf) t bl[i] else
      mkApp (mkConst ``BT.nil) t
    | d + 1, i => if bl.size ≤ i then mkApp (mkConst ``BT.nil) t else
      mkApp3 (mkConst ``BT.nd) t (go d i) (go d (i + 2 ^ d))
  let (_, e, _) := tableE t x #[x]
  let T ← defE F (tableT t).1 (go d 0)
  let e ← defE (F ++ `d) (tableT t).2 e
  return mkAppN (mkConst ``BT.at) #[t, T, e, natE (2 ^ d / 2)]

/-- The types and the empty entries of the four tables of a part, with their names. -/
def partTables : List (Name × Expr × Expr) :=
  let n := mkConst ``Nat
  let f := prodE n polT
  let u := prodE polT n
  let lu := mkApp (mkConst ``List [.zero]) u
  let ln := mkApp (mkConst ``List [.zero]) (prodE n n)
  [(`t, u, pairE polT n (polTerm #[]) (natE 0)),
    (`f, mkApp (mkConst ``List [.zero]) f, listE f []),
    (`w, prodE polT lu, pairE polT lu (polTerm #[]) (listE u [])),
    (`v, prodE ln ln, pairE ln ln (listE (prodE n n) []) (listE (prodE n n) []))]

/-- See the head of the file. -/
elab "solved_part " P:ident y:ident s:(ppSpace str)? ts:(ppSpace ident)* : command => liftCoreM do
  let P := (← getCurrNamespace) ++ P.getId
  let Y ← realizeGlobalConstNoOverload y
  let ys ← readLay Y
  let n := mkConst ``Nat
  let lu := mkApp (mkConst ``List [.zero]) (prodE polT n)
  let ln := mkApp (mkConst ``List [.zero]) (prodE n n)
  let mut T : Array (Array Expr) := #[#[], #[], #[], #[]]
  let ts ← ts.toList.mapM fun n => do textOf (← realizeGlobalConstNoOverload n)
  let es := entriesText ((s.elim [] fun s => [s.getString]) ++ ts)
  let first := ((es[0]?.bind (·[0]?)).bind (·[0]?)).elim 0 String.toNat!
  if first % 256 != 0 || 256 < es.size then throwErrorAt y "wrong numbers of the entries"
  for (e, k) in es.zipIdx do
    let #[a, f, w, v, u] := e | throwErrorAt y "entry {first + k}: there are {e.size} groups"
    if a[0]! != toString (first + k) then throwErrorAt y "the entry {first + k} is missing"
    let some L := w[0]? | throwErrorAt y "entry {first + k}: no factor"
    let m ← layTerm (mkConst Y) ys (a.extract 2 a.size)
    T := T.modify 0 (·.push (pairE polT n (polTerm (polyOf a[1]!)) m))
    T := T.modify 1 (·.push default)
    let fE ← formTerm f
    T := T.modify 1 (·.set! k fE)
    let wE ← multTerm (w.extract 1 w.size)
    T := T.modify 2 (·.push (pairE polT lu (polTerm (polyOf L)) wE))
    T := T.modify 3 (·.push (pairE ln ln (← factorTerm ":" v) (← factorTerm "=" u)))
  for ((x, t, e), k) in partTables.zipIdx do blockTerm (P ++ x) t e T[k]!
  addDef (P ++ `sizes) (mkApp (mkConst ``List [.zero]) n) (natsE [first, es.size])

/-- See the head of the file. -/
elab "solved_data " S:ident y:ident m:num W:num h:num "[" ps:ident,* "]" s:str : command =>
  liftCoreM do
  let S := (← getCurrNamespace) ++ S.getId
  let Y ← realizeGlobalConstNoOverload y
  let ps ← ps.getElems.mapM fun p => do
    let some x := (← realizeGlobalConst (mkIdentFrom p (p.getId ++ `sizes))).head? |
      throwErrorAt p "no part"
    return x.getPrefix
  let mut next := 0
  for p in ps do
    let [a, k] ← (← listOf (mkConst (p ++ `sizes))).mapM fun e => natOf e | throwError "no sizes"
    if a != next then throwErrorAt s "the part {p} begins with {a} and not with {next}"
    next := a + k
  if next != m.getNat then throwErrorAt m "there are {next} entries"
  let fs ← partTables.mapM fun (x, t, e) =>
    tableFun (S ++ x.appendAfter "Tab") t e (ps.map fun p => mkConst (p ++ x))
  let n := mkConst ``Nat
  let z := mkConst ``Int
  let bl ← (entriesText [s.getString]).mapM fun e => do
    let #[#[b, p, x]] := e | throwErrorAt s "wrong words for a block"
    return (b.toNat!, p.toNat!, x.toInt!)
  let tab (F : Name) (t x : Expr) (a : Array Expr) : CoreM Expr := do
    let bs ← (Array.range ((a.size + 255) / 256)).mapM fun k => do
      blockTerm (F ++ .mkSimple s!"b{k}") t x (a.extract (256 * k) (256 * k + 256))
      return mkConst (F ++ .mkSimple s!"b{k}")
    tableFun F t x bs
  let b ← tab (S ++ `bTab) n (natE m.getNat) (bl.map fun u => natE u.1)
  let c ← tab (S ++ `cTab) (prodE n z) (pairE n z (natE 0) (intTerm 0))
    (bl.map fun u => pairE n z (natE u.2.1) (intTerm u.2.2))
  -- the number of the block for each relation
  let a ← tab (S ++ `aTab) n (natE 0) ((Array.range m.getNat).map fun i =>
    natE ((bl.filter fun u => u.1 ≤ i).size - 1))
  addDef S (mkConst ``SolvedData) (mkAppN (mkConst ``SolvedData.mk) #[mkConst Y, natE m.getNat,
    fs[0]!, fs[1]!, fs[2]!, natE bl.size, b, c, a, natE W.getNat, natE h.getNat, fs[3]!])
  logInfo m!"{m.getNat} open labels, {bl.size} blocks"

/-- See the head of the file. -/
elab "solved_rows " Q:ident y:ident K:num s:str : command => liftCoreM do
  let Q := (← getCurrNamespace) ++ Q.getId
  let Y ← realizeGlobalConstNoOverload y
  let ys ← readLay Y
  let mut l : List Expr := []
  for e in entriesText [s.getString] do
    let #[a, u, r] := e | throwErrorAt s "a row has {e.size} groups"
    if a.size < 4 then throwErrorAt s "a row is too short"
    let i := a[0]!.toNat!
    let _ ← layTerm (mkConst Y) ys r
    l := (← defE (Q ++ .mkSimple s!"r{i}") (mkConst ``SRow) (mkAppN (mkConst ``SRow.mk)
      #[← formTerm (a.extract 4 a.size), polTerm (polyOf a[1]!), polTerm (polyOf a[2]!),
        ← multTerm u, natE (K.getNat + i), polTerm (polyOf a[3]!), ← formTerm r])) :: l
  addDef Q (mkApp (mkConst ``List [.zero]) (mkConst ``SRow)) (listE (mkConst ``SRow) l.reverse)
  logInfo m!"{l.length} rows"

end QED.FourLoop.LoopB.NumberB.Text.Solved

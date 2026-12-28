/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelNumber
public import QED.FourLoop.SetFour.TraceKernel
public meta import QED.FourLoop.SetFour.TraceKernel
public meta import QED.FourLoop.LoopB.Gen.Terms
public meta import Lean.Elab.Command

/-!
# The tables of a certificate by labels

The command

`label_tables nm (changes := ms) (moves := s) (text := x) (target := g)`
`  (functions := l) (cut := c)`

computes a certificate from its text and defines its tables. Nothing has to be trusted here: the
tables are the arguments of `LabelTests`, and the kernel tests each of its fields.

* `ms : List Chg` are the changes of the momenta, and `s : String` is the text of the table of the
  moves, as for `moveTab`;
* `x : List String` is the text of the certificate, see `Gen/Solve.lean`;
* `g` is the target, a constant with a list of families and packed lists of labels. Each member is
  one piece of the certificate;
* `l : List ℕ` are the labels of the functions. All of them belong to the first piece;
* `c` is the number of places in a part of the test of the labels.

It defines, with the prefix `nm`:

* `T`, `L`, `R`: the tables of the terms, of the templates and of the rows. Each of them has its
  parts `p0`, `p1`, ..., the block `d` for missing entries, the depth `dep`, the number `n` of the
  entries, and the number `parts` of the parts;
* `n`, `rows`, `nT`, `nR`, `nO`, `d`, `dS`, `X`: the number of the relations, of all rows, of the
  terms, of the templates of relations, of all templates, the depths of `R` and `L`, and the bound
  of the places;
* `s0`, `s1`, ...: the sums of the weights before each part of the rows; `Wt`: the whole sum;
* `g0`, `g`: the multipliers of the target and of the functions;
* `ls0`, `ls1`, ...: the parts of the test of the labels, with the bounds `B0`, `B1`, ... of the
  labels and the weights `W1`, `W2`, ...
-/

public meta section

namespace QED.FourLoop.LoopB.Gen

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE pairE prodE listE
open QED.FourLoop.LoopB.Families

/-- The coefficients of a polynomial in `d - 4`. -/
abbrev Poly := Array Int

/-- The parameters of the numbers in the test of the labels. -/
def theBox : QED.Algebra.RowCert.Box := ⟨416, 380, 1, 1, 14⟩

/-- A definition of a natural number. -/
def defNat (nm : Name) (k : String) (v : Nat) : CoreM Unit :=
  addDef (nm ++ .mkSimple k) natT (natE v)

/-! ### Tables -/

/-- The depth of a table with `n` entries. -/
def depth (n : Nat) : Nat := Id.run do
  let mut d := 0
  while 256 * 2 ^ d < n do d := d + 1
  return d

/-- The tree of depth `d` over `a`, from the member `i` on. -/
def treeE (ty nil : Expr) (a : Array Expr) : Nat → Nat → Expr
  | 0, i => if i ≥ a.size then nil else a[i]!
  | d + 1, i => if i ≥ a.size then nil else
    mkApp3 (mkConst ``BT.nd) ty (treeE ty nil a d i) (treeE ty nil a d (i + 2 ^ d))

/-- **A table** `nm` of depth `dep` with the entries `a` of the type `ty`, in parts of
`2 ^ kp` blocks. -/
def defTable (nm : Name) (ty dflt : Expr) (a : Array Expr) (dep kp : Nat) : CoreM Unit := do
  let nb := (a.size + 255) / 256
  let kp := min kp dep
  let used := (nb + 2 ^ kp - 1) / 2 ^ kp
  let tab := mkApp (mkConst ``BT) ty
  let nil := mkApp (mkConst ``BT.nil) ty
  let mut parts := #[]
  for p in [0:used] do
    let mut b := a.extract (p * 256 * 2 ^ kp) ((p + 1) * 256 * 2 ^ kp)
    let mut t := ty
    while b.size % 256 != 0 do b := b.push dflt
    for _ in [0:8] do
      let c := b
      let u := t
      b := (Array.range (c.size / 2)).map fun i =>
        mkApp3 (mkConst ``Pr.mk) u c[2 * i]! c[2 * i + 1]!
      t := mkApp (mkConst ``Pr) t
    let part := nm ++ .mkSimple s!"p{p}"
    addDef part tab (treeE ty nil (b.map fun x => mkApp2 (mkConst ``BT.lf) ty x) kp 0)
    parts := parts.push (mkConst part)
  addDef nm tab (treeE ty nil parts (dep - kp) 0)
  -- the block for missing entries
  let mut e := dflt
  let mut u := ty
  for _ in [0:8] do
    e := mkApp3 (mkConst ``Pr.mk) u e e
    u := mkApp (mkConst ``Pr) u
  addDef (nm ++ `d) u e
  defNat nm "dep" dep
  defNat nm "n" a.size
  defNat nm "parts" used

/-! ### The rows -/

/-- What is known after the rows of the relations. -/
structure RowData where
  /-- The rows as terms of Lean. -/
  rows : Array Expr
  /-- The weights of the rows. -/
  wts : Array Nat
  /-- The places: label, place (44 bits) and weight (40 bits) in one number. -/
  places : List Nat
  /-- The sums for the labels. -/
  res : Res
  /-- The largest number of bits of a coefficient. -/
  len : Nat

/-- A number for the lowest bits of the multipliers. The numbers of the kernel are found faster if
these bits are spread. -/
def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A multiplier in the form of the test, with the number `s` in the lowest bits. -/
def multE (x : Int) (s : Nat) : Expr :=
  let c := theBox.cfg
  natE ((((c.bias : Int) + x * 2 ^ 64).toNat + s % 2 ^ 24 &&& c.mask) + c.comp)

/-- A place in one number. -/
@[inline] def place (L row q w : Nat) : Nat :=
  (((L <<< 44 ||| (row + 1) * 2 ^ 20 + q) <<< 40) ||| w)

/-- **All rows of the relations**, with their multipliers. -/
def computeRows (T : Templates) (secs : Array Sec) (start : Res) : CoreM RowData := do
  let rowC := mkConst ``ByLabel.Row.mk
  let mut rE : Array Expr := Array.mkEmpty 1000000
  let mut ws : Array Nat := Array.mkEmpty 1000000
  let mut pl : List Nat := []
  let mut R := start
  let mut iv := {}
  let mut len := 0
  let mut seed := 4711
  for s in secs do
    let n := s.rows.size
    let mut tm : Array Sum := Array.mkEmpty n
    let mut eq : Array Nat := Array.mkEmpty n
    let mut hd : Array (Nat × Nat × Nat) := Array.mkEmpty n
    let mut j := rE.size
    for (c, κ, e, L) in s.rows do
      let i := if c < 20 then (s.fam - 3) * 20 + c
        else T.key[((c - 20) <<< 60) ||| (κ &&& T.mask[c - 20]!)]!
      let κ := if c < 20 then κ + s.fam * famU else κ
      let t := T.tpl[i]!
      let im := t.image κ
      let mut a : Sum := Array.mkEmpty t.t.size
      let mut q := t.q
      let mut wr := 0
      for x in t.t do
        let L := ((if x.im then im else κ) + x.s).toNat
        let c := x.coef κ
        if c != 0 then a := a.push (L, c)
        let w := x.weight κ
        if w > 0 then
          wr := wr + w
          pl := place L j q w :: pl
        q := q + 1
      tm := tm.push a
      ws := ws.push wr
      hd := hd.push (κ, i, im.toNat)
      j := j + 1
      eq := eq.push <| if e == 0 then 0 else if L != 0 then L else
        let x := t.t[e - 1]!
        ((if x.im then im else κ) + x.s).toNat
    match sector tm eq s.st R iv with
    | .error e => throwError e
    | .ok (y, R', iv') =>
      R := R'
      iv := iv'
      for ((κ, i, im), y) in hd.zip y do
        seed := next seed
        let (b, l) := box y
        len := max len l
        let K := natE (κ + i * offsetR)
        rE := rE.push (mkApp4 rowC (natE κ) K
          (if im == κ then K else natE (im + i * offsetR)) (multE b seed))
  return ⟨rE, ws, pl, R, len⟩

/-! ### The target and the functions -/

/-- A label of a combination, with its coefficient. -/
def blockE (L : Nat) (p : Poly) (o tag : Nat) : Expr :=
  let v (f : Int → Nat) : Nat := p.foldr (fun c r => r * 2 ^ 416 + f c) 0
  let q (f : Int → Nat) : Nat := p.foldl (fun r c => r + f c) 0
  let ng := fun x : Int => (-x).toNat
  mkAppN (mkConst ``ByLabel.Term.bk) #[shiftE L o, natE (v Int.toNat * 2 ^ 64 + tag),
    natE (q Int.toNat), natE (v ng * 2 ^ 64 + tag + 1), natE (q ng)]

/-- The weight of a label of a combination. -/
def blockW (p : Poly) : Nat := 1 + p.foldl (fun r c => r + c.natAbs) 0 / 4096

/-- The entries of a packed list: `n` numbers with a label of `b` bits and `s` coefficients of `w`
bits. This is `QED.Algebra.RowCert.unpack`. -/
def unpackList (U n b s w x : Nat) : Array (Nat × Poly) := Id.run do
  let mut x := x
  let mut o := Array.mkEmpty n
  for _ in [0:n] do
    let L := x % 2 ^ b + U
    x := x >>> b
    let mut p := #[]
    for _ in [0:s] do
      p := p.push ((x % 2 ^ w : Nat) - (2 ^ (w - 1) : Nat) : Int)
      x := x >>> w
    while p.size > 0 && p.back! == 0 do p := p.pop
    o := o.push (L, p)
  return o

/-- The value of a constant without arguments, and any other term unchanged. -/
def unfold (e : Expr) : CoreM Expr := do
  match e.consumeMData with
  | .const n _ => return ((← getEnv).find? n |>.bind (·.value?)).getD e
  | e => return e

/-- A numeral. -/
def natOf (e : Expr) : CoreM Nat := do
  let e := e.consumeMData
  match e.rawNatLit? <|> e.nat? with
  | some n => return n
  | none => throwError "no numeral: {e}"

/-- A packed list. -/
partial def readTab (U : Nat) (e : Expr) (o : Array (Nat × Poly)) :
    CoreM (Array (Nat × Poly)) := do
  let e ← unfold e
  let a := e.getAppArgs
  if a.size < 6 then return o
  let x ← a.mapM fun i => if i == a[5]! then pure 0 else natOf i
  readTab U a[5]! (o ++ unpackList U x[0]! x[1]! x[2]! x[3]! x[4]!)

/-- The pieces of the target. -/
partial def readTarget (e : Expr) (o : Array (Array (Nat × Poly))) :
    CoreM (Array (Array (Nat × Poly))) := do
  let e ← unfold e
  let a := e.getAppArgs
  if a.size < 3 then return o
  let g := a[1]!.getAppArgs
  readTarget a[2]! (o.push (← readTab ((← natOf g[2]!) * famU) g[3]! #[]))

/-! ### The test of the labels -/

/-- Is the integral of a label zero, by the test of the kernel? -/
def isZero (L : Nat) : Bool :=
  let m := (L + 4803839602528529) &&& 1080873293068142728
  (masks.getD (m >>> 56) []).any fun z => m &&& z == 0

/-- **The lists of labels**, with about `cut` places in each part. Returns the number of the
parts. -/
def defLabels (nm : Name) (places : List Nat) (R : Res) (X cut : Nat) : CoreM Nat := do
  let R20 := 2 ^ 20 * offsetR
  let ty := mkConst ``Labs
  let listTy := mkApp (mkConst ``List [.zero]) ty
  -- the places in the order of the labels, and for each label in their own order
  let mut l := List.mergeSort places Nat.ble
  let mut pc := 0
  let mut c : Array Expr := #[]
  let mut nd : Array Expr := #[]
  let mut np := 0
  let mut w := 0
  defNat nm "B0" (R20 + l.headD 0 >>> 84 - 1)
  while !l.isEmpty do
    let L := l.head! >>> 84
    let mut p := (l.head! >>> 40) &&& (2 ^ 44 - 1)
    let mut a := 0
    let mut n := 0
    let mut go := true
    while go do
      let x := l.head!
      l := l.tail!
      w := w + (x &&& (2 ^ 40 - 1))
      n := n + 1
      let y := l.headD 0
      if y >>> 84 == L then
        let p' := (y >>> 40) &&& (2 ^ 44 - 1)
        a := a <<< 44 ||| (p' - p - 1)
        p := p'
      else
        a := a <<< 44 ||| (X - p - 1)
        go := false
    let zr := (R.getD L 0) % PN != 0
    if zr && !isZero L then throwError "the terms of the label {L} do not cancel"
    nd := nd.push (mkApp3 (mkConst (if zr then ``Labs.zer else ``Labs.cons)) (natE (L + R20))
      (natE n) (natE a))
    np := np + n
    let fin := np ≥ cut || l.isEmpty
    if nd.size == 64 || fin then
      let cn := nm ++ .mkSimple s!"c{pc}_{c.size}"
      addDef cn ty (nd.foldr (fun f r => mkApp f r) (mkConst ``Labs.nil))
      c := c.push (mkConst cn)
      nd := #[]
    if fin then
      addDef (nm ++ .mkSimple s!"ls{pc}") listTy (listE ty c.toList)
      pc := pc + 1
      defNat nm s!"B{pc}" (L + R20)
      defNat nm s!"W{pc}" w
      c := #[]
      np := 0
      w := 0
  return pc

/-! ### The command -/

/-- **All tables of a certificate.** -/
def defCertificate (nm : Name) (ms : List Chg) (moves : String) (text : Array String)
    (goal : Array (Array (Nat × Poly))) (funs : Array (Array (Nat × Poly))) (cut : Nat) :
    CoreM String := do
  let (g, secs) := readText text
  if g.size != funs.size + 1 then throwError "the text has {g.size - 1} functions"
  let T := (Templates.addParts {}).addMoves ms.toArray moves
  let nR := T.tpl.size
  -- the target and the functions
  let mut start : Res := {}
  for s in goal do
    for (L, p) in s do start := addRes start L (red (ofPoly p * g[0]!))
  for (s, j) in funs.zipIdx do
    for (L, p) in s do start := addRes start L (red (ofPoly p * g[j + 1]!))
  let D ← computeRows T secs start
  if D.len > theBox.H - 1 then throwError "a coefficient has {D.len} bits"
  -- the blocks
  let n := D.rows.size
  let m := goal.size
  let l := funs.size
  let nN := n + m * (l + 1)
  let gn := g.map fun x => (box x).1
  let mut rE := D.rows
  let mut ws := D.wts
  let mut pl := D.places
  let mut tE := T.terms
  let mut sE := T.srcs
  let mut seed := 4711 + n
  for i in [0:m] do
    for j in [0:l + 1] do
      let s := if j == 0 then goal[i]! else if i == 0 then funs[j - 1]! else #[]
      let o := nR + i * (l + 1) + j
      let q := tE.size
      let mut w := 0
      for ((L, p), u) in s.zipIdx do
        seed := next seed
        tE := tE.push (blockE L p o (seed / 2))
        w := w + blockW p
        pl := place L rE.size (q + u) (blockW p) :: pl
      sE := sE.push (mkApp4 (mkConst ``Src.bk) (natE (i * (l + 1) + j)) (natE q) (natE s.size)
        (natE w))
      ws := ws.push w
      seed := next seed
      let K := natE (o * offsetR)
      rE := rE.push (mkApp4 (mkConst ``ByLabel.Row.mk) (natE 0) K K (multE gn[j]! seed))
  -- the tables
  let z := natE 0
  let d := depth nN
  let dS := depth sE.size
  defTable (nm ++ `T) (mkConst ``ByLabel.Term) (mkConst ``ByLabel.Term.none) tE 12 5
  defTable (nm ++ `L) (mkConst ``Src) (mkConst ``Src.nil) sE dS 5
  defTable (nm ++ `R) (mkConst ``ByLabel.Row) (mkApp4 (mkConst ``ByLabel.Row.mk) z z z z) rE d 7
  let mut acc := 0
  let mut p := 0
  defNat nm "s0" 0
  for i in [0:nN] do
    acc := acc + ws[i]!
    if (i + 1) % 32768 == 0 || i + 1 == nN then
      p := p + 1
      defNat nm s!"s{p}" acc
  let X := (nN + 1) * 2 ^ 20
  let c := theBox.cfg
  for (k, v) in [("nT", tE.size), ("nR", nR), ("nO", sE.size), ("n", n), ("rows", nN), ("d", d),
      ("dS", dS), ("Wt", acc), ("X", X), ("g0", ((c.bias : Int) + gn[0]! * 2 ^ 64).toNat)] do
    defNat nm k v
  addDef (nm ++ `g) (mkApp (mkConst ``List [.zero]) natT) (listE natT
    ((gn.extract 1 gn.size).toList.map fun x => natE ((c.bias : Int) + x * 2 ^ 64).toNat))
  let pc ← defLabels nm pl D.res X cut
  return s!"rows {nN}, terms {tE.size}, templates {sE.size}, parts of the rows {p}, parts of " ++
    s!"the labels {pc}, longest coefficient {D.len} bits"

/-- The command `label_tables`, see the text at the top of the file. -/
syntax (name := labelTables) "label_tables " ident " (" &"changes" " := " term ")"
  " (" &"moves" " := " term ")" " (" &"text" " := " term ")" " (" &"target" " := " ident ")"
  " (" &"functions" " := " term ")" " (" &"cut" " := " num ")" : command

/-- The elaborator of `label_tables`. -/
@[command_elab labelTables] unsafe def elabLabelTables : CommandElab := fun s => do
  let nm := (← getCurrNamespace) ++ s[1].getId
  let list (e : Expr) := mkApp (mkConst ``List [.zero]) e
  let (ms, mv, tx, fs) ← liftTermElabM do
    let ms ← evalAs (List Chg) (list (mkConst ``Chg)) s[5]
    let mv ← evalAs String (mkConst ``String) s[10]
    let tx ← evalAs (List String) (list (mkConst ``String)) s[15]
    let fs ← evalAs (List Nat) (list natT) s[25]
    return (ms, mv, tx, fs)
  let g ← liftCoreM do readTarget (mkConst (← realizeGlobalConstNoOverload s[20])) #[]
  let msg ← liftCoreM <| defCertificate nm ms mv tx.toArray g
    (fs.toArray.map fun L => #[(L, #[1])]) s[30].toNat
  logInfo msg

end QED.FourLoop.LoopB.Gen

end

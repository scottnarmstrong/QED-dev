/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelNumber
public meta import QED.FourLoop.LoopB.Gen.Tables

/-!
# The tables of a large certificate in several files

The command `label_tables` of `Gen/Tables.lean` defines all tables of a certificate in one file. For
a certificate with some millions of rows this file is too large. The three commands of this file
define the same constants in several files. Nothing has to be trusted here, as for `label_tables`:
the kernel tests the tables.

`label_solution nm (families := F) (width := w) (changes := ms) (moves := s) (text := x)`
`  (target := g) (functions := l) (cut := c)`

computes the multipliers once. The arguments are those of `label_tables`; in addition `F` are the
families which have relations by parts in the text, and `w` is a number of bits such that all
coefficients of the multipliers are smaller than `2 ^ (w - 1)`. The command defines all constants of
`label_tables` except the table `R` of the rows. It also defines `nm.store.p0`, `nm.store.p1`, ...:
these lists of numbers have the data of the rows, `2 ^ 15` rows in each list. No theorem is about
them.

`label_rows nm p q`

defines the parts `nm.R.p p`, ..., `nm.R.p (q - 1)` of the table of the rows from the stored data.
Different files can do this for different parts.

`label_join nm`

defines the table `nm.R` from its parts, which are imported.

A stored number has the data of 256 rows, the first row in the lowest bits. The data of a row are,
from the lowest bit on: 24 bits which are copied to the lowest bits of its multiplier, so that the
kernel finds the numbers faster; the number of the template (20 bits); the label of the image
(64 bits); the seed (64 bits); and the 14 coefficients of the multiplier with `w` bits each, where
`2 ^ (w - 1)` is added to each coefficient.
-/

public meta section

namespace QED.FourLoop.LoopB.Gen

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE pairE prodE listE
open QED.FourLoop.LoopB.Families

/-! ### The templates of the relations by parts -/

/-- The templates of the relations by parts of the families in `F`, 20 for each family. -/
def Templates.addPartsOf (T : Templates) (F : List Nat) : Templates := Id.run do
  let mut T := T
  for k in F do
    for o in [0:20] do
      let l := (tplOf (Fin.ofNat 8 k) false o).2.2.toArray.map ofParts
      let i := T.tpl.size
      let q := T.terms.size
      -- the weight of the row: a constant and a sum over the digits
      let mut c := 0
      let mut w : Array (Nat × Int) := (Array.range 14).map fun j => (4 * j, 0)
      for t in l do
        if t.kind == .dp || t.kind == .dn then
          w := w.modify (t.b / 4) fun u => (u.1, u.2 + 1)
        else c := c + 1
      T := { T with
        tpl := T.tpl.push ⟨l.map RawTerm.fast, none, q⟩
        terms := T.terms ++ l.map (·.expr i)
        srcs := T.srcs.push (mkAppN (mkConst ``Src.ip)
          #[natE (8 * o + k), natE q, natE l.size, natE c, digsE w]) }
  return T

/-! ### The numbers of the store -/

/-- The powers of `P` which are used by `split`: `P ^ 7`, `P ^ 4`, `P ^ 3`, `P ^ 2`. -/
def powP : Nat × Nat × Nat × Nat := (Pn ^ 7, Pn ^ 4, Pn ^ 3, Pn ^ 2)

/-- The number with `2 ^ 416` in place of `P`, for `x < P ^ 14`. -/
def split (x : Nat) : Nat :=
  let two (x : Nat) : Nat := x % Pn ||| (x / Pn) <<< 416
  let three (x : Nat) : Nat := two (x % powP.2.2.2) ||| (x / powP.2.2.2) <<< 832
  let four (x : Nat) : Nat := two (x % powP.2.2.2) ||| two (x / powP.2.2.2) <<< 832
  let seven (x : Nat) : Nat := four (x % powP.2.1) ||| three (x / powP.2.1) <<< 1664
  seven (x % powP.1) ||| seven (x / powP.1) <<< 2912

/-- From 14 places with `v` bits to 14 places with `w` bits. The entries must fit. -/
def respace (v w x : Nat) : Nat :=
  let low (k x : Nat) : Nat := x % 2 ^ (k * v)
  let two (x : Nat) : Nat := low 1 x ||| (x >>> v) <<< w
  let three (x : Nat) : Nat := two (low 2 x) ||| (x >>> (2 * v)) <<< (2 * w)
  let four (x : Nat) : Nat := two (low 2 x) ||| two (x >>> (2 * v)) <<< (2 * w)
  let seven (x : Nat) : Nat := four (low 4 x) ||| three (x >>> (4 * v)) <<< (4 * w)
  seven (low 7 x) ||| seven (x >>> (7 * v)) <<< (7 * w)

/-- The number `h` in each of the 14 places, for the base `b`. -/
def rep14 (b h : Nat) : Nat := (List.range 14).foldl (fun r _ => r * b + h) 0

/-- What is needed to store a multiplier with `w` bits for each coefficient. -/
structure Packing where
  /-- The number of bits of a coefficient. -/
  w : Nat
  /-- `2 ^ (w - 1)` in each place, for the base `P`. -/
  half : Int
  /-- The bits from `w` on in each place, for the base `2 ^ 416`. -/
  high : Nat

/-- The numbers for the width `w`. -/
def Packing.of (w : Nat) : Packing where
  w := w
  half := rep14 Pn (2 ^ (w - 1))
  high := rep14 (2 ^ 416) (2 ^ 416 - 2 ^ w)

/-- A multiplier with `w` bits for each coefficient, or `none` if a coefficient is too large. -/
def Packing.pack (K : Packing) (x : Int) : Option Nat :=
  let y := split ((x + K.half) % PN).toNat
  if y &&& K.high == 0 then some (respace 416 K.w y) else none

/-- The number of the bits before the multiplier in the data of a row. -/
def headBits : Nat := 172

/-- The data of a row: the packed multiplier `y`, the seed, the label of the image, the template,
and the number for the lowest bits. -/
def record (y κ im i s : Nat) : Nat :=
  (((y <<< 64 ||| κ) <<< 64 ||| im) <<< 20 ||| i) <<< 24 ||| s % 2 ^ 24

/-- Some numbers with `b` bits each in one number, the first one in the lowest bits. -/
def concat (b : Nat) (a : Array Nat) : Nat := Id.run do
  let mut a := a
  let mut b := b
  while a.size > 1 do
    if a.size % 2 == 1 then a := a.push 0
    let c := a
    let k := b
    a := (Array.range (c.size / 2)).map fun i => c[2 * i]! ||| c[2 * i + 1]! <<< k
    b := 2 * b
  return a[0]?.getD 0

/-! ### Elimination

The labels are numbered in the order in which they occur. `R` has for the number of each label the
sum of the contributions so far. -/

/-- The terms of the rows of a sector, one row after the other: the number of the label and the
coefficient. The terms of the row `i` start at the place `start[i]`. -/
structure Terms where
  /-- The first terms of the rows, and the number of all terms. -/
  start : Array Nat
  /-- The numbers of the labels. -/
  lab : Array Nat
  /-- The coefficients. -/
  coef : Array Int

/-- The contributions of a row with the multiplier `z`; its terms are those from `i` to `e`. -/
partial def addAll (l : Array Nat) (c : Array Int) (z : Int) (i e : Nat) (R : Array Int) :
    Array Int :=
  if i ≥ e then R else
    let u := l[i]!
    let v := R[u]!
    addAll l c z (i + 1) e (R.set! u (v + c[i]! * z))

/-- The same without the labels whose equations belong to this sector, those with `pos > b`. -/
partial def addOpen (l : Array Nat) (c : Array Int) (pos : Array Nat) (b : Nat) (z : Int)
    (i e : Nat) (R : Array Int) : Array Int :=
  if i ≥ e then R else
    let u := l[i]!
    if pos[u]! > b then addOpen l c pos b z (i + 1) e R else
      let v := R[u]!
      addOpen l c pos b z (i + 1) e (R.set! u (v + c[i]! * z))

/-- The terms of the row `i` in the equations of this sector. -/
partial def addCols (l : Array Nat) (c : Array Int) (pos : Array Nat) (b i : Nat) (j e : Nat)
    (col : Array Sum) : Array Sum :=
  if j ≥ e then col else
    let p := pos[l[j]!]!
    if p > b then
      addCols l c pos b i (j + 1) e <| col.modify (p - b - 1) fun g =>
        if g.size > 0 && g[g.size - 1]!.1 == i then
          g.modify (g.size - 1) fun (i, d) => (i, d + c[j]!)
        else g.push (i, c[j]!)
    else addCols l c pos b i (j + 1) e col

/-- **The multipliers of one sector.** The row `i` has the equation of the label `eq[i] - 1`; if
`eq[i] = 0`, its multiplier is the next one of `st`. The equation of a row can have the unknowns of
earlier rows. The table `pos` has for a label the number `b + i + 1` if its equation belongs to the
row `i`, and at most `b` if it has no equation in this sector. The function returns the multipliers,
the new contributions, the table `pos`, and the inverses which are known, because many pivots occur
several times. -/
def solveSector (tm : Terms) (eq : Array Nat) (st : Array Int) (b : Nat) (R : Array Int)
    (pos : Array Nat) (iv : Std.HashMap Int Int) :
    Except String (Array Int × Array Int × Array Nat × Std.HashMap Int Int) := do
  let ⟨tS, tL, tC⟩ := tm
  let n := eq.size
  let mut R := R
  let mut pos := pos
  let mut iv := iv
  let mut k := 0
  let mut y : Array Int := Array.replicate n 0
  -- the stored multipliers
  for i in [0:n] do
    let x := eq[i]!
    if x == 0 then
      let z := st[k]!
      k := k + 1
      y := y.set! i z
      R := addAll tL tC z tS[i]! tS[i + 1]! R
    else pos := pos.set! (x - 1) (b + i + 1)
  -- the equations
  let mut col : Array Sum := Array.replicate n #[]
  for i in [0:n] do
    if eq[i]! != 0 then col := addCols tL tC pos b i tS[i]! tS[i + 1]! col
  -- each unknown as a sum of later ones
  let mut sol : Array (Int × Sum) := Array.replicate n (0, #[])
  for i in [0:n] do
    let x := eq[i]!
    if x != 0 then
      let mut g := col[i]!
      let mut j := 0
      let mut r := R[x - 1]!
      R := R.set! (x - 1) 0
      col := col.set! i #[]
      while j < g.size && g[j]!.1 < i do
        let (s, c) := g[j]!
        let (r', a) := sol[s]!
        r := r + c * r'
        if a.isEmpty then j := j + 1 else
          g := merge c a g (j + 1)
          j := 0
      if j ≥ g.size || g[j]!.1 != i then throw s!"the equation of the row {b + i} has no pivot"
      let c := g[j]!.2
      let w ← match iv[c]? with
        | some w => pure w
        | none =>
          if c % P == 0 then throw s!"the pivot of the row {b + i} is divisible by d - 4"
          let w := -(inv c)
          iv := iv.insert c w
          pure w
      sol := sol.set! i (red (r * w), (g.extract (j + 1) g.size).map fun (s, v) =>
        (s, (v * w) % PN))
  -- the values, from the last row to the first
  for q in [0:n] do
    let i := n - 1 - q
    if eq[i]! != 0 then
      let (r, a) := sol[i]!
      let z := if a.isEmpty then r else red (a.foldl (fun z (s, v) => z + v * y[s]!) r)
      y := y.set! i z
      if z != 0 then R := addOpen tL tC pos b z tS[i]! tS[i + 1]! R
  return (y, R, pos, iv)

/-! ### The labels and their places -/

/-- What is known about the labels and the terms of a sector. The instances are arguments so that
the functions of the hash table are used in their compiled form; this saves time. -/
structure LabData (b : BEq Nat) (h : Hashable Nat) where
  /-- The numbers of the labels. -/
  num : @Std.HashMap Nat Nat b h
  /-- The labels. -/
  lab : Array Nat := #[]
  /-- The places of each label with 44 bits each, the last one in the lowest bits. -/
  places : Array Nat := #[]
  /-- The sum of the weights of the places, less one for each place. -/
  extra : Array Nat := #[]
  /-- The numbers of the labels of the terms. -/
  tl : Array Nat := #[]
  /-- The coefficients of the terms. -/
  tc : Array Int := #[]

section

variable {b : BEq Nat} {h : Hashable Nat}

instance : Inhabited (LabData b h) := ⟨{ num := @Std.HashMap.emptyWithCapacity Nat Nat b h 8 }⟩

/-- The number of a label, and the table with this label. -/
def LabData.numOf (D : LabData b h) (L : Nat) : Nat × LabData b h :=
  match D.num[L]? with
  | some u => (u, D)
  | none =>
    let ⟨num, lab, pl, ex, tl, tc⟩ := D
    let u := lab.size
    (u, ⟨num.insert L u, lab.push L, pl.push 0, ex.push 0, tl, tc⟩)

/-- One more place `p` with the weight `w > 0` for the label with the number `u`. -/
def LabData.add (D : LabData b h) (u p w : Nat) : LabData b h :=
  let ⟨num, lab, pl, ex, tl, tc⟩ := D
  ⟨num, lab, pl.modify u (· <<< 44 ||| p), ex.modify u (· + (w - 1)), tl, tc⟩

/-- The terms of a row from the term `k` on. The seed is `κ`, the label of the image is `im`, and
`p` is the place of the term `k`. The second result is `wr` plus the weights of the terms. -/
partial def rowTerms (t : Array FastTerm) (κ : Nat) (im : Int) (k p wr : Nat)
    (num : @Std.HashMap Nat Nat b h) (lab pl ex tl : Array Nat) (tc : Array Int) :
    LabData b h × Nat :=
  if k ≥ t.size then (⟨num, lab, pl, ex, tl, tc⟩, wr) else
    let x := t[k]!
    let c := x.coef κ
    let w := x.weight κ
    if w == 0 && c == 0 then rowTerms t κ im (k + 1) (p + 1) wr num lab pl ex tl tc else
      let L := ((if x.im then im else κ) + x.s).toNat
      match num[L]? with
      | none => rowTerms t κ im k p wr (num.insert L lab.size) (lab.push L) (pl.push 0) (ex.push 0)
          tl tc
      | some u =>
        let pl := if w == 0 then pl else pl.modify u (· <<< 44 ||| p)
        let ex := if w ≤ 1 then ex else ex.modify u (· + (w - 1))
        if c == 0 then rowTerms t κ im (k + 1) (p + 1) (wr + w) num lab pl ex tl tc else
          rowTerms t κ im (k + 1) (p + 1) (wr + w) num lab pl ex (tl.push u) (tc.push c)

end

/-- **The lists of labels**, with about `cut` places in each part. Returns the number of the
parts. -/
def defLabelLists (nm : Name) (lab places extra : Array Nat) (R : Array Int) (X cut : Nat) :
    CoreM Nat := do
  let R20 := 2 ^ 20 * offsetR
  let ty := mkConst ``Labs
  let listTy := mkApp (mkConst ``List [.zero]) ty
  -- the labels in their order, with their numbers
  let l := (List.mergeSort (lab.mapIdx fun u L => L <<< 32 ||| u).toList Nat.ble).toArray.filter
    fun x => places[x % 2 ^ 32]! > 0
  let mut pc := 0
  let mut c : Array Expr := #[]
  let mut nd : Array Expr := #[]
  let mut np := 0
  let mut w := 0
  defNat nm "B0" (R20 + (l[0]?.getD 0) >>> 32 - 1)
  for i in [0:l.size] do
    let L := l[i]! >>> 32
    let u := l[i]! % 2 ^ 32
    -- the distances of the places, all at once
    let p := places[u]!
    let n := p.log2 / 44 + 1
    let B := 2 ^ (44 * n)
    let a := (p <<< 44 ||| X) - (p >>> (44 * (n - 1))) * B - p - (B - 1) / (2 ^ 44 - 1)
    w := w + n + extra[u]!
    let zr := R[u]! % PN != 0
    if zr && !isZero L then throwError "the terms of the label {L} do not cancel"
    nd := nd.push (mkApp3 (mkConst (if zr then ``Labs.zer else ``Labs.cons)) (natE (L + R20))
      (natE n) (natE a))
    np := np + n
    let fin := np ≥ cut || i + 1 == l.size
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

/-! ### The solution -/

/-- The number of the rows in a part of the table of the rows. -/
def partRows : Nat := 2 ^ 15

/-- The data of the rows so far. -/
structure Store where
  /-- The records of the last block, which is not complete. -/
  last : Array Nat := #[]
  /-- The complete blocks of the last part. -/
  blocks : Array Nat := #[]
  /-- The number of the complete parts. -/
  parts : Nat := 0
  /-- The number of the rows. -/
  size : Nat := 0
  /-- The sum of the weights of the rows. -/
  wt : Nat := 0

/-- The end of a part. -/
def Store.endPart (nm : Name) (bits : Nat) (S : Store) : CoreM Store := do
  let ⟨r, b, p, n, w⟩ := S
  let b := if r.isEmpty then b else b.push (concat bits r)
  if b.isEmpty then return ⟨#[], #[], p, n, w⟩
  addDef (nm ++ `store ++ .mkSimple s!"p{p}") (mkApp (mkConst ``List [.zero]) natT)
    (listE natT (b.toList.map natE))
  defNat nm s!"s{p + 1}" w
  return ⟨#[], #[], p + 1, n, w⟩

/-- One more row with the data `x` and the weight `w`. -/
def Store.push (nm : Name) (bits : Nat) (S : Store) (x w : Nat) : CoreM Store := do
  let ⟨r, b, p, n, wt⟩ := S
  let r := r.push x
  let S := if r.size == 256 then ⟨#[], b.push (concat bits r), p, n + 1, wt + w⟩
    else ⟨r, b, p, n + 1, wt + w⟩
  if (n + 1) % partRows == 0 then S.endPart nm bits else return S

/-- **The solution**: all constants of a certificate except the table of the rows, and the store.
-/
def defSolution (b : BEq Nat) (h : Hashable Nat) (nm : Name) (F : List Nat) (width : Nat)
    (ms : List Chg) (moves : String) (text : Array String) (goal funs : Array (Array (Nat × Poly)))
    (cut : Nat) : CoreM String := do
  if width == 0 || width ≥ theBox.H then throwError "the width must be less than {theBox.H}"
  let (g, secs) := readText text
  if g.size != funs.size + 1 then throwError "the text has {g.size - 1} functions"
  if let some s := secs.find? fun s => !F.contains s.fam && s.codes.any (· < 20) then
    throwError "the text has relations by parts of the family {s.fam}"
  let T := (Templates.addPartsOf {} F).addMoves ms.toArray moves
  let nR := T.tpl.size
  let K := Packing.of width
  let bits := headBits + 14 * width
  let pack (x : Int) : CoreM Nat := match K.pack x with
    | some y => return y
    | none => throwError "a coefficient of a multiplier has more than {width - 1} bits"
  -- the target and the functions
  let mut D : LabData b h := { num := @Std.HashMap.emptyWithCapacity Nat Nat b h 1000000 }
  let mut R : Array Int := #[]
  for (s, y) in goal.toList.map (·, g[0]!) ++ (funs.zip (g.extract 1 g.size)).toList do
    for (L, p) in s do
      let (u, D') := D.numOf L
      D := D'
      if u == R.size then R := R.push 0
      R := R.modify u (· + red (ofPoly p * y))
  -- the rows of the relations
  let mut S : Store := {}
  let mut pos : Array Nat := Array.replicate R.size 0
  let mut iv := {}
  let mut seed := 4711
  defNat nm "s0" 0
  for s in secs do
    let base := S.size
    let fam := F.idxOf s.fam * 20
    let mut tS : Array Nat := (Array.mkEmpty (s.rows.size + 1)).push 0
    let mut eq : Array Nat := Array.mkEmpty s.rows.size
    let mut hd : Array (Nat × Nat × Nat × Nat) := Array.mkEmpty s.rows.size
    let mut j := base
    for (c, κ, e, L) in s.rows do
      let i := if c < 20 then fam + c
        else T.key[((c - 20) <<< 60) ||| (κ &&& T.mask[c - 20]!)]!
      let κ := if c < 20 then κ + s.fam * famU else κ
      let t := T.tpl[i]!
      let im := t.image κ
      let ⟨num, lab, pl, ex, tl, tc⟩ := D
      let (D', w) := rowTerms t.t κ im 0 ((j + 1) * 2 ^ 20 + t.q) 0 num lab pl ex tl tc
      D := D'
      tS := tS.push D.tl.size
      hd := hd.push (κ, i, im.toNat, w)
      j := j + 1
      if e == 0 then eq := eq.push 0 else
        let L := if L != 0 then L else
          let x := t.t[e - 1]!
          ((if x.im then im else κ) + x.s).toNat
        let (u, D') := D.numOf L
        D := D'
        eq := eq.push (u + 1)
    let ⟨num, lab, pl, ex, tl, tc⟩ := D
    D := ⟨num, lab, pl, ex, #[], #[]⟩
    let m := D.lab.size - R.size
    R := R ++ Array.replicate m 0
    pos := pos ++ Array.replicate m 0
    match solveSector ⟨tS, tl, tc⟩ eq s.st base R pos iv with
    | .error e => throwError e
    | .ok (y, R', pos', iv') =>
      R := R'
      pos := pos'
      iv := iv'
      for ((κ, i, im, w), y) in hd.zip y do
        seed := next seed
        S ← S.push nm bits (record (← pack y) κ im i seed) w
  -- the blocks
  let n := S.size
  let m := goal.size
  let l := funs.size
  let nN := n + m * (l + 1)
  let gn := g.map fun x => (box x).1
  let gp ← g.mapM pack
  let mut tE := T.terms
  let mut sE := T.srcs
  seed := 4711 + n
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
        let (v, D') := D.numOf L
        D := D'.add v ((S.size + 1) * 2 ^ 20 + q + u) (blockW p)
      sE := sE.push (mkApp4 (mkConst ``Src.bk) (natE (i * (l + 1) + j)) (natE q) (natE s.size)
        (natE w))
      seed := next seed
      S ← S.push nm bits (record gp[j]! 0 0 o seed) w
  S ← S.endPart nm bits
  -- the tables
  let dS := depth sE.size
  defTable (nm ++ `T) (mkConst ``ByLabel.Term) (mkConst ``ByLabel.Term.none) tE 12 5
  defTable (nm ++ `L) (mkConst ``Src) (mkConst ``Src.nil) sE dS 5
  let X := (nN + 1) * 2 ^ 20
  let c := theBox.cfg
  for (k, v) in [("nT", tE.size), ("nR", nR), ("nO", sE.size), ("n", n), ("rows", nN),
      ("d", depth nN), ("dS", dS), ("Wt", S.wt), ("X", X),
      ("g0", ((c.bias : Int) + gn[0]! * 2 ^ 64).toNat), ("width", width)] do
    defNat nm k v
  addDef (nm ++ `g) (mkApp (mkConst ``List [.zero]) natT) (listE natT
    ((gn.extract 1 gn.size).toList.map fun x => natE ((c.bias : Int) + x * 2 ^ 64).toNat))
  let pc ← defLabelLists nm D.lab D.places D.extra R X cut
  return s!"rows {nN}, terms {tE.size}, templates {sE.size}, parts of the rows {S.parts}, " ++
    s!"parts of the labels {pc}, labels {D.lab.size}, pivots {iv.size}"

/-! ### The rows -/

/-- The value of a definition with a numeral. -/
def natConst (nm : Name) (k : String) : CoreM Nat := do
  let e := mkConst (nm ++ .mkSimple k)
  natOf (← unfold e)

/-- The members of a list of numerals. -/
partial def natList (e : Expr) (o : Array Nat) : CoreM (Array Nat) := do
  if e.isAppOfArity ``List.cons 3 then natList e.appArg! (o.push (← natOf e.appFn!.appArg!))
  else return o

/-- The type of the rows and the row for missing entries. -/
def rowTy : Expr × Expr :=
  (mkConst ``ByLabel.Row, mkApp4 (mkConst ``ByLabel.Row.mk) (natE 0) (natE 0) (natE 0) (natE 0))

/-- **The part `p` of the table of the rows**, from the store. -/
def defRowPart (nm : Name) (p : Nat) : CoreM Unit := do
  let w ← natConst nm "width"
  let N ← natConst nm "rows"
  let some v := (← getEnv).find? (nm ++ `store ++ .mkSimple s!"p{p}") |>.bind (·.value?)
    | throwError "there is no part {p}"
  let l ← natList v #[]
  let bits := headBits + 14 * w
  let c := theBox.cfg
  let start : Int := (c.bias : Int) - (rep14 (2 ^ 416) (2 ^ (w - 1)) * 2 ^ 64 : Nat)
  let (ty, dflt) := rowTy
  let row := mkConst ``ByLabel.Row.mk
  let mut b : Array Expr := Array.mkEmpty l.size
  for (x, k) in l.zipIdx do
    let mut a : Array Expr := Array.mkEmpty 256
    for i in [0:min 256 (N - (p * partRows + 256 * k))] do
      let r := (x >>> (i * bits)) % 2 ^ bits
      let s := r % 2 ^ 24
      let t := (r >>> 24) % 2 ^ 20 * offsetR
      let im := (r >>> 44) % 2 ^ 64
      let κ := (r >>> 108) % 2 ^ 64
      let y := respace w 416 (r >>> headBits)
      let K := natE (κ + t)
      a := a.push (mkApp4 row (natE κ) K (if im == κ then K else natE (im + t))
        (natE (((start + (y <<< 64 : Nat)).toNat + s &&& c.mask) + c.comp)))
    while a.size < 256 do a := a.push dflt
    let mut t := ty
    for _ in [0:8] do
      let e := a
      let u := t
      a := (Array.range (e.size / 2)).map fun i =>
        mkApp3 (mkConst ``Pr.mk) u e[2 * i]! e[2 * i + 1]!
      t := mkApp (mkConst ``Pr) t
    b := b.push (mkApp2 (mkConst ``BT.lf) ty a[0]!)
  let nil := mkApp (mkConst ``BT.nil) ty
  addDef (nm ++ `R ++ .mkSimple s!"p{p}") (mkApp (mkConst ``BT) ty)
    (treeE ty nil b (min 7 (← natConst nm "d")) 0)

/-- **The table of the rows** from its parts, which must be defined already. -/
def defJoin (nm : Name) : CoreM Unit := do
  let N ← natConst nm "rows"
  let d ← natConst nm "d"
  let kp := min 7 d
  let used := (N + partRows - 1) / partRows
  let nm := nm ++ `R
  let (ty, dflt) := rowTy
  let parts := (Array.range used).map fun p => nm ++ .mkSimple s!"p{p}"
  for q in parts do
    unless (← getEnv).contains q do throwError "the part {q} of the rows is missing"
  addDef nm (mkApp (mkConst ``BT) ty)
    (treeE ty (mkApp (mkConst ``BT.nil) ty) (parts.map (mkConst ·)) (d - kp) 0)
  let mut e := dflt
  let mut u := ty
  for _ in [0:8] do
    e := mkApp3 (mkConst ``Pr.mk) u e e
    u := mkApp (mkConst ``Pr) u
  addDef (nm ++ `d) u e
  defNat nm "dep" d
  defNat nm "n" N
  defNat nm "parts" used

/-! ### The commands -/

/-- The command `label_solution`, see the text at the top of the file. -/
syntax (name := labelSolution) "label_solution " ident " (" &"families" " := " num,+ ")"
  " (" &"width" " := " num ")" " (" &"changes" " := " term ")" " (" &"moves" " := " term ")"
  " (" &"text" " := " term ")" " (" &"target" " := " ident ")" " (" &"functions" " := " term ")"
  " (" &"cut" " := " num ")" : command

/-- The elaborator of `label_solution`. -/
@[command_elab labelSolution] unsafe def elabLabelSolution : CommandElab := fun s => do
  let nm := (← getCurrNamespace) ++ s[1].getId
  let list (e : Expr) := mkApp (mkConst ``List [.zero]) e
  let (ms, mv, tx, fs) ← liftTermElabM do
    let ms ← evalAs (List Chg) (list (mkConst ``Chg)) s[15]
    let mv ← evalAs String (mkConst ``String) s[20]
    let tx ← evalAs (List String) (list (mkConst ``String)) s[25]
    let fs ← evalAs (List Nat) (list natT) s[35]
    return (ms, mv, tx, fs)
  let g ← liftCoreM do readTarget (mkConst (← realizeGlobalConstNoOverload s[30])) #[]
  let msg ← liftCoreM <| defSolution inferInstance inferInstance nm
    (s[5].getSepArgs.toList.map (·.toNat)) s[10].toNat ms mv tx.toArray g
    (fs.toArray.map fun L => #[(L, #[1])]) s[40].toNat
  logInfo msg

/-- The command `label_rows`, see the text at the top of the file. -/
elab "label_rows " n:ident p:num q:num : command => liftCoreM do
  for i in [p.getNat:q.getNat] do defRowPart ((← getCurrNamespace) ++ n.getId) i

/-- The command `label_join`, see the text at the top of the file. -/
elab "label_join " n:ident : command => liftCoreM do defJoin ((← getCurrNamespace) ++ n.getId)

end QED.FourLoop.LoopB.Gen

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelPacks
public import QED.FourLoop.LoopB.LabelNumber
public meta import QED.FourLoop.LoopB.Gen.Slots

/-!
# Tables of a certificate with a box of the right size

A multiplier is a polynomial in `d - 4` with integer coefficients, and the tables contain its value
at `2 ^ W`. The numbers of the box say how much room a coefficient has (see
`QED.Algebra.RowCert.Box`): `W` bits for each power of `d - 4`, and coefficients from
`-2 ^ (H - 1)` to `2 ^ (H - 1) - 1`. The commands `label_tables` and `label_solution` always take
`W = 416` and `H = 380`. The commands of this file define the same constants for the smallest box
that is large enough, so the numbers are shorter and the kernel computes faster. The constants are
in several files, so that no file is too large.

**The arguments.** The first three commands have the same arguments

`(families := F) (changes := ms) (moves := s) (text := x) (target := g) (functions := l)`

which are those of `label_solution` without the width and without the cut. An argument can be the
name of a definition. At the end there can be `(orders := n)` and then `(slots := s)`. The
multipliers are polynomials in `d - 4` with the powers from `0` to `n - 1`, and higher powers are
left out; without this argument, `n` is `14`. The text must have been written for the same `n`. The
size `s` of the slots is `416`, `640`, `832` or `1024`; without this argument, it is `416`. The
program can only compute multipliers whose coefficients have at most `s - 3` bits. A larger `s` does
not change the tables.

**The commands.**

* `label_box_check ...` computes the multipliers and defines nothing. It prints the numbers of the
  rows, of the terms and so on, the longest coefficient of all multipliers and of the multipliers
  of the functions, and the box.
* `label_box_solution nm ...` prints the same and defines all constants except the table of the rows
  and the lists of the labels. It also defines the store, the lists `nm.store.p0`, `nm.store.p1`,
  ... with the data of `2 ^ 15` rows each. No theorem is about them.
* `label_box_lists nm ... (cut := c)` defines the lists of the labels: `nm.ls0`, `nm.ls1`, ..., the
  bounds `nm.B0`, `nm.B1`, ... and the weights `nm.W1`, `nm.W2`, ... A list ends after `c` places.
  This command does not need the solution, so its file can be compiled at the same time.
* `label_box_rows nm p q` defines the parts `nm.R.p p`, ..., `nm.R.p (q - 1)` of the table of the
  rows from the store, as `label_rows` does, and `label_join nm` joins them.

**The box.** After the multipliers are known the program takes

* for `H` the length of the longest coefficient of all multipliers, plus one for the sign;
* for `W - H` the smallest number `k > 0` with `3 t < 2 ^ (k + 1)`. Here `t` is the largest sum of
  the absolute values of all coefficients of the terms of one label, for the labels whose sum the
  kernel tests. Then the test `Cfg.isZ` has enough room, see `RowCert.tags_lt` in
  `QED/Algebra/RowCert/BoxSize.lean`.

These numbers and the number `n` of the powers are the constants `nm.boxW`, `nm.boxH` and `nm.boxE`;
the box of the tests is `⟨nm.boxW, nm.boxH, 1, 1, nm.boxE⟩`.

**The limits.** A command stops with an error if a coefficient has more than `s - 3` bits, if `k`
would be larger than `38`, if there are `2 ^ 24 - 1` rows or more, more than `2 ^ 20` terms or
templates, a label with `2 ^ 19` places or more, or if the terms of a label do not cancel.

The labels are stored as lists of packs (`ByLabel.Pack`), 32 labels in one number. The test of such
a list is `ByLabel.packCheck`, and `ByLabel.labelPiece_of_packs` gives the statement for the piece.

Nothing has to be trusted here: the kernel tests the tables with the box that is written in the
statements. If the box were too small, the test would fail.
-/

public meta section

namespace QED.FourLoop.LoopB.Gen

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE pairE prodE listE
open QED.FourLoop.LoopB.Families

/-! ### The store -/

/-- The data of the rows so far. -/
structure BoxStore where
  /-- The rows of the last block, which is not complete, as in `Slots.pack`. -/
  last : Array (Nat × Nat) := #[]
  /-- The complete blocks of the last part. -/
  blocks : Array Nat := #[]
  /-- The number of the complete parts. -/
  parts : Nat := 0
  /-- The number of the rows. -/
  size : Nat := 0
  /-- The sum of the weights of the rows. -/
  wt : Nat := 0
  /-- The number of the bits of the longest coefficient. -/
  long : Nat := 0
  /-- The first row with such a coefficient. -/
  row : Nat := 0

/-- The end of a part. If `nm` is missing, then nothing is defined. -/
def BoxStore.endPart (nm : Option Name) (S : BoxStore) : CoreM BoxStore := do
  let ⟨r, b, p, n, wt, h, k⟩ := S
  if n ≤ p * partRows then return S
  let b := if r.isEmpty then b else b.push (concatAll r)
  if let some nm := nm then
    addDef (nm ++ `store ++ .mkSimple s!"p{p}") (mkApp (mkConst ``List [.zero]) natT)
      (listE natT (b.toList.map natE))
    defNat nm s!"s{p + 1}" wt
  return ⟨#[], #[], p + 1, n, wt, h, k⟩

/-- One more row with the multiplier `y`, the other data `x` and the weight `w`. -/
def BoxStore.push (nm : Option Name) (B : Slots) (S : BoxStore) (y : Int) (x w : Nat) :
    CoreM BoxStore := do
  let ⟨r, b, p, n, wt, h, k⟩ := S
  let c := B.places y
  let l := B.longest c
  if l > B.s - 3 then throwError "the multiplier of the row {n} has a coefficient with more than \
    {B.s - 3} bits; take larger slots, see the text of the file Gen/Boxes.lean"
  let r := if nm.isSome then r.push (B.pack c l x) else r
  let (h, k) := if l > h then (l, n) else (h, k)
  let S := if r.size == 256 then ⟨#[], b.push (concatAll r), p, n + 1, wt + w, h, k⟩
    else ⟨r, b, p, n + 1, wt + w, h, k⟩
  if (n + 1) % partRows == 0 then S.endPart nm else return S

/-! ### The rows and their labels -/

/-- The arguments of the commands. -/
structure BoxArgs where
  /-- The families. -/
  fam : List Nat
  /-- The changes of the momenta. -/
  ms : List Chg
  /-- The text of the moves. -/
  moves : String
  /-- The text of the certificate. -/
  text : Array String
  /-- The pieces of the target. -/
  goal : Array (Array (Nat × Poly))
  /-- The functions. -/
  funs : Array (Array (Nat × Poly))
  /-- The slots. -/
  slots : Slots

/-- The templates for the slots `B`. In `T` the coefficients of the terms are `a + b P` with the
number `P` of `Gen/Solve.lean`; it is replaced by the number for these slots. -/
def slotTemplates (B : Slots) (T : Templates) : Templates :=
  if B.P == P then T else
    let f (x : Int) : Int := let a := Int.bmod x Pn; a + (x - a) / P * B.P
    let term (u : FastTerm) : FastTerm :=
      { u with k := f u.k, f := u.f.map fun (b, y) => (b, f y) }
    { T with tpl := T.tpl.map fun t => { t with t := t.t.map term } }

/-- The text, and the templates. -/
def BoxArgs.read (A : BoxArgs) : CoreM (Array Int × Array Sec × Templates) := do
  let (g, secs) := A.slots.readText A.text
  if g.size != A.funs.size + 1 then throwError "the text has {g.size - 1} functions"
  if let some s := secs.find? fun s => !A.fam.contains s.fam && s.codes.any (· < 20) then
    throwError "the text has relations by parts of the family {s.fam}"
  let T := (Templates.addPartsOf {} A.fam).addMoves A.ms.toArray A.moves
  return (g, secs, slotTemplates A.slots T)

/-- The combination `j` of the piece `i`: the target, or a function. The functions belong to the
first piece. -/
def BoxArgs.comb (A : BoxArgs) (i j : Nat) : Array (Nat × Poly) :=
  if j = 0 then A.goal[i]! else if i = 0 then A.funs[j - 1]! else #[]

/-- The rows of a sector: the first terms, the equations, and for each row the seed, the template,
the label of the image and the weight. -/
structure SecRows where
  /-- The first terms of the rows, and the number of all terms. -/
  start : Array Nat
  /-- For each row the number of the label of its equation plus one, or zero. -/
  eq : Array Nat
  /-- The other data of the rows. -/
  data : Array (Nat × Nat × Nat × Nat)

section

variable {b : BEq Nat} {h : Hashable Nat}

/-- **The rows of the sector `s`**, where `base` is the number of the rows before them. The terms of
the rows are in the lists `tl` and `tc` of the result. -/
def secRows (F : List Nat) (T : Templates) (s : Sec) (base : Nat) (D : LabData b h) :
    SecRows × LabData b h := Id.run do
  let ⟨num, lab, pl, ex, _, _⟩ := D
  let mut D : LabData b h := ⟨num, lab, pl, ex, #[], #[]⟩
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
    if e = 0 then eq := eq.push 0 else
      let L := if L ≠ 0 then L else
        let x := t.t[e - 1]!
        ((if x.im then im else κ) + x.s).toNat
      let (u, D') := D.numOf L
      D := D'
      eq := eq.push (u + 1)
  return (⟨tS, eq, hd⟩, D)

/-- The labels `s` of a combination in the row `j`, with the terms from the number `q` on. The
second result is the weight of the row. -/
def blockRow (s : Array (Nat × Poly)) (j q : Nat) (D : LabData b h) : LabData b h × Nat := Id.run do
  let mut D := D
  let mut w := 0
  let mut p := (j + 1) * 2 ^ 20 + q
  for (L, a) in s do
    let (v, D') := D.numOf L
    D := D'.add v p (blockW a)
    w := w + blockW a
    p := p + 1
  return (D, w)

/-- The labels of the target and of the functions get the first numbers. -/
def BoxArgs.first (A : BoxArgs) (b : BEq Nat) (h : Hashable Nat) : LabData b h := Id.run do
  let mut D : LabData b h := { num := @Std.HashMap.emptyWithCapacity Nat Nat b h 1000000 }
  for s in A.goal ++ A.funs do
    for (L, _) in s do D := (D.numOf L).2
  return D

end

/-! ### The lists of labels -/

/-- **The lists of labels, some labels in one number**, for the numbers `lab` of the labels, the
places `places` and the weights `extra` in addition to the numbers of the places. It defines the
constants `ls0`, `ls1`, ... with lists of packs, and `B0`, `B1`, ...,
`W1`, `W2`, ... as `label_solution` does. The labels whose integral is zero are marked: their sum is
not tested. A list ends after `cut` places. -/
def defPackLists (nm : Name) (lab places extra : Array Nat) (X cut : Nat) :
    CoreM Nat := do
  let R20 := 2 ^ 20 * offsetR
  let ty := mkConst ``Pack
  let listTy := mkApp (mkConst ``List [.zero]) ty
  -- the labels in their order, with their numbers
  let l := (List.mergeSort (lab.mapIdx fun u L => L <<< 32 ||| u).toList Nat.ble).toArray.filter
    fun x => places[x % 2 ^ 32]! > 0
  let mut pc := 0
  let mut c : Array Expr := #[]
  -- the labels of a pack: the difference, the number of the places with the lowest bit, the places
  let mut nd : Array (Nat × Nat × Nat) := #[]
  let mut np := 0
  let mut w := 0
  let mut L' := R20 + (l[0]?.getD 0) >>> 32 - 1
  defNat nm "B0" L'
  for i in [0:l.size] do
    let L := l[i]! >>> 32
    let u := l[i]! % 2 ^ 32
    -- the distances of the places, all at once
    let p := places[u]!
    let n := p.log2 / 44 + 1
    let B := 2 ^ (44 * n)
    let a := (p <<< 44 ||| X) - (p >>> (44 * (n - 1))) * B - p - (B - 1) / (2 ^ 44 - 1)
    w := w + n + extra[u]!
    if n ≥ 2 ^ 19 then throwError "the label {L} has {n} places"
    nd := nd.push (L + R20 - L' - 1, 2 * n + (if isZero L then 1 else 0), a)
    L' := L + R20
    np := np + n
    let fin := np ≥ cut || i + 1 == l.size
    if nd.size == 32 || fin then
      let v := nd.foldl (fun m x => max m (x.1.log2 + 1)) 1
      let N := nd.foldr (fun (dl, k, a) N =>
        ((N <<< (44 * (k / 2)) ||| a) <<< (v + 20)) ||| (dl <<< 20 ||| k)) 0
      c := c.push (mkApp3 (mkConst ``Pack.mk) (natE nd.size) (natE v) (natE N))
      nd := #[]
    if fin then
      addDef (nm ++ .mkSimple s!"ls{pc}") listTy (listE ty c.toList)
      pc := pc + 1
      defNat nm s!"B{pc}" L'
      defNat nm s!"W{pc}" w
      c := #[]
      np := 0
      w := 0
  return pc

/-- **The lists of the labels**, from the text alone. -/
def defBoxLists (b : BEq Nat) (h : Hashable Nat) (nm : Name) (A : BoxArgs) (cut : Nat) :
    CoreM String := do
  let (_, secs, T) ← A.read
  let mut D := A.first b h
  let mut n := 0
  for s in secs do
    D := (secRows A.fam T s n D).2
    n := n + s.rows.size
  let mut q := T.terms.size
  for i in [0:A.goal.size] do
    for j in [0:A.funs.size + 1] do
      let s := A.comb i j
      D := (blockRow s n q D).1
      n := n + 1
      q := q + s.size
  let pc ← defPackLists nm D.lab D.places D.extra ((n + 1) * 2 ^ 20) cut
  let m := D.places.foldl (fun r p => if p == 0 then r else r + p.log2 / 44 + 1) 0
  return s!"rows {n}, parts of the labels {pc}, labels {D.lab.size}, places {m}"

/-! ### The solution -/

/-- The sums of the absolute values of the coefficients for each label, with the terms from the
place `k` on. -/
partial def addSums (B : Slots) (l : Array Nat) (c : Array Int) (k : Nat) (s : Array Nat) :
    Array Nat :=
  if k ≥ l.size then s else addSums B l c (k + 1) (s.modify l[k]! (· + B.absSum c[k]!))

/-- A label of a combination, with its coefficient, as a term for slots of `W` bits. -/
def boxBlockE (W L : Nat) (p : Poly) (o tag : Nat) : Expr :=
  let v (f : Int → Nat) : Nat := p.foldr (fun c r => r * 2 ^ W + f c) 0
  let q (f : Int → Nat) : Nat := p.foldl (fun r c => r + f c) 0
  let ng := fun x : Int => (-x).toNat
  mkAppN (mkConst ``ByLabel.Term.bk) #[shiftE L o, natE (v Int.toNat * 2 ^ 64 + tag),
    natE (q Int.toNat), natE (v ng * 2 ^ 64 + tag + 1), natE (q ng)]

/-- **The solution**: all constants of a certificate except the table of the rows and the lists of
the labels, the store, and the numbers `boxW`, `boxH` of the box. If `out` is missing, then nothing
is defined. The result is the text of the message. -/
def defBoxSolution (b : BEq Nat) (h : Hashable Nat) (out : Option Name) (A : BoxArgs) :
    CoreM String := do
  let B := A.slots
  let (g, secs, T) ← A.read
  let nR := T.tpl.size
  let def' (k : String) (v : Nat) : CoreM Unit := do if let some nm := out then defNat nm k v
  -- the target and the functions
  let mut D := A.first b h
  let mut R : Array Int := Array.replicate D.lab.size 0
  for (s, y) in A.goal.toList.map (·, g[0]!) ++ (A.funs.zip (g.extract 1 g.size)).toList do
    for (L, p) in s do
      let u := (D.numOf L).1
      R := R.modify u (· + B.red (B.ofPoly p * y))
  -- the rows of the relations
  let mut S : BoxStore := {}
  let mut sums : Array Nat := #[]
  let mut pos : Array Nat := Array.replicate R.size 0
  let mut iv := {}
  let mut seed := 4711
  let mut old := 0
  def' "s0" 0
  for s in secs do
    let base := S.size
    let (r, D') := secRows A.fam T s base D
    let ⟨num, lab, pl, ex, tl, tc⟩ := D'
    -- the places are not needed here
    let far := base - old > 2 ^ 16
    if far then old := base
    D := ⟨num, lab, if far then Array.replicate lab.size 0 else pl, ex, #[], #[]⟩
    sums := addSums B tl tc 0 (sums ++ Array.replicate (lab.size - sums.size) 0)
    let m := lab.size - R.size
    R := R ++ Array.replicate m 0
    pos := pos ++ Array.replicate m 0
    match B.solve ⟨r.start, tl, tc⟩ r.eq s.st base R pos iv with
    | .error e => throwError e
    | .ok (y, R', pos', iv') =>
      R := R'
      pos := pos'
      iv := iv'
      for ((κ, i, im, w), y) in r.data.zip y do
        seed := next seed
        S ← S.push out B y (record 0 κ im i seed) w
  for (x, u) in R.zipIdx do
    if x % B.PN != 0 && !isZero D.lab[u]! then
      throwError "the terms of the label {D.lab[u]!} do not cancel"
  -- the blocks
  let n := S.size
  let h₁ := S.long
  let l := A.funs.size
  let nN := n + A.goal.size * (l + 1)
  let mut sE := T.srcs
  -- the rows of the blocks; their places and the sums of the coefficients
  let mut bk : Array (Nat × Poly × Nat × Nat) := #[]
  seed := 4711 + n
  for i in [0:A.goal.size] do
    for j in [0:l + 1] do
      let s := A.comb i j
      let o := nR + i * (l + 1) + j
      let q := T.terms.size + bk.size
      for (L, p) in s do
        seed := next seed
        bk := bk.push (L, p, o, seed / 2)
        sums := sums.modify (D.numOf L).1 (· + p.foldl (fun r c => r + c.natAbs) 0)
      let (D', w) := blockRow s S.size q D
      D := D'
      sE := sE.push (mkApp4 (mkConst ``Src.bk) (natE (i * (l + 1) + j)) (natE q) (natE s.size)
        (natE w))
      seed := next seed
      S ← S.push out B g[j]! (record 0 0 0 o seed) w
  S ← S.endPart out
  -- the box
  let top := (Array.range sums.size).foldl (fun r u =>
    if isZero D.lab[u]! then r else max r sums[u]!) 0
  let H := S.long + 1
  let some gap := (List.range 39).find? fun k => 0 < k && 3 * top < 2 ^ (k + 1)
    | throwError "the coefficients of one label have the sum {top}; it must be below 2 ^ 39 / 3"
  let W := H + gap
  let nT := T.terms.size + bk.size
  if nN + 1 ≥ 2 ^ 24 then throwError "there are {nN} rows; the places have room for 2 ^ 24 - 2"
  if nT > 2 ^ 20 || sE.size > 2 ^ 20 then
    throwError "there are {nT} terms and {sE.size} templates; at most 2 ^ 20 are possible"
  -- the tables
  if let some nm := out then
    let mut tE := T.terms
    for (L, p, o, t) in bk do tE := tE.push (boxBlockE W L p o t)
    let dS := depth sE.size
    defTable (nm ++ `T) (mkConst ``ByLabel.Term) (mkConst ``ByLabel.Term.none) tE 12 5
    defTable (nm ++ `L) (mkConst ``Src) (mkConst ``Src.nil) sE dS 5
    let c := Box.cfg ⟨W, H, 1, 1, B.n⟩
    let gn := g.map fun x => ((c.bias : Int) + B.atSlots W x * 2 ^ 64).toNat
    for (k, v) in [("nT", nT), ("nR", nR), ("nO", sE.size), ("n", n), ("rows", nN),
        ("d", depth nN), ("dS", dS), ("Wt", S.wt), ("X", (nN + 1) * 2 ^ 20), ("g0", gn[0]!),
        ("boxW", W), ("boxH", H), ("boxE", B.n)] do
      defNat nm k v
    addDef (nm ++ `g) (mkApp (mkConst ``List [.zero]) natT)
      (listE natT ((gn.extract 1 gn.size).toList.map natE))
  let h₂ := g.foldl (fun r x => max r (B.longest (B.places x))) 0
  return s!"rows {nN}, terms {nT}, templates {sE.size}, parts of the rows {S.parts}, " ++
    s!"labels {D.lab.size}, pivots {iv.size}; " ++
    s!"longest coefficient {S.long} bits in the row {S.row}, at most {B.s - 3} are possible; " ++
    s!"relations {h₁} bits, target and functions {h₂} bits; " ++
    s!"largest sum of coefficients {top}, box {W} {H}"

/-! ### The rows -/

/-- **The part `p` of the table of the rows**, from the store. -/
def defBoxRowPart (nm : Name) (p : Nat) : CoreM Unit := do
  let W ← natConst nm "boxW"
  let H ← natConst nm "boxH"
  let N ← natConst nm "rows"
  let some v := (← getEnv).find? (nm ++ `store ++ .mkSimple s!"p{p}") |>.bind (·.value?)
    | throwError "there is no part {p}"
  let l ← natList v #[]
  let e ← natConst nm "boxE"
  let c := Box.cfg ⟨W, H, 1, 1, e⟩
  -- one in each of the last `e - z` places
  let ones := (Array.range (e + 1)).map fun z => (2 ^ (W * e) - 2 ^ (W * z)) / (2 ^ W - 1)
  let (ty, dflt) := rowTy
  let row := mkConst ``ByLabel.Row.mk
  let mut b : Array Expr := Array.mkEmpty l.size
  for (x, k) in l.zipIdx do
    let mut a : Array Expr := Array.mkEmpty 256
    let mut x := x
    for _ in [0:min 256 (N - (p * partRows + 256 * k))] do
      let z := (x >>> headBits) % 32
      let w := (x >>> (headBits + 5)) % 1024
      let bits := rowBits + (e - z) * w
      let r := x % 2 ^ bits
      x := x >>> bits
      let s := r % 2 ^ 24
      let t := (r >>> 24) % 2 ^ 20 * offsetR
      let im := (r >>> 44) % 2 ^ 64
      let κ := (r >>> 108) % 2 ^ 64
      let y : Int := (respaceN w W (e - z) (r >>> rowBits) <<< (z * W) : Nat)
      let y := y - (ones[z]! * 2 ^ (w - 1) : Nat)
      let K := natE (κ + t)
      a := a.push (mkApp4 row (natE κ) K (if im == κ then K else natE (im + t))
        (natE ((((c.bias : Int) + y * 2 ^ 64).toNat + s &&& c.mask) + c.comp)))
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

/-! ### The commands -/

/-- The arguments of the commands, see the text at the top of the file. -/
syntax labelBoxArgs := " (" &"families" " := " num,+ ")" " (" &"changes" " := " term ")"
  " (" &"moves" " := " term ")" " (" &"text" " := " term ")" " (" &"target" " := " ident ")"
  " (" &"functions" " := " term ")" (atomic(" (" &"orders") " := " num ")")?
  (atomic(" (" &"slots") " := " num ")")?

/-- The values of the arguments. -/
unsafe def evalBoxArgs (s : Syntax) : CommandElabM BoxArgs := do
  let list (e : Expr) := mkApp (mkConst ``List [.zero]) e
  let n := if s[30].isNone then 14 else s[30][3].toNat
  if n == 0 || n > 31 then throwErrorAt s[30] "the number of the orders must be from 1 to 31"
  let k := if s[31].isNone then 416 else s[31][3].toNat
  let some slots := Slots.of k n | throwErrorAt s[31] "slots of {k} bits are not possible"
  let g ← liftCoreM do readTarget (mkConst (← realizeGlobalConstNoOverload s[23])) #[]
  liftTermElabM do
    let ms ← evalAs (List Chg) (list (mkConst ``Chg)) s[8]
    let mv ← evalAs String (mkConst ``String) s[13]
    let tx ← evalAs (List String) (list (mkConst ``String)) s[18]
    let fs ← evalAs (List Nat) (list natT) s[28]
    return { fam := s[3].getSepArgs.toList.map (·.toNat), ms, moves := mv, text := tx.toArray
             goal := g, funs := fs.toArray.map fun L => #[(L, #[1])], slots }

/-- The command `label_box_check`, see the text at the top of the file. -/
syntax (name := labelBoxCheck) "label_box_check " labelBoxArgs : command

/-- The elaborator of `label_box_check`. -/
@[command_elab labelBoxCheck] unsafe def elabLabelBoxCheck : CommandElab := fun s => do
  let A ← evalBoxArgs s[1]
  logInfo (← liftCoreM <| defBoxSolution inferInstance inferInstance none A)

/-- The command `label_box_solution`, see the text at the top of the file. -/
syntax (name := labelBoxSolution) "label_box_solution " ident labelBoxArgs : command

/-- The elaborator of `label_box_solution`. -/
@[command_elab labelBoxSolution] unsafe def elabLabelBoxSolution : CommandElab := fun s => do
  let nm := (← getCurrNamespace) ++ s[1].getId
  let A ← evalBoxArgs s[2]
  logInfo (← liftCoreM <| defBoxSolution inferInstance inferInstance (some nm) A)

/-- The command `label_box_lists`, see the text at the top of the file. -/
syntax (name := labelBoxLists) "label_box_lists " ident labelBoxArgs
  " (" &"cut" " := " num ")" : command

/-- The elaborator of `label_box_lists`. -/
@[command_elab labelBoxLists] unsafe def elabLabelBoxLists : CommandElab := fun s => do
  let nm := (← getCurrNamespace) ++ s[1].getId
  let A ← evalBoxArgs s[2]
  logInfo (← liftCoreM <| defBoxLists inferInstance inferInstance nm A s[6].toNat)

/-- The command `label_box_rows`, see the text at the top of the file. -/
elab "label_box_rows " n:ident p:num q:num : command => liftCoreM do
  for i in [p.getNat:q.getNat] do defBoxRowPart ((← getCurrNamespace) ++ n.getId) i

end QED.FourLoop.LoopB.Gen

end

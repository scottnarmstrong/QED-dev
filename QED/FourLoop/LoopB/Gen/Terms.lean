/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelNumber
public meta import QED.FourLoop.LoopB.LabelNumber
public import QED.DimReg.GaussCert.MoveText
public meta import QED.DimReg.GaussCert.MoveText
public meta import QED.FourLoop.LoopB.RowTable
public meta import QED.FourLoop.LoopB.Gen.Solve

/-!
# Programs for the terms of a certificate by labels

A row of a certificate by labels is a relation for one seed. Its terms come from a template: each
term has a shift, which is added to the seed or to the image of the seed under a change of the
momenta, and a coefficient, which depends on the digits of the seed. This file has the templates
as data for programs, and writes them as terms of Lean. Nothing has to be trusted here: the kernel
tests the finished tables.

* `RawTerm`: a term, with its kind; `RawTerm.expr`: the term as a term of Lean;
* `ofParts`: the terms of a relation by parts; `ofMove`: the terms of a moved label;
* `Template`: the terms in the form for the computation.
-/

public meta section

namespace QED.FourLoop.LoopB.Gen

open Lean
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE pairE prodE listE
open QED.FourLoop.LoopB.Families

/-- The offset of the numbers of the templates in the rows, `R0` as a number for programs. -/
def offsetR : Nat := 29847458893032750101

/-- The distance of two families. -/
def famU : Nat := 16 ^ 14

/-- The word for the coefficient zero. -/
def zeroW : Nat := 4611686020574904320

/-- The kinds of the terms, with the names of the constructors of `ByLabel.Term`. -/
inductive Kind where
  | cp | cn | sp | dp | dn | ga | gw
  deriving BEq, Inhabited

/-- A term. The coefficient is `k + h e` with `e = d - 4`, plus the sum of the digits of the seed
at the bits in `f`, with their factors, plus `e` times the same sum for `fh`. -/
structure RawTerm where
  /-- The kind. -/
  kind : Kind
  /-- What is added to the label. -/
  s : Int
  /-- The constant part of the coefficient. -/
  k : Int := 0
  /-- The part with `d - 4`. -/
  h : Int := 0
  /-- The bits of the digits and their factors. -/
  f : Array (Nat × Int) := #[]
  /-- The same for the part with `d - 4`. -/
  fh : Array (Nat × Int) := #[]
  /-- The bit of the digit for the kinds `dp` and `dn`. -/
  b : Nat := 0
  deriving Inhabited

/-- Is the label computed from the image of the seed? -/
def RawTerm.isImage (t : RawTerm) : Bool := t.kind == .cp || t.kind == .cn

/-- A term of a relation by parts at the mass `1`. -/
def ofParts (m : Tm) : RawTerm := Id.run do
  let f := (m.l.toArray.map fun u => (4 * u.1, u.2.1)).filter (·.2 != 0)
  let fh := (m.l.toArray.map fun u => (4 * u.1, u.2.2.1)).filter (·.2 != 0)
  let t : RawTerm :=
    { kind := .ga, s := (m.s : Int) - famU, k := m.c.1, h := m.c.2.1, f := f, fh := fh }
  if m.c.2 == (0, 0) && fh.size == 0 then
    if f.size == 0 then return { t with kind := .sp }
    if f.size == 1 && m.c.1 == -6 * f[0]!.2 then
      return { t with kind := if f[0]!.2 > 0 then .dp else .dn, b := f[0]!.1 }
    return t
  return { t with kind := .gw }

/-- The terms of a moved label: the label itself, and the terms of its image. The number `F` is
the shift of the label, and `l` has the expansion of the numerators. -/
def ofMove (F : Nat) (l : Leaf) : Array RawTerm := Id.run do
  let mut o : Array RawTerm :=
    #[{ kind := .sp, s := (F : Int) - famU, k := ((l.a - zeroW) >>> 32 : Nat) }]
  let mut t : Terms := .lin l.e l.a' l.t
  let mut go := true
  while go do
    match t with
    | .lin e a r =>
      t := r
      if a > zeroW then
        o := o.push { kind := .cp, s := -(e : Int), k := ((a - zeroW) >>> 32 : Nat) }
      if a < zeroW then
        o := o.push { kind := .cn, s := -(e : Int), k := -(((zeroW - a) >>> 32 : Nat) : Int) }
    | _ => go := false
  return o

/-! ### Terms of Lean -/

/-- The type of the numbers. -/
def natT : Expr := mkConst ``Nat

/-- Some digits and their factors, those with a positive factor. -/
def digsE (l : Array (Nat × Int)) : Expr :=
  l.foldr (fun (b, x) r =>
    if x > 0 then mkApp3 (mkConst ``Digs.cons) (natE b) (natE x.toNat) r else r)
    (mkConst ``Digs.nil)

/-- The factors with the other sign. -/
def negF (l : Array (Nat × Int)) : Array (Nat × Int) := l.map fun u => (u.1, -u.2)

/-- The number for the shift `s` in the template `o`. -/
def shiftE (s : Int) (o : Nat) : Expr := natE (s + (2 ^ 20 - o : Nat) * (offsetR : Int)).toNat

/-- The factors `f + e fh` in the form for the kind `gw`. -/
def wordF (f fh : Array (Nat × Int)) : Array (Nat × Int) :=
  fh.foldl (fun w u =>
    if w.any (·.1 == u.1) then
      w.map fun v => if v.1 == u.1 then (v.1, v.2 + u.2 * 65536) else v
    else w.push (u.1, u.2 * 65536)) (f.map fun u => (u.1, u.2 * 2 ^ 32))

/-- The term in the template `o`. -/
def RawTerm.expr (t : RawTerm) (o : Nat) : Expr :=
  let d := shiftE t.s o
  let k := natE t.k.natAbs
  match t.kind with
  | .cp => mkAppN (mkConst ``ByLabel.Term.cp) #[d, k]
  | .cn => mkAppN (mkConst ``ByLabel.Term.cn) #[d, k]
  | .sp => mkAppN (mkConst ``ByLabel.Term.sp) #[d, k]
  | .dp => mkAppN (mkConst ``ByLabel.Term.dp) #[d, natE t.b, natE t.f[0]!.2.natAbs]
  | .dn => mkAppN (mkConst ``ByLabel.Term.dn) #[d, natE t.b, natE t.f[0]!.2.natAbs]
  | .ga => mkAppN (mkConst ``ByLabel.Term.ga)
      #[d, digsE t.f, digsE (negF t.f), natE t.k.toNat, natE (-t.k).toNat]
  | .gw =>
    let w := wordF t.f t.fh
    mkAppN (mkConst ``ByLabel.Term.gw)
      #[d, natE ((zeroW : Int) + t.k * 2 ^ 32 + t.h * 65536).toNat, digsE w, digsE (negF w)]

/-! ### The form for the computation -/

/-- A term for the computation. -/
structure FastTerm where
  /-- Is the label computed from the image of the seed? -/
  im : Bool
  /-- What is added to the label. -/
  s : Int
  /-- The constant part of the coefficient, with `P` for `d - 4`. -/
  k : Int
  /-- The digits and their factors. -/
  f : Array (Nat × Int)
  /-- For a weight that depends on a digit, its bit. -/
  b : Option Nat
  deriving Inhabited

/-- The form for the computation. -/
def RawTerm.fast (t : RawTerm) : FastTerm where
  im := t.isImage
  s := t.s
  k := t.k + t.h * P
  f := t.f ++ t.fh.map fun u => (u.1, u.2 * P)
  b := if t.kind == .dp || t.kind == .dn then some t.b else none

/-- A template. -/
structure Template where
  /-- The terms. -/
  t : Array FastTerm
  /-- The change of the momenta: the image of the seed `0`, and the masks and shifts. -/
  mv : Option (Int × List (Nat × Nat × Nat))
  /-- The number of the first term in the table of all terms. -/
  q : Nat
  deriving Inhabited

/-- The image of a seed. -/
def Template.image (t : Template) (κ : Nat) : Int :=
  match t.mv with
  | none => κ
  | some (b, G) => G.foldl (fun r (m, u, d) => r + (((κ &&& m) <<< u) >>> d : Nat)) b

/-- The coefficient of a term for a seed. -/
@[inline] def FastTerm.coef (t : FastTerm) (κ : Nat) : Int :=
  if t.f.isEmpty then t.k
  else t.f.foldl (fun c (b, y) => c + y * Int.ofNat ((κ >>> b) &&& 15)) t.k

/-- The weight of a term for a seed: the size of the digit minus `6`, or `1`. -/
@[inline] def FastTerm.weight (t : FastTerm) (κ : Nat) : Nat :=
  match t.b with
  | none => 1
  | some b =>
    let n := (κ >>> b) &&& 15
    (n - 6) + (6 - n)

/-- All templates of a certificate. -/
structure Templates where
  /-- The templates. -/
  tpl : Array Template := #[]
  /-- The terms of all templates as terms of Lean. -/
  terms : Array Expr := #[]
  /-- The entries of the list of templates. -/
  srcs : Array Expr := #[]
  /-- The template of a change of the momenta for a seed: the number of the change and the powers
  of the numerators. -/
  key : Std.HashMap Nat Nat := {}
  /-- For each change the digits of the seed which are numerators. -/
  mask : Array Nat := #[]

/-- The templates of the relations by parts of the families 3 and 4, the first 40. -/
def Templates.addParts (T : Templates) : Templates := Id.run do
  let mut T := T
  for k in [3, 4] do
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

/-- The templates of the moved labels, from the text of the table of moves. Each line has the
number of a change in `ms` and the words for the powers of the numerators. -/
def Templates.addMoves (T : Templates) (ms : Array Chg) (text : String) : Templates := Id.run do
  let mut T := T
  let ws := ((text.map fun c => if c = '\n' then ' ' else c).splitOn " ").filter (· != "")
  let mut lines : Array (Nat × Array String) := #[]
  for w in ws do
    match w.toNat? with
    | some c => lines := lines.push (c, #[])
    | none => lines := lines.modify (lines.size - 1) fun (c, a) => (c, a.push w)
  let nc := lvl lines.size
  let l := ms.toList
  for ((c, a), u) in lines.zipIdx do
    let m := l.getD c ⟨0, 0, [], [], [], 0, [], 0, []⟩
    let mm := mkMove 14 l c []
    let isLine (i : Nat) : Bool := m.ls.any (·.1 == i)
    T := { T with mask := T.mask.push ((List.range 14).foldl (fun r i =>
      if isLine i then r else r ||| 15 <<< (4 * i)) 0) }
    for (w, v) in a.zipIdx do
      let p := powsOf w
      let t := ofMove mm.F (mkLeaf 14 m p p)
      let i := T.tpl.size
      let q := T.terms.size
      let digits := (List.range 14).foldl (fun r i =>
        if isLine i then r else r + (6 - (p >>> (4 * i)) % 16) <<< (4 * i)) 0
      T := { T with
        key := T.key.insert ((u <<< 60) ||| digits) i
        tpl := T.tpl.push ⟨t.map RawTerm.fast, some ((mm.C : Int) - famU, mm.G), q⟩
        terms := T.terms ++ t.map (·.expr i)
        srcs := T.srcs.push
          (mkApp3 (mkConst ``Src.mv) (natE (u + 2 ^ nc * v)) (natE q) (natE t.size)) }
  return T

end QED.FourLoop.LoopB.Gen

end

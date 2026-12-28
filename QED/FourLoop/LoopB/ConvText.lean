/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.ConvTable
public meta import QED.FourLoop.LoopB.ConvTable
public import Lean.Elab.Command
public meta import Lean.Elab.Command

/-!
# The table of patterns from a list of labels

`conv_table T "…"` makes a table for the fast test of convergence. The text contains labels, as
decimal numbers or as hexadecimal numbers with `0x`, separated by spaces or line breaks. The result
does not depend on their order, and several labels can have the same pattern. The command defines

* `T.l0`, `T.l1`, …: the numbers of the patterns, `T.a0`, …: the data for the program, and
  `T.l0_ok`, …: the kernel has compared the numbers;
* `T : CvSet`: the search tree;
* `T_all : T.All`: so `T_all.convLab` says that a label with `T.has κ = true` converges.

Only the kernel computations matter for the proof. A label which does not converge is an error.
-/

public meta section

namespace QED.FourLoop.LoopB.ConvText

open Lean Elab Command Meta
open QED.Algebra.RowCert.ByLabel (Digs)
open QED.DimReg.GaussCert (Acc Segs Chs CvAux CvLeaf mkAux posBases numsL)
open QED.FourLoop.LoopB.Families (prob baseTable)

/-- A weight list as a term. -/
def digsE : Digs → Expr
  | .nil => mkConst ``Digs.nil
  | .cons b x r => mkApp3 (mkConst ``Digs.cons) (mkRawNatLit b) (mkRawNatLit x) (digsE r)

/-- The numbers of a pattern as a term. -/
def leafE (l : CvLeaf) : Expr :=
  let n := mkRawNatLit
  mkAppN (mkConst ``CvLeaf.mk) #[n l.base, n l.m, n l.n, n l.v, n l.cl, n l.gl, digsE l.low,
    n l.cu, n l.d, n l.gu, digsE l.up]

/-- The data for the lines as a term. -/
def accE : Acc → Expr
  | .nil => mkConst ``Acc.nil
  | .cons K w x y r => mkApp5 (mkConst ``Acc.cons) (mkRawNatLit K) (mkRawNatLit w) (mkRawNatLit x)
      (mkRawNatLit y) (accE r)

/-- The data for the factors as a term. -/
def segsE : Segs → Expr
  | .nil => mkConst ``Segs.nil
  | .cons p o G r => mkApp4 (mkConst ``Segs.cons) (mkRawNatLit p) (mkRawNatLit o) (mkRawNatLit G)
      (segsE r)

/-- The data for the choices as a term. -/
def chsE : Chs → Expr
  | .nil => mkConst ``Chs.nil
  | .cons j s r => mkApp3 (mkConst ``Chs.cons) (mkRawNatLit j) (segsE s) (chsE r)

/-- The data for a pattern as a term. -/
def auxE (a : CvAux) : Expr :=
  mkApp5 (mkConst ``CvAux.mk) (accE a.low) (accE a.up) (mkRawNatLit a.o) (mkRawNatLit a.G)
    (chsE a.chs)

/-- The data for a base label. -/
def auxOf (κ : Nat) : CvAux :=
  let ls := prob.posL 14 κ
  let k := κ / 16 ^ 14
  mkAux ((prob.sec k).phot prob.L) (posBases 14 baseTable κ)
    (prob.choices k ls (numsL 14 κ)) (ls.map fun i => (i, 1)) (prob.upL 14 κ)

/-- The base label, as in `baseLabel`. -/
def baseOf (κ : Nat) : Nat :=
  let z := 7 * (((κ + 0x11111111111111) &&& 0x88888888888888) >>> 3)
  κ - ((κ - z) &&& z)

/-- A label of the text. -/
def label? (s : String) : Option Nat :=
  match s.splitOn "0x" with
  | [_] => s.toNat?
  | ["", h] => h.toList.foldlM (init := 0) fun n c =>
      if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none
  | _ => none

/-- The tree of the patterns `i, …, j - 1`, and the proof that all are correct. -/
partial def tree (nm : Name) (i j : Nat) : Expr × Expr :=
  if i ≥ j then (mkConst ``CvSet.nil, mkConst ``True.intro) else
    let k := (i + j) / 2
    let (s, hs) := tree nm i k
    let (t, ht) := tree nm (k + 1) j
    let l := mkConst (nm ++ .mkSimple s!"l{k}")
    (mkApp3 (mkConst ``CvSet.node) s l t, mkAppN (mkConst ``CvSet.All.node)
      #[s, t, l, hs, mkConst (nm ++ .mkSimple s!"l{k}_ok"), ht])

/-- A definition whose value can be used in other files. -/
def addV (n : Name) (t v : Expr) : CoreM Unit :=
  addDecl (.defnDecl
    { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
    (forceExpose := true)

/-- `conv_table T "…"`: the table for the labels in the text, see the head of the file. -/
elab "conv_table " nm:ident s:str : command => do
  let nm := (← getCurrNamespace) ++ nm.getId
  let ws := ((s.getString.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter
    fun w => w != ""
  let mut B : Std.HashSet Nat := {}
  for w in ws do
    let some κ := label? w | throwError "{w} is not a number"
    unless Nat.blt (κ / 16 ^ 14) 8 && prob.packConv 14 baseTable κ do
      throwError "the label {w} does not converge"
    B := B.insert (baseOf κ)
  let b := B.toArray.qsort (· < ·)
  for (κ, i) in b.zipIdx do
    let n := nm ++ Name.mkSimple s!"l{i}"
    liftCoreM <| addV n (mkConst ``CvLeaf) (leafE (prob.mkCv 14 baseTable κ))
    let a := nm ++ Name.mkSimple s!"a{i}"
    liftCoreM <| addV a (mkConst ``CvAux) (auxE (auxOf κ))
    elabCommand (← `(theorem $(mkIdent (`_root_ ++ n.appendAfter "_ok")) :
      LeafGood $(mkCIdent n) := .of_run $(mkCIdent a) (by decide +kernel)))
  let (t, h) := tree nm 0 b.size
  liftCoreM do
    addV nm (mkConst ``CvSet) t
    addDecl (.thmDecl
      { name := nm.appendAfter "_all", levelParams := [],
        type := mkApp (mkConst ``CvSet.All) (mkConst nm), value := h })
  logInfo m!"{ws.length} labels, {b.size} patterns"

end QED.FourLoop.LoopB.ConvText

end

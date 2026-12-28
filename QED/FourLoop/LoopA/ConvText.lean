/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.ConvergentLabels
public import QED.FourLoop.LoopB.ConvStored
public import QED.FourLoop.LoopB.ConvJoin
public meta import QED.FourLoop.LoopA.Relations
public meta import QED.FourLoop.LoopB.ConvStored
public meta import QED.FourLoop.LoopB.ConvJoin

/-!
# Tables of convergent labels of the two families, from a text

The commands have the form of those of `QED.FourLoop.LoopB`, with the two families of
`QED.FourLoop.LoopA`.

* `mass_conv_minors k`: the tables of minors of the family `k`;
* `mass_conv_list k a …`: the stored list of monomials of the family `k` for the numerators `a`, …;
* `mass_conv_fast T "…"`: the table `T : CvSet` of the patterns of the labels in the text, and the
  theorem `T_all : CvSet.All T`. The labels are written in hexadecimal digits;
* `mass_conv_join T A B …`: one table from several ones, with the theorem `T_all`.

The programs only write numbers. The kernel checks every list and every pattern.
-/

public meta section

namespace QED.FourLoop.LoopA.Families.Text

open Lean Elab Command Meta
open QED.FourLoop.LoopB QED.FourLoop.LoopB.ConvText
open QED.Algebra.RowCert.ByLabel (Digs)
open QED.DimReg.GaussCert (CvLeaf laneDigs laneOnes multis)
open QED.FourLoop.LoopA.Families

/-- The tree of the patterns `i, …, j - 1` of the list, and the proof that all are correct. -/
partial def treeOf (a : Array Name) (i j : Nat) : Expr × Expr :=
  if i ≥ j then (mkConst ``CvSet.nil, mkConst ``True.intro) else
    let k := (i + j) / 2
    let (s, hs) := treeOf a i k
    let (t, ht) := treeOf a (k + 1) j
    let l := mkConst a[k]!
    (mkApp3 (mkConst ``CvSet.node) s l t, mkAppN (mkConst ``CvSet.All.node)
      #[s, t, l, hs, mkConst (a[k]!.appendAfter "_ok"), ht])

/-- The name of the stored list for a family and given numerators. -/
def listName (k : Nat) (z : List Nat) : Name :=
  `QED.FourLoop.LoopA.ConvLists ++ .mkSimple (z.foldl (fun s a => s!"{s}_{a}") s!"c{k}")

/-- `mass_conv_minors k`: the tables of minors of the family `k`, with the test. -/
elab "mass_conv_minors " k:num : command => do
  let k := k.getNat
  let S := prob.sec k
  let nm := fun s : String => `QED.FourLoop.LoopA.ConvLists ++ Name.mkSimple s!"{s}{k}"
  let Z := mkConst ``Int
  let W := listT Z
  let Q := listT (mkConst ``Nat)
  let ints (l : List Int) := listE Z (l.map intE)
  let R := pairT Z (pairT Z W)
  let F := (multis (List.range S.N) 3).map fun q => pairE Q W (natsE q) (ints (S.cofW 3 q))
  let T := (multis (List.range S.N) 4).map fun q =>
    pairE Q (pairT W (listT R)) (natsE q) <| pairE W (listT R) (ints (S.cofW 4 q)) <|
      listE R <| (S.cofs 3 [] q).map fun m =>
        pairE Z (pairT Z W) (intE m.1) (pairE Z W (intE m.2.1) (ints m.2.2))
  liftCoreM do
    addV (nm "f") (listT (pairT Q W)) (listE (pairT Q W) F)
    let U := pairT Q (pairT W (listT R))
    addV (nm "t") (listT U) (listE U T)
    let ke := mkRawNatLit k
    addDecl (.thmDecl
      { name := nm "m", levelParams := []
        type := mkApp4 (mkConst ``QED.DimReg.GaussCert.Sec.Table)
          (mkApp2 (mkConst ``QED.DimReg.GaussCert.Prob.sec) (mkConst ``prob) ke) (mkRawNatLit 3)
            (mkConst (nm "f")) (mkConst (nm "t"))
        value := mkApp4 (mkConst ``table_of_test) ke (mkConst (nm "f")) (mkConst (nm "t")) <|
          mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) })
  logInfo m!"{F.length} and {T.length} lists of lines"

/-- `mass_conv_list k a …`: the stored list of the family `k` and the numerators `a`, …. -/
elab "mass_conv_list " k:num z:(ppSpace num)* : command => do
  let k := k.getNat
  let z := z.toList.map (·.getNat)
  let n := listName k z
  let M : Choices := prob.fullC k z
  let ke := mkRawNatLit k
  let me := mkConst n
  liftCoreM <| addV n (listT choiceT) (choicesE M)
  let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let nm := fun s : String => mkConst (`QED.FourLoop.LoopA.ConvLists ++ Name.mkSimple s!"{s}{k}")
  let tab := (← getEnv).contains (nm "m").constName!
  let value := match z, tab with
    | [a], true => mkAppN (mkConst ``stored_of_table)
        #[ke, mkRawNatLit a, nm "f", nm "t", me, nm "m", h]
    | _, _ => mkApp4 (mkConst ``stored_of_test) ke (natsE z) me h
  liftCoreM <| addDecl (.thmDecl
    { name := n.appendAfter "_ok", levelParams := [], value := value
      type := mkAppN (mkConst ``QED.DimReg.GaussCert.Prob.Stored)
        #[mkConst ``prob, mkRawNatLit 14, mkConst ``baseTable, ke, natsE z, me] })
  logInfo m!"{M.map fun c => c.2.2.map List.length} monomials"

/-! ### The numbers of a pattern -/

/-- The numbers of a pattern as in `Prob.mkCv`, with the lists of monomials of the pattern. -/
def leafOf (κ : Nat) (cs : List (List Nat)) (chs : Choices) : CvLeaf := Id.run do
  let ls := prob.posL 14 κ
  let us := prob.upL 14 κ
  let low := laneDigs (ls.map fun i => (i, 1)) 1
  let up := laneDigs us 1
  let one := laneDigs (us.map fun e => (e.1, 1)) 1
  let pos (H a b : Nat) : Nat := let d := a + H - b; d &&& (((d &&& H) >>> 11) * 2047)
  let cnt (W : Digs) (m : List Nat) : Nat := m.foldl (fun s i => s + getOf (4 * i) W) 0
  let mins (H : Nat) (W : Digs) (A : List (List Nat)) (v : Nat) : Nat :=
    A.foldl (fun v m => v - pos H v (cnt W m)) v
  let maxs (H : Nat) (W : Digs) (A : List (List Nat)) : Nat :=
    A.foldl (fun v m => let c := cnt W m; c + pos H v c) 0
  let O := laneOnes ls.length
  let H := 2048 * O
  let b := mins H low cs (15 * O)
  let z := 63 * O + sumOf low
  let mut v := 64 * O
  for c in chs do
    let x := z + (c.2.2.map fun A => mins H low A (15 * O)).sum - (2 + c.1) * b
    v := v - pos H v x
  let O' := laneOnes us.length
  let H' := 2048 * O'
  let b₁ := maxs H' one cs
  let mut u := 1024 * O'
  for c in chs do
    let x := 1023 * O' + 2 * (2 + c.1) * b₁ - (8 * sumOf up + (c.2.2.map fun A => maxs H' up A).sum)
    u := u - pos H' u x
  let e := 2 * b₁ - maxs H' up cs
  return {
    base := κ, m := (ls.map fun i => 7 * 16 ^ i).sum, n := ls.length
    v := (chs.map fun c => c.2.1).foldr Nat.max 0
    cl := v + 1984 * O + 1, gl := H, low := low
    cu := u + 1024 * O' + 1, d := 8 * O' - pos H' (8 * O') e, gu := H', up := up }

/-- `mass_conv_fast T "…"`: the table for the labels in the text. One pattern stands for all
labels with the same base label. -/
elab "mass_conv_fast " nm:ident s:str : command => do
  let nm := (← getCurrNamespace) ++ nm.getId
  let ws := ((s.getString.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter
    fun w => w != ""
  let mut B : Std.HashSet Nat := {}
  let mut K : Array (String × Nat) := #[]
  for w in ws do
    let some κ := label? w | throwError "{w} is not a number"
    unless Nat.blt (κ / 16 ^ 14) 2 do throwError "the label {w} has no family"
    B := B.insert (baseOf κ)
    K := K.push (w, κ)
  let b := B.toArray.qsort (· < ·)
  let mut lists : Std.HashMap Name Choices := {}
  for (κ, i) in b.zipIdx do
    let k := κ / 16 ^ 14
    let z := QED.DimReg.GaussCert.numsL 14 κ
    let c := listName k z
    unless lists.contains c do
      let some (.defnInfo d) := (← getEnv).find? c
        | throwError "there is no list {c} for the family {k} and the numerators {z}"
      lists := lists.insert c (← liftCoreM <| ofChoicesE d.value)
    let p := ((prob.posL 14 κ).map fun i => 2 ^ i).sum
    let sel (A : List (List Nat)) := A.filter fun m => m.all fun i => p.testBit i
    let chs := (lists.getD c []).map fun c => (c.1, c.2.1, c.2.2.map sel)
    let l := leafOf κ (sel (baseTable k)) (chs.filter fun c => c.2.2.all fun A => !A.isEmpty)
    let n := nm ++ Name.mkSimple s!"l{i}"
    let le := mkConst n
    let args := #[mkRawNatLit k, natsE z, mkConst c]
    let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    liftCoreM do
      addV n (mkConst ``CvLeaf) (leafE l)
      addDecl (.thmDecl
        { name := n.appendAfter "_ok", levelParams := [], type := mkApp (mkConst ``LeafGood) le
          value := mkAppN (mkConst ``LeafGood.of_swap)
            (args ++ #[mkConst (c.appendAfter "_ok"), mkRawNatLit p, le, h]) })
  let (t, h) := treeOf ((Array.range b.size).map fun i => nm ++ Name.mkSimple s!"l{i}") 0 b.size
  liftCoreM do
    addV nm (mkConst ``CvSet) t
    addDecl (.thmDecl
      { name := nm.appendAfter "_all", levelParams := [],
        type := mkApp (mkConst ``CvSet.All) (mkConst nm), value := h })
    for (w, κ) in K do
      let e := mkApp2 (mkConst ``CvSet.has) (mkConst nm) (mkRawNatLit κ)
      let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
      unless r.isConstOf ``Bool.true do throwError "the label {w} does not converge"
  logInfo m!"{ws.length} labels, {b.size} patterns"

/-- `mass_conv_join T A B …`: one table from several ones. -/
elab "mass_conv_join " nm:ident ts:(ppSpace ident)* : command => liftCoreM do
  let nm := (← getCurrNamespace) ++ nm.getId
  let mut a : Array Name := #[]
  for t in ts do
    let some (.defnInfo d) := (← getEnv).find? (← realizeGlobalConstNoOverload t)
      | throwErrorAt t "not a table"
    a := a ++ (← leavesOf d.value)
  let b := (← a.mapM fun l => return (← baseNat l, l)).qsort fun x y => x.1 < y.1
  a := b.map (·.2)
  let (t, h) := treeOf a 0 a.size
  addV nm (mkConst ``CvSet) t
  addDecl (.thmDecl
    { name := nm.appendAfter "_all", levelParams := [],
      type := mkApp (mkConst ``CvSet.All) (mkConst nm), value := h })
  logInfo m!"{a.size} patterns"

end QED.FourLoop.LoopA.Families.Text

end

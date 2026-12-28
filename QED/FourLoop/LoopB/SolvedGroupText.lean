/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedGroup
public import QED.FourLoop.LoopB.SolvedTreeText
public meta import QED.FourLoop.LoopB.SolvedTreeText

/-!
# The tables and the groups of a solution

The commands of this file write the data of `GroupData` and `Group` for the expressions from the
commands of `SolvedTreeText.lean`. Nothing has to be trusted here: the tests of
`SolvedGroup.lean` compare the data with the relations.

* `solved_tables T S`: the definition `S : GroupData`;
* `solved_relations T V "…"`: the table `T.rel` of the relations of the certificates `V.n`, for the
  names `n` of the text;
* `solved_group T S G V a k`: the definition `G : Group` for the `k` relations of this table from
  the number `a` on, and the theorems `G.lam_ok` and `G.sums`, that they pass their test.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text.Solved

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage

/-- A relation as a term of the type `PackedRel`. -/
def relTerm (r : Rel) : Expr :=
  mkApp3 (mkConst ``GroupData.PackedRel.mk) (mkAppN (mkConst ``Box.mk) (r.P.map natE)) (natE r.t)
    r.v

/-- See the head of the file. -/
elab "solved_tables " T:ident S:ident : command => liftCoreM do
  let (T, z) ← readBase T
  let S := (← getCurrNamespace) ++ S.getId
  let mut a : Array (Array ℕ × ℤ × ℕ × ℕ) := #[]
  for j in [0:z[2]!] do a := a.push (← readInfo T j)
  let n := mkConst ``Nat
  let B := z[3]!
  let den ← tabTerm (S ++ `denTab) (prodE n n) (pairN (0, 0)) (a.map fun x =>
    pairN (partsAt B (digitsAt B (powersAt B x.1 * x.2.1))))
  let s ← tabTerm (S ++ `sTab) n (natE 0) (a.map fun x => natE x.2.2.2)
  let ent ← tabTerm (S ++ `entTab) (mkConst ``SExp) (sexpTerm #[])
    ((Array.range z[2]!).map fun j => mkConst (T ++ .mkSimple s!"e{j}"))
  let k := a.foldl (fun k x => max k (max (degOf x.1 + 1) x.2.2.1)) 0 + 24
  addDef S (mkConst ``GroupData) (mkAppN (mkConst ``GroupData.mk) #[natE z[1]!, natE z[2]!,
    natE B, natE z[4]!, natE k, digTerm (a.map fun x => degOf x.1 + 1), den,
    digTerm (a.map fun x => x.2.2.1), s, ent])

/-- See the head of the file. -/
elab "solved_relations " T:ident V:ident s:str : command => liftCoreM do
  let (T, z) ← readBase T
  let V ← realizeGlobalConstNoOverload V
  let col ← digRead z[0]! (← valOf (T ++ `col))
  let box ← readBox V
  let ns := (relNames s.getString).toArray
  let rs ← ns.mapM (readRel V box col)
  let r := mkConst ``GroupData.PackedRel
  let P := mkAppN (mkConst ``Box.mk) ((Array.replicate 5 0).map natE)
  let x := mkApp3 (mkConst ``GroupData.PackedRel.mk) P (natE 0)
    (listE (prodE (mkConst ``Nat) (mkConst ``Nat)) [])
  let rel ← tabTerm (T ++ `relTab) r x (rs.map relTerm)
  addDef (T ++ `rel) (natFun r) rel
  addDef (T ++ `names) (mkConst ``String) (mkStrLit (" ".intercalate ns.toList))
  logInfo m!"{ns.size} relations"

/-- Writes the data `G` of the group of the relations `rs`, and gives the number `c` so that all
coefficients are below `2 ^ c`. Here `D` is the number of the coefficients of a multiplier. -/
def writeGroup (T : Name) (z : Array ℕ) (G : Name) (D₀ : ℕ) (rs : Array Rel) : CoreM ℕ := do
  let (N, B) := (z[1]!, z[3]!)
  -- the open labels of the group, and all its columns
  let mut us : Std.HashMap ℕ (Exp × ℕ × ℕ) := {}
  let mut has : Array Bool := Array.replicate N false
  for r in rs do
    for (a, _) in r.l do
      if a < N then has := has.set! a true
      else if !us.contains (a - N) then
        let x ← readExp T (a - N)
        let (_, _, d, s) ← readInfo T (a - N)
        us := us.insert (a - N) (x, d, s)
        for (b, _) in x.l do has := has.set! b true
  let ls := us.toArray
  let (e, c) := commonDen (ls.map fun u => (u.2.1.e, u.2.1.c))
  let lam := digitsAt B (powersAt B e * c)
  -- the different quotients of the common denominator
  let mut ix : Std.HashMap (Array ℕ × ℤ) ℕ := {}
  let mut qs : Array Pol := #[]
  let mut cl : Array ℕ := Array.replicate z[2]! 0
  let mut A := sumAbs lam
  let mut D := lam.size + 1
  for (j, x, d, s) in ls do
    let q := (e.zipWith (· - ·) x.e, (c : ℤ) / x.c)
    if !ix.contains q then
      ix := ix.insert q qs.size
      qs := qs.push (digitsAt B (powersAt B q.1 * q.2))
    let i := ix[q]!
    cl := cl.set! j i
    A := max A (sumAbs qs[i]! * s)
    D := max D (qs[i]!.size + d)
  let mut κ : Array ℕ := Array.replicate N 0
  let mut ι : Array ℕ := #[]
  for a in [0:N] do
    if has[a]! then
      κ := κ.set! a ι.size
      ι := ι.push a
  let n := mkConst ``Nat
  let cof ← tabTerm (G ++ `cofTab) (prodE n n) (pairN (0, 0)) (qs.map fun q => pairN (partsAt B q))
  addDef G (mkConst ``Passage.Group) (mkAppN (mkConst ``Passage.Group.mk) #[pairN (partsAt B lam),
    natE lam.size, cof, digTerm (qs.map (·.size)), digTerm cl, digTerm κ, digTerm ι,
    natE (D + D₀), natE D, natE A, natE ι.size, natE (ι.foldl (fun m a => m ||| 1 <<< a) 0)])
  let c := rs.foldl (fun c r => r.l.foldl (fun c u =>
    u.2.foldl (fun c a => max c a.natAbs) c) c) 1
  let en := ls.foldl (fun k u => k + u.2.1.l.size) 0
  logInfo m!"{rs.size} relations, {ls.size} labels, {ι.size} columns, {en} entries, {
    rs.foldl (fun k r => k + r.l.size) 0} terms, {D + D₀} coefficients"
  return Nat.clog 2 (c + 1)

/-- See the head of the file. -/
elab "solved_group " T:ident S:ident G:ident V:ident a:num k:num : command => do
  let (gs, c) ← liftCoreM do
    let (T, z) ← readBase T
    let S ← realizeGlobalConstNoOverload S
    let V ← realizeGlobalConstNoOverload V
    let G := (← getCurrNamespace) ++ G.getId
    let col ← digRead z[0]! (← valOf (T ++ `col))
    let box ← readBox V
    let ns := ((← textOf (T ++ `names)).splitOn " ").toArray
    if ns.size < a.getNat + k.getNat then throwErrorAt k "there are {ns.size} relations"
    let rs ← (ns.extract a.getNat (a.getNat + k.getNat)).mapM (readRel V box col)
    return (S, ← writeGroup T z G box[2]! rs)
  let g := G.getId
  let id (x : Name) := mkIdentFrom G (g ++ x)
  let S := mkIdentFrom S gs
  let col := mkIdentFrom T (T.getId ++ `col)
  let rel := mkIdentFrom T (T.getId ++ `rel)
  let c := Syntax.mkNumLit (toString c)
  elabCommand (← `(theorem $(id `lam_ok) : ($S).lamOk $G = true := by decide +kernel))
  elabCommand (← `(theorem $(id `sums) : GroupData.rangeAll (fun i =>
    ($S).relOk $G $col (nat_lit $c) ($rel i)) (nat_lit $a) (nat_lit $k) = true := by
      decide +kernel))

end QED.FourLoop.LoopB.NumberB.Text.Solved

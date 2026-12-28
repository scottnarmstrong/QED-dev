/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.SolvedTablesText
public meta import QED.FourLoop.LoopB.SolvedTablesText

/-!
# Relations which are combinations of certificates

If two tables have an equation for the derivative of the same function, then a combination of the
two is a relation without this derivative. The command `solved_combined C T i H D "p …" A V.n …`
writes such a relation as `C.ci`, in the columns of the solution. It is the sum of the polynomials
`p` times the relations of the certificates `V.n` in the columns `A.col`. A polynomial is given by
its coefficients, with commas between them. The relation is stored in a box with `D` coefficients
of `H` bits; the relations of one range in a group must have the same `H`. The function `C.col` is
the identity, as for the command `solved_packed`.

Nothing has to be trusted here: `GroupData.relVanishes_cmb` compares the relation with the
combination.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text.Solved

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families QED.FourLoop.LoopB.Passage

/-- The product of two polynomials, added to a third one. -/
def addMul (r p q : Pol) : Pol := Id.run do
  let mut r := r ++ Array.replicate (p.size + q.size - r.size) 0
  for i in [0:p.size] do
    if p[i]! != 0 then
      for j in [0:q.size] do r := r.modify (i + j) (· + p[i]! * q[j]!)
  return r

/-- The coefficients of the derivative in the equation of the certificate `V.n`. -/
def ownPol (V : Name) (n : String) : CoreM Pol := do
  let box ← readBox V
  let c ← valOf (V ++ .mkSimple n)
  let (``SysCert.mk, #[_, _, r]) := c.getAppFnArgs | throwError "{n} has no derivative"
  let r ← if r.isConst then valOf r.constName! else pure r
  let (``SysRows.mk, a) := r.getAppFnArgs | throwError "the rows of {n} are not given"
  let g := (← natOf a[0]!) >>> 64
  let p := (Array.range box[2]!).map fun i =>
    (((g >>> (box[0]! * i)) % 2 ^ box[3]! : ℕ) - 2 ^ (box[3]! - 1) : ℤ)
  return p

/-- See the head of the file. -/
syntax "solved_combined " ident ident num num num str (ident ident)+ : command

elab_rules : command
  | `(solved_combined $C $T $i $H $D $s $[$A $V]*) => do
    if !(← getEnv).contains ((← getCurrNamespace) ++ C.getId ++ `col) then
      let col := mkIdentFrom C (C.getId ++ `col)
      elabCommand (← `(/-- The columns are already those of the solution. -/
        noncomputable def $col:ident : ℕ → ℕ := fun c => c))
    liftCoreM do
    let (_, z) ← readBase T
    let C := (← getCurrNamespace) ++ C.getId
    let n := mkConst ``Nat
    if !(← getEnv).contains (C ++ `size) then
      addDef (C ++ `size) n (natE (z[1]! + z[2]!))
    let ps := (words s.getString).toArray.map polyOf
    if ps.size != A.size then throwErrorAt s "one polynomial for each certificate"
    let mut m : Std.HashMap ℕ Pol := {}
    for ((A, V), p) in (A.zip V).zip ps do
      let A := (← realizeGlobalConstNoOverload (mkIdentFrom A (A.getId ++ `col))).getPrefix
      let V ← realizeGlobalConstNoOverload V
      let .str V k := V | throwErrorAt s "wrong name"
      let col ← readCols A
      let r := (← readRel V (← readBox V) col k).l
      let w := (← withOwn V col k ⟨#[], #[], 0, mkConst ``Nat⟩).l
      let w ← w.mapM fun u => do return (u.1, ← ownPol V k)
      for (a, q) in r ++ w do m := m.insert a (addMul (m.getD a #[]) p q)
    let l := (m.toArray.filter fun u => u.2.any (· != 0)).qsort fun a b => a.1 < b.1
    let l := l.map fun (a, p) => (a, (Array.range p.size).foldl (fun k i =>
      if p[i]! != 0 then i + 1 else k) 0 |> p.extract 0)
    let (H, D) := (H.getNat, D.getNat)
    if l.any fun u => D < u.2.size || u.2.any fun a => 2 ^ (H - 2) ≤ a.natAbs then
      throwErrorAt s "the box is too small"
    let v := l.toList.map fun (a, p) =>
      let g := (Array.range D).foldl (fun g i =>
        g + ((p.getD i 0 + 2 ^ (H - 1) : ℤ).toNat <<< (H * i))) 0
      pairN (a, g <<< 64)
    addDef (C ++ .mkSimple s!"c{i.getNat}") (mkConst ``GroupData.PackedRel)
      (relTerm ⟨#[], #[H, H, D, D, 1], 0, listE (prodE n n) v⟩)

end QED.FourLoop.LoopB.NumberB.Text.Solved

end

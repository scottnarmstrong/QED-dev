/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelText
public meta import QED.FourLoop.LoopB.LabelText
public import QED.FourLoop.LoopB.LabelSystemParts

/-!
# The parts of a long certificate

The command `system_cuts V.c k e` computes the definition `V.c.cuts : SysRows.Cuts` for the
certificate `V.c`, which `system_rows` has defined over the shared tables `V`. The list of the
labels is cut into about `k` parts with the same number of places, and the table of rows into the
subtrees of the depth `e`. Nothing has to be trusted here: `SysCert.ok_of_parts` compares the parts
with the certificate. The theorem `V.c.cuts_ls` says that the parts together are the list of the
labels.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text

open Lean Elab Command
open QED.Algebra.RowCert QED.Algebra.RowCert.ByLabel
open QED.FourLoop.LoopB.Families

/-- The labels of a list of the type `Labs`: the label, the number of its places and the digits of
the places. -/
partial def labsOf (e : Expr) : CoreM (List (ℕ × ℕ × ℕ)) := do
  match e.getAppFnArgs with
  | (``Labs.cons, #[L, n, P, r]) => return (← natOf L, ← natOf n, ← natOf P) :: (← labsOf r)
  | (``Labs.zer, #[L, n, P, r]) => return (← natOf L, ← natOf n, ← natOf P) :: (← labsOf r)
  | (``Labs.nil, _) => return []
  | _ => throwError "not a list of labels"

/-- The term for all parts of the labels together. -/
def partsE (F : Name) : Expr :=
  mkApp (mkConst ``SysRows.Cuts.all) (mkConst (F ++ `cuts))

/-- See the head of the file. -/
elab "system_cuts " c:ident k:num e:num : command => liftCoreM do
  let F ← realizeGlobalConstNoOverload c
  let C ← readTab F.getPrefix
  let r := (← valOf F).getAppArgs[2]!.getAppArgs
  if r.size != 11 then throwErrorAt c "no certificate"
  let d ← natOf r[4]!
  let rows ← natOf r[6]!
  if d < e.getNat then throwErrorAt e "the table of rows has the depth {d}"
  let R ← tableOf d (← valOf r[2]!.constName!)
  -- the weight of a term at a seed is one, or the absolute value of its coefficient
  let κs ← R.mapM fun x => natOf x.getAppArgs[0]!
  let mut w : Array ℕ := Array.replicate rows 0
  let blocks := (← listOf r[10]!).toArray
  let mut info : Array (ℕ × ℕ × ℕ) := #[]
  for b in blocks do
    let mut n := 0
    let mut W := 0
    let mut top := 0
    for (L, m, P) in ← labsOf (← valOf b.constName!) do
      let mut x := (rows + 1) * 2 ^ 20
      let mut P := P
      for _ in [0:m] do
        x := x - (P % 2 ^ 44 + 1)
        P := P >>> 44
        let j := x / 2 ^ 20 - 1
        let (_, _, dg, a) := C.T[x % 2 ^ 20]!
        let a := (dg.map fun b => (digit κs[j]! b - 6).natAbs).getD a
        W := W + a
        w := w.modify j (· + a)
      n := n + m
      top := L
    info := info.push (n, W, top)
  let total := info.foldl (fun s u => s + u.1) 0
  -- the parts of the labels
  let N := mkConst ``Nat
  let tL := mkConst ``Labs
  let tS := mkApp (mkConst ``List [.zero]) tL
  let tP := mkApp2 (mkConst ``Prod [.zero, .zero]) N N
  let mut ps : Array Expr := #[]
  let mut l : Array Expr := #[]
  let mut n := 0
  let mut W := 0
  for ((m, a, top), b) in info.zip blocks do
    l := l.push b
    n := n + m
    W := W + a
    if total * (ps.size + 1) ≤ n * k.getNat then
      let q ← defE (F ++ .mkSimple s!"p{ps.size}") tS (listE tL l.toList)
      ps := ps.push (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) tS tP q (pairE N N (natE top)
        (natE W)))
      l := #[]
      W := 0
  -- the sums of the weights of the rows
  let step := 256 * 2 ^ (d - e.getNat)
  let ws := (List.range (2 ^ e.getNat + 1)).map fun i =>
    ((w.extract 0 (i * step)).foldl (· + ·) 0 : ℕ)
  addDef (F ++ `cuts) (mkConst ``SysRows.Cuts) (mkApp3 (mkConst ``SysRows.Cuts.mk)
    (listE (mkApp2 (mkConst ``Prod [.zero, .zero]) tS tP) ps.toList) (natE e.getNat) (natsE ws))
  -- the parts together are the list, which the kernel checks by evaluation
  let ls := mkConst r[10]!.constName!
  addDecl (forceExpose := false) <| .thmDecl
    { name := F ++ `cuts_ls, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) tS
        (mkProj ``SysRows 10 (mkProj ``SysCert 2 (mkConst F))) (partsE F),
      value := mkApp2 (mkConst ``Eq.refl [1]) tS ls }
  logInfo m!"{ps.size} parts of the labels, {(2 ^ e.getNat : ℕ)} parts of the rows, {total} places"

end QED.FourLoop.LoopB.NumberB.Text

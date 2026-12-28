/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelText
public meta import QED.FourLoop.LoopB.LabelText

/-!
# The tables of the certificates with a part of the moves

`system_tables_used V N P c mv labels r t₁ t₂ …` is `system_tables` with two additions. Nothing has
to be trusted here either: the kernel tests the tables with `SysTab.Ok`.

* The text `r` can have words `mk` with the numbers `k` of the moves which are used. Then `V` has
  the templates of these moves only. Without such words it has the templates of all moves of `mv`.
* Parts of the table `mv` can be definitions. The table `V.mv` is `mv` with the values of these
  definitions in place of their names. The two are equal by definition, so that a test of `mv` is
  also a test of `V.mv`.

The command calls `system_tables` for a table `V.used.mv`, which is `V.mv` without the other moves;
the remaining moves keep their numbers. The definitions `V.used.T` and so on are the tables of
terms and templates. `V` consists of them and of `V.mv`.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text

open Lean Elab Command
open QED.Algebra.RowCert.ByLabel
open QED.DimReg.GaussCert hiding natE intE listE prodE pairE
open QED.FourLoop.LoopB.Families

/-- The table of moves `e` with the values of the definitions in it. -/
partial def unfoldMoves (e : Expr) : CoreM Expr := do
  match e with
  | .mdata _ e => unfoldMoves e
  | .const c _ => if c == ``MTab.nil then return e else unfoldMoves (← valOf c)
  | _ => match e.getAppFnArgs with
    | (``MTab.nd, #[l, r]) => return mkApp2 (mkConst ``MTab.nd) (← unfoldMoves l) (← unfoldMoves r)
    | (``MTab.mp, _) => return e
    | _ => throwError "not a table of moves: {e}"

/-- The leaves of one change whose numbers satisfy `p`. -/
partial def usedLeaves (p : ℕ → Bool) (e : Expr) : Expr :=
  match e.getAppFnArgs with
  | (``LTab.leaf, _) => if p 0 then e else mkConst ``LTab.nil
  | (``LTab.nd, #[l, r]) => mkApp2 (mkConst ``LTab.nd) (usedLeaves (fun n => p (2 * n)) l)
      (usedLeaves (fun n => p (2 * n + 1)) r)
  | _ => e

/-- The moves whose numbers satisfy `p`. -/
partial def usedMoves (p : ℕ → Bool) (e : Expr) : Expr :=
  match e.getAppFnArgs with
  | (``MTab.nd, #[l, r]) => mkApp2 (mkConst ``MTab.nd) (usedMoves (fun n => p (2 * n)) l)
      (usedMoves (fun n => p (2 * n + 1)) r)
  | (``MTab.mp, #[M]) => .app (mkConst ``MTab.mp)
      (mkAppN M.getAppFn (M.getAppArgs.modify 5 (usedLeaves p)))
  | _ => e

/-- See the head of the file. -/
elab "system_tables_used " v:ident N:num W:num H:num D:num S:num c:num mv:ident ls:ident r:str
    ns:(ppSpace ident)* : command => do
  let V := (← getCurrNamespace) ++ v.getId
  let mvN ← liftCoreM <| realizeGlobalConstNoOverload mv
  let (mw, rw) := (words r.getString).partition (·.startsWith "m")
  let ks : Std.HashSet ℕ := .ofList (mw.map fun w => (w.drop 1).toNat!)
  liftCoreM do
    let e ← unfoldMoves (mkConst mvN)
    addDef (V ++ `mv) (mkConst ``MTab) e
    addDef (V ++ `used.mv) (mkConst ``MTab) (usedMoves (fun n => mw.isEmpty || ks.contains n) e)
    let n := (← leavesOf (← valOf (V ++ `used.mv))).length
    if !mw.isEmpty && n != ks.size then
      throwErrorAt r "{ks.size} moves are named, and {n} of them are in the table"
  let u := mkIdentFrom v (v.getId ++ `used)
  let m := mkIdentFrom v (rootNamespace ++ V ++ `used.mv)
  let t := Syntax.mkStrLit (" ".intercalate rw)
  elabCommand (← `(system_tables $u $N $W $H $D $S $c $m $ls $t $ns*))
  liftCoreM do
    let U := V ++ `used
    addDef V (mkConst ``SysTab) (mkAppN (mkConst ``SysTab.mk)
      ((← valOf U).getAppArgs.set! 3 (mkConst (V ++ `mv))))
    for n in [`sizes, `factors] do
      addDef (V ++ n) (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) (← valOf (U ++ n))

end QED.FourLoop.LoopB.NumberB.Text

end

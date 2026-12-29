/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.Common
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# Changes of the loop momenta from a text

The command `path_changes "…"` reads lines `M name la v li moves c0 D s,r,b,k …` as `path_common`
does, but no other lines. It writes the tree `changeTree` with the changes in the order of the lines
and the function `newChanges`, which gives the change with a number. The changes get no names of
their own.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- See the head of the file. -/
elab "path_changes " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut ms : Array Expr := #[]
  for l in s.getString.splitOn "\n" do
    match l.splitOn " " with
    | [""] => pure ()
    | "M" :: _ :: la :: v :: li :: pm :: c0 :: D :: t =>
      let p ← fields (semi pm) "," (q "DigitMoves" "z") fun
        | [m, d, u], e => return mkAppN (q "DigitMoves" "c") #[← lit m, ← lit d, ← lit u, e]
        | l, _ => bad l
      let e ← fields t "," (q "MoveTerms" "z") fun
        | [s, r, b, k], e => return (mkAppN (q "MoveTerms" "c")
            #[← bool s, ← lit r, ← lit b, ← lit k, e])
        | l, _ => bad l
      ms := ms.push (mkAppN (q "MomentumChange" "mk")
        #[← lit la, ← lit v, ← lit li, p, ← lit c0, ← lit D, e])
    | l => bad l
  let some d := ms[0]? | throwError "no changes"
  let T := F "MomentumChange"
  addDef (ns ++ `changeTree) (mkApp (F "LookupTree") T) (tree T ms 0 1)
  addDef (ns ++ `newChanges) (mkForall `i .default (mkConst ``Nat) T)
    (mkApp3 (q "LookupTree" "get") T d (mkConst (ns ++ `changeTree)))

end QED.FourLoop.GroupV.Path.Text

end

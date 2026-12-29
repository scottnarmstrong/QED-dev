/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.Common
public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The origin of the common relations from a text

The command `path_origins "…"` writes three trees with the same shape as the trees of
`path_common`. They say where each entry comes from, and `sources_of_tests` tests that this is so.
The lines are `T i j` (the relation of integration by parts with the derivative `i` and the vector
`j`), `T` alone (the relation "label minus the same label"), `M c w` (the change with the number `c`
in the list, applied to the numerators with the packed powers `w`) and `Z` (a zero sector). The
definitions are `templateOrigins`, `changeOrigins` and `zeroSectorOrigins`.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- See the head of the file. -/
elab "path_origins " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let nat := mkConst ``Nat
  let pair := mkApp2 (mkConst ``Prod [.zero, .zero]) nat nat
  let origin := mkApp (mkConst ``Option [.zero]) pair
  let unit := mkConst ``Unit
  let two (a b : String) : CoreM Expr :=
    return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) nat nat (← lit a) (← lit b)
  let mut ts : Array Expr := #[]
  let mut ms : Array Expr := #[]
  let mut zs : Array Expr := #[]
  for l in s.getString.splitOn "\n" do
    match l.splitOn " " with
    | [""] => pure ()
    | ["T"] => ts := ts.push (mkApp (mkConst ``Option.none [.zero]) pair)
    | ["T", i, j] => ts := ts.push (mkApp2 (mkConst ``Option.some [.zero]) pair (← two i j))
    | ["M", c, w] => ms := ms.push (← two c w)
    | ["Z"] => zs := zs.push (mkConst ``Unit.unit)
    | l => bad l
  for (n, t, a) in [(`templateOrigins, origin, ts), (`changeOrigins, pair, ms),
      (`zeroSectorOrigins, unit, zs)] do
    addDef (ns ++ n) (mkApp (F "LookupTree") t) (tree t a 0 1)

end QED.FourLoop.GroupV.Path.Text

end

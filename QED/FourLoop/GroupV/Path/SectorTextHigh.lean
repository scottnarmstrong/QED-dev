/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# The data of a sector with some relations for a separate test

The test `checkSource` allows powers up to 7 in the seed of a relation. The command
`path_sector_high "…"` reads the data of a sector in which some seeds have a higher power. It reads
the same lines as `path_sector` and one more, `H relations…`, which stands before the line `O` and
names these relations. The list `relations` is complete. The list `sources` has the meanings of the
other relations, part by part as in `relations`, and the list `highSources` has the meanings of the
relations in the line `H`, in the order of `relations`. For each entry of `highSources` the list
`highGaps` has the number of the other relations between it and the entry before it, and for the
first one the number of the other relations before it.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.Text

open Lean Elab Command

/-- See the head of the file. -/
elab "path_sector_high " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut S : State := {}
  let mut high : Std.HashSet String := {}
  let mut order : Array String := #[]
  for l in entries s.getString do
    match l.splitOn " " with
    | "H" :: rs => high := high.insertMany rs
    | "O" :: rs =>
      order := rs.toArray
      S ← relationLine ns S ("O" :: rs)
    | w => S ← relationLine ns S w
  unless S.groups.isEmpty do throwError "values without a label"
  unless high.all order.contains do throwError "the line H names an unknown relation"
  let T := F "RelationSource"
  let mut parts : Array Expr := #[]
  let mut hs : Array Expr := #[]
  let mut gaps : Array Expr := #[]
  let mut gap := 0
  for i in [0:(order.size + 199) / 200] do
    let mut a : Array Expr := #[]
    for r in order.extract (200 * i) (200 * i + 200) do
      let some m := S.meanings[r]? | throwError "no meaning of {r}"
      if high.contains r then
        hs := hs.push m
        gaps := gaps.push (mkRawNatLit gap)
        gap := 0
      else
        a := a.push m
        gap := gap + 1
    let n := ns ++ `sources ++ .mkSimple s!"part{i}"
    addDef n (listType T) (listOf T a)
    parts := parts.push (mkConst n)
  addDef (ns ++ `laneTable) (listType (mkConst ``Nat)) (listOf (mkConst ``Nat) S.lanes)
  many (ns ++ `relations) (F "Relation") S.relations
  addDef (ns ++ `sources) (listType (listType T)) (listOf (listType T) parts)
  addDef (ns ++ `highSources) (listType T) (listOf T hs)
  addDef (ns ++ `highGaps) (listType (mkConst ``Nat)) (listOf (mkConst ``Nat) gaps)
  many (ns ++ `storedLabels) (F "StoredLabel") S.stored

end QED.FourLoop.GroupV.Path.Text

end

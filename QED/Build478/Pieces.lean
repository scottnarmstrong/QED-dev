/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.Build478.ReaderB

/-!
# Reading tables and pieces of a sector
-/

public meta section

namespace QED.FourLoop.GroupV.Path.FastB
open Lean Elab Command Text

private def joinedRecords (str : TSyntax `str) : List String :=
  ((String.join (str.getString.splitOn "\n|")).splitOn "\n").filter (!·.isEmpty)

/-- Read the parameters and column keys, and name shared cofactor expressions. -/
elab "sector_header " str:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut s : Text.State := {}
  for line in joinedRecords str do
    let fields := line.splitOn " "
    s ← match fields with
      | "i" :: name :: _ => bindRecord ns s fields name "Cofactor"
      | "j" :: name :: _ => bindRecord ns s fields name "Cofactor"
      | _ => one ns s fields
  unless s.lanes.isEmpty do
    addDef (ns ++ `laneTable) (listType (mkConst ``Nat)) (listOf (mkConst ``Nat) s.lanes)

/-- Read a consecutive part of the stored labels or the rows and their sources. -/
elab "sector_piece " str:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut s : Text.State := {}
  for line in joinedRecords str do
    let fields := line.splitOn " "
    let t ← match fields with
      | ["k", name, _] => bindRecord ns s fields name "ShortPoly"
      | _ => relationLine ns s fields
    match fields with
    | "q" :: r :: _ =>
      let some value := t.meanings[r]? | throwError "missing source {r}"
      addDef (ns ++ .mkSimple ("source_" ++ r)) (F "RelationSource") value
      s := { t with meanings := {} }
    | ["t", label, _] =>
      let some value := t.stored.back? | throwError "missing stored label {label}"
      addDef (ns ++ .mkSimple ("stored_" ++ (label.splitOn ".").getLast!)) (F "StoredLabel") value
      s := { t with stored := #[] }
    | _ => s := t
  unless s.groups.isEmpty do throwError "unfinished stored label"

private def literalName (ns : Name) (x : String) : Expr :=
  mkConst (ns ++ .mkSimple x)

/-- Collect the ordered relation, source and stored-label lists. -/
elab "sector_lists " str:str : command => liftCoreM do
  let ns ← getCurrNamespace
  for line in joinedRecords str do
    match line.splitOn " " with
    | "R" :: names => many (ns ++ `relations) (F "Relation") (names.toArray.map (literalName ns))
    | "Q" :: names =>
      many (ns ++ `sources) (F "RelationSource") (names.toArray.map (literalName ns))
    | "S" :: names =>
      many (ns ++ `storedLabels) (F "StoredLabel") (names.toArray.map (literalName ns))
    | "H" :: names =>
      addDef (ns ++ `highSources) (listType (F "RelationSource"))
        (listOf (F "RelationSource") (names.toArray.map (literalName ns)))
    | "D" :: numbers =>
      addDef (ns ++ `highGaps) (listType (mkConst ``Nat))
        (listOf (mkConst ``Nat) (← numbers.toArray.mapM lit))
    | _ => throwError "unknown list record {line}"

end QED.FourLoop.GroupV.Path.FastB

end

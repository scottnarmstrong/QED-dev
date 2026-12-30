/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.FourLoop.GroupV.Path.SectorText

/-!
# Sector data with named common expressions

A continued record starts its next line with a vertical bar. The constructor terms
for large blocks and powers have names so that a list of lanes refers to each by name.
-/

public meta section

namespace QED.FourLoop.GroupV.Path.FastB

open Lean Elab Command Text

/-- A line starts a record unless its first character is a vertical bar. -/
def records (s : TSyntax `str) : List String :=
  ((s.getString.replace "\n|" "").splitOn "\n").filter (!·.isEmpty)

/-- Materialize an expression of the sector reader as a named definition. -/
def bindRecord (ns : Name) (s : Text.State) (l : List String) (name type : String) :
    CoreM Text.State := do
  let t ← relationLine ns s l
  s.decl ns name type (← t.const ns name)

/-- Record a block, a power, a cofactor, or an ordinary sector record. -/
def one (ns : Name) (s : Text.State) (l : List String) : CoreM Text.State := do
  match l with
  | "u" :: n :: _ => bindRecord ns s l n "DigitBlock"
  | "w" :: n :: _ => bindRecord ns s l n "FactorPower"
  | _ => relationLine ns s l

/-- Read packed numerators and their column keys. -/
elab "fast_blocks " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut S : Text.State := {}
  for l in records s do
    S ← valueLine ns S (l.splitOn " ")

/-- Read coefficients, a recovery schedule, the relations and their sources. -/
elab "fast_sector " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut S : Text.State := {}
  for l in records s do
    S ← one ns S (l.splitOn " ")
  unless S.groups.isEmpty do throwError "unassigned groups"
  addDef (ns ++ `laneTable) (listType (mkConst ``Nat)) (listOf (mkConst ``Nat) S.lanes)
  many (ns ++ `relations) (F "Relation") S.relations
  many (ns ++ `sources) (F "RelationSource") S.sources
  many (ns ++ `storedLabels) (F "StoredLabel") S.stored

/-- Read the common table of factors, relations, changes and zero sectors. -/
macro "fast_common " s:str : command =>
  `(path_common $(⟨Syntax.mkStrLit (s.getString.replace "\n|" "")⟩))

end QED.FourLoop.GroupV.Path.FastB

end

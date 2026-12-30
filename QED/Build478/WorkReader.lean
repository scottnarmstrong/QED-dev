/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import QED.Build478.ReaderB

/-!
# A reader for continued column records
-/

public meta section
namespace QED.FourLoop.GroupV.Path.FastB

open Lean Elab Command Text

/-- Read column records, joining the pieces of the long numbers before splitting words. -/
elab "fast_values " s:str : command => liftCoreM do
  let ns ← getCurrNamespace
  let mut S : Text.State := {}
  let raw := String.join (s.getString.splitOn "\n|")
  for l in raw.splitOn "\n" do
    unless l.isEmpty do
      S ← valueLine ns S (l.splitOn " ")

end QED.FourLoop.GroupV.Path.FastB
end

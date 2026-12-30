/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public meta import Lean.Elab.Command

/-!
# Process accounting at module boundaries
-/

public meta section

namespace QED.FourLoop.GroupV.Path.FormC.UpperA.Input

open Lean Elab Command

/-- Report process user and system ticks with a stage name. -/
elab "ua_mark " msg:str : command => do
  let s ← IO.FS.readFile "/proc/self/stat"
  let xs := s.splitOn " "
  IO.eprintln s!"{msg.getString} {xs[13]!} {xs[14]!}"
  (← IO.getStderr).flush
  IO.FS.withFile "live.log" .append fun f => do
    f.putStrLn s!"{msg.getString} {xs[13]!} {xs[14]!}"

end QED.FourLoop.GroupV.Path.FormC.UpperA.Input

end

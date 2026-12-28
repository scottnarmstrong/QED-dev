/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelShortText
public import QED.FourLoop.LoopB.LabelHigherText
public meta import QED.FourLoop.LoopB.LabelShortText
public meta import QED.FourLoop.LoopB.LabelHigherText

/-!
# Texts of certificates with short seeds

The seeds of a certificate stand in increasing order in its text. The commands of this file read a
text in which each seed is given by its difference to the seed before.

* `system_rows_diff V s`, `system_rows_short_diff V s`, `system_rows_orders_diff V n k s`: write the
  seeds in full and call `system_rows V`, `system_rows_short V`, `system_rows_orders V n k`.

The text `s` differs from that of these commands only in the words for the seeds, which are the
words with a colon at the end behind the first semicolon. Such a word is the difference to the seed
before, or to zero for the first seed, as a number with the base 64 without a sign. The digits are
those of `system_rows_short`. A difference has to be positive.

As for the other commands, nothing here is trusted: the kernel tests the finished table.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text

open Lean Elab Command

/-- The number with the base 64, or nothing if there is another character. -/
def seedOf (w : String) : Option ℕ :=
  if w.isEmpty || !w.toList.all fun c => c.isAlphanum || c == '_' || c == '.' then none
  else some (w.toList.foldl (fun n c => 64 * n + digitOf c) 0)

/-- The words with the seeds in full. -/
def fullSeeds (ws : List String) : Except String (List String) := do
  let mut out : Array String := #[]
  let mut last := 0
  let mut part := 0
  for w in ws do
    if w == ";" then
      part := part + 1
      out := out.push w
    else if part == 1 && w.endsWith ":" && !w.startsWith "@" then
      let some n := seedOf (w.dropEnd 1).toString | throw s!"wrong seed {w}"
      if n = 0 then throw s!"a seed stands twice: {w}"
      last := last + n
      out := out.push (String.ofList (Nat.toDigits 16 last) ++ ":")
    else out := out.push w
  return out.toList

/-- The words of the text with the seeds in full. -/
def fullWords (s : TSyntax `str) : CoreM (List String) := do
  match fullSeeds (words s.getString) with
  | .ok ws => return ws
  | .error e => throwErrorAt s e

/-- See the head of the file. -/
elab "system_rows_diff " v:ident s:str : command => liftCoreM do
  certOf v (← fullWords s) fun w p => packPol w (polyOf p)

/-- See the head of the file. -/
elab "system_rows_short_diff " v:ident s:str : command => liftCoreM do
  shortCert v s (← fullWords s)

/-- See the head of the file. -/
elab "system_rows_orders_diff " v:ident n:num k:num s:str : command => do
  let t := Syntax.mkStrLit (" ".intercalate (← liftCoreM (fullWords s)))
  elabCommand (← `(system_rows_orders $v $n $k $t))

end QED.FourLoop.LoopB.NumberB.Text

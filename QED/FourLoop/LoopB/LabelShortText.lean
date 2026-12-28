/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelText
public meta import QED.FourLoop.LoopB.LabelText

/-!
# A shorter text for certificates of high degree

The multipliers of a long certificate are often multiples of the same polynomials, and these have
common factors. The command of this file reads a text which uses this.

* `system_rows_short V s`: writes the text `s` in the form of `system_rows` and calls
  `system_rows V` with it.

The words of the text `s` are those of `system_rows`, with these additions. Here a number has the
digits `0`, …, `9`, `A`, …, `Z`, `a`, …, `z`, `_`, `.` for `0`, …, `63`, the highest one first, and
a sign `-` in front if it is negative; a missing number is zero.
* `*a,b,c` is the next factor `f_j = a + b x + c x²`.
* `@e:a,b,c` is the next polynomial `g_n`, the product of `a + b x + c x²` and of all `f_j ^ e_j`,
  where `e` has one digit `e_j` for each factor.
* `r=kc@n` stands for the word `r=p` with `p = c x ^ k g_n`; here `k` is one digit, and `n` counts
  from zero.

As for `system_rows`, nothing here is trusted: the kernel tests the finished table.
-/

public meta section

namespace QED.FourLoop.LoopB.NumberB.Text

open Lean Elab Command
open QED.Algebra.RowCert.ByLabel

/-- The value of a digit. -/
def digitOf (c : Char) : ℕ :=
  if c.isDigit then c.toNat - 48 else if c.isUpper then c.toNat - 55 else
    if c.isLower then c.toNat - 61 else if c = '_' then 62 else 63

/-- The value of a number with the base 64. -/
def numOf (w : String) : ℤ :=
  let v (l : List Char) : ℤ := ((l.foldl (fun n c => 64 * n + digitOf c) 0 : ℕ) : ℤ)
  match w.toList with
  | '-' :: l => -v l
  | l => v l

/-- A polynomial from the text of its coefficients, with the base 64. -/
def polyShort (w : String) : Pol := ((w.splitOn ",").map numOf).toArray

/-- The product of two polynomials. -/
def mulPol (p q : Pol) : Pol := Id.run do
  let mut r : Pol := .replicate (p.size + q.size - 1) 0
  for i in [0:p.size] do
    for j in [0:q.size] do
      r := r.modify (i + j) (· + p[i]! * q[j]!)
  return r

/-- The words for `system_rows` from the words of a short text. -/
def longWords (ws : List String) : Except String (Array String) := do
  let mut fs : Array Pol := #[]
  let mut gs : Array Pol := #[]
  let mut out : Array String := #[]
  for w in ws do
    if w.startsWith "*" then fs := fs.push (polyShort (w.drop 1).toString)
    else if w.startsWith "@" then
      let [e, p] := (w.drop 1).toString.splitOn ":" | throw s!"wrong word {w}"
      if e.length ≠ fs.size then throw s!"wrong number of factors in {w}"
      let mut q := polyShort p
      for (c, f) in e.toList.zip fs.toList do
        for _ in [0:digitOf c] do q := mulPol q f
      gs := gs.push q
    else match w.splitOn "@" with
      | [_] => out := out.push w
      | [a, n] =>
        let [r, u] := a.splitOn "=" | throw s!"wrong word {w}"
        let k :: c := u.toList | throw s!"wrong word {w}"
        let some g := gs[(numOf n).toNat]? | throw s!"no polynomial for {w}"
        let c := numOf (String.ofList c)
        let p := List.replicate (digitOf k) "" ++ g.toList.map fun a => toString (c * a)
        out := out.push (r ++ "=" ++ ",".intercalate p)
      | _ => throw s!"wrong word {w}"
  return out

/-- See the head of the file. -/
elab "system_rows_short " v:ident s:str : command => do
  match longWords (words s.getString) with
  | .ok ws => elabCommand (← `(system_rows $v $(Syntax.mkStrLit (" ".intercalate ws.toList))))
  | .error e => throwErrorAt s e

end QED.FourLoop.LoopB.NumberB.Text

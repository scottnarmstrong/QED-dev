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

/-- The words without the factors and polynomials, and the function which gives the value at
`2 ^ w` of a multiplier. The value of a product is the product of the values. -/
def shortWords (w : ℕ) (ws : List String) : Except String (List String × (String → ℤ)) := do
  let val (p : String) : ℤ := packPol w ((p.splitOn ",").map numOf).toArray
  let mut fs : Array ℤ := #[]
  let mut gs : Array ℤ := #[]
  let mut out : Array String := #[]
  for u in ws do
    if u.startsWith "*" then fs := fs.push (val (u.drop 1).toString)
    else if u.startsWith "@" then
      let [e, p] := (u.drop 1).toString.splitOn ":" | throw s!"wrong word {u}"
      if e.length ≠ fs.size then throw s!"wrong number of factors in {u}"
      let mut q := val p
      for (c, f) in e.toList.zip fs.toList do q := q * f ^ digitOf c
      gs := gs.push q
    else out := out.push u
  let gs' := gs
  return (out.toList, fun p => match p.splitOn "@" with
    | [a, n] => match a.toList with
      | k :: c => numOf (String.ofList c) * 2 ^ (w * digitOf k) * gs'[(numOf n).toNat]!
      | [] => 0
    | _ => packPol w (polyOf p))

/-- The certificate from the words of a short text. -/
def shortCert (v : Ident) (s : TSyntax `str) (ws : List String) : CoreM Unit := do
  let C ← tabOf (← realizeGlobalConstNoOverload v)
  match shortWords C.w ws with
  | .ok (ws, val) => certOf v ws fun _ => val
  | .error e => throwErrorAt s e

/-- See the head of the file. -/
elab "system_rows_short " v:ident s:str : command =>
  liftCoreM <| shortCert v s (words s.getString)

end QED.FourLoop.LoopB.NumberB.Text

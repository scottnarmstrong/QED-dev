/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1PStepSound
public import QED.ThreeLoopE.SetEI1TabWA
public import QED.Polylog.PVGlueSym

/-!
# The exchange of `t` and `p` in `i1uF` at fixed `q`: tables

On the ray `p = v / t`, `t → ∞`, only the two parts `i1uWords3` and `i1uWords5` of `i1uF` survive.
A word is there a sum of products of a word in `v` with the letters `0`, `1`, `q / (q + 1)`, a word
in `q` with the letters `0`, `1`, a power of `log t` and a word at infinity (`h6Cuts`). `h6In` is
the sum of the moments of these terms; the check by the kernel compares it with `i1TabS1`.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- Letters in `v = p t`: `0`, `1`, `q / (q + 1)`. -/
def h6CodeP : ℕ → Option ℕ
  | 2 => some 0
  | 6 => some 1
  | 7 => some 2
  | 8 => some 1
  | _ => none

/-- Letters in `q` at `t = ∞`. -/
def h6CodeQ : ℕ → Option ℕ
  | 0 => some 0
  | 3 => some 1
  | 5 => some 1
  | 7 => some 0
  | 8 => some 1
  | _ => none

/-- The terms of a word on the ray, outermost letter first: the word in `v`, the power of
`-log t`, the word in `q`, the power of `log t`, the word at infinity. -/
def h6Cuts (w : List ℕ) : List (List ℕ × ℕ × List ℕ × ℕ × List ℕ) :=
  (wordCuts h6CodeP w).flatMap fun u => (splits u.1).flatMap fun s =>
    if s.2.all (Nat.beq 0) then (wordCuts h6CodeQ u.2).flatMap fun v =>
      (wordTrans i1uCodeT v.2).flatMap fun x => (splits x).map fun r =>
        (s.1, s.2.length, v.1, r.1.length, r.2)
    else []

/-- The coefficient of a term. -/
def h6Cst (a : List ℕ × ℤ × ℤ × ℤ) : List (ℤ × List (List ℕ)) :=
  [(a.2.1, []), (a.2.2.1, [[0, 1]]), (a.2.2.2, [[0, 1, 1]])]

/-- The moments of a list of terms, for a prefactor that is a sum of kernels. -/
def h6Mom (H : List (ℕ × ℤ)) (L : List (List ℕ × ℤ × ℤ × ℤ)) : MwordTable.Input :=
  L.flatMap fun a => (h6Cuts a.1.reverse).flatMap fun c =>
    (HPL.shuffle (List.replicate (c.2.1 + c.2.2.2.1 + 1) 0) c.1).flatMap fun z =>
      H.flatMap fun h => (h6Cst a).map fun b =>
        ([h.2 * ((-1) ^ c.2.1 * ((c.2.1 + c.2.2.2.1).choose c.2.1 : ℤ)) * b.1],
          (h.1 :: z) :: c.2.2.2.2 :: b.2, c.2.2.1)

/-- Twice the correction. -/
def h6In : MwordTable.Input := h6Mom [(0, 1), (2, -1)] i1uWords3 ++ h6Mom [(2, 1)] i1uWords5

/-- The letters `0`, `1`, `q / (q + 1)` as functions of `q`. -/
def h6Tab : MwordTable where
  gaps := [(0, 1, []), (0, 2, [(0, 1), (1, -1)]), (1, 2, [(1, -1)])]
  lead := [(0, 0), (0, 1), (1, 1)]
  scales := [0, 1]
  atoms := i1pTabT.atoms

/-- `4 * i1TabS1`; the last three terms are the constant `31 / 5 * ζ(2) ^ 2`. -/
def h6Out : MwordSum :=
  i1TabWordsS1.flatMap (fun a => (h6Cst a).map fun b => (a.1 :: b.2, [b.1])) ++
    [([[], [0, 0, 1, 0]], [2]), ([[], [0, 1], [0, 1]], [2]), ([[], [0, 1, 0, 0]], [4])]

theorem h6_check : (h6Tab.ok && h6Tab.okInput h6In &&
    equal (mul [([[]], [2])] (h6Tab.expand h6In)) h6Out) = true := by decide +kernel

/-- The powers of `log t` are at most `2`. -/
def h6Small (L : List (List ℕ × ℤ × ℤ × ℤ)) : Bool :=
  L.all fun a => (h6Cuts a.1.reverse).all fun c => Nat.blt (c.2.1 + c.2.2.2.1) 3

theorem h6_small₃ : h6Small i1uWords3 = true := by decide +kernel

theorem h6_small₅ : h6Small i1uWords5 = true := by decide +kernel

end QED.ThreeLoopE

end

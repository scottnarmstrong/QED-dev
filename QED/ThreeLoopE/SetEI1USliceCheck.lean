/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordChain
public import QED.ThreeLoopE.SetEI1USliceFamily

/-!
# The kernel check for the slice

`slRaw` is computed by the kernel from the table `slWords` of the integrand: every word is cut
along the path `(g, s, u)`, the part in `u` is replaced by its value `slJ` at infinity against the
pole `a`, and the part in `g` by words at infinity. `sl_check` expands the result in `s` and then
in `g` and compares it with the 173 terms `slValue`.
-/

@[expose] public section

open QED.Polylog QED.Polylog.MwordSum

namespace QED.ThreeLoopE

/-- The poles in `u` of the letters, as numbered letters of `slLet`. -/
def slCodeU : ℕ → List ℕ
  | 8 => [0] | 9 => [17] | 10 => [18] | 11 => [19] | _ => []

/-- The poles in `s` at `u = 0`, as numbers of kernels. -/
def slCodeS : ℕ → List ℕ
  | 1 => [0] | 4 => [1] | 5 => [2] | 6 => [3] | 7 => [4] | 9 => [0] | 10 => [0] | 11 => [4]
  | _ => []

/-- The poles in `g` at `u = s = 0`; `z`, `o`, `h` stand for `0`, `1`, `1/2`. -/
def slCodeG (z o h : ℕ) : ℕ → List ℕ
  | 0 => [z] | 2 => [o] | 3 => [h] | 4 => [o] | 5 => [h, o] | 6 => [h] | 7 => [o, o]
  | 9 => [z, z, z, z] | 10 => [z, z] | 11 => [o, o] | _ => []

/-- The principal value of a word in `u` divided by `u - a`. -/
def slJ (x : List ℕ) : WordSum :=
  symPrune 1 (symGlue slRootB (fun v => symPrune 1 (symGlue slRootA symInf v)) (16 :: x))

/-- A word in `s` times products of words at infinity, as a formal sum. -/
def slTerm (m : ℤ) (y : List ℕ) (S : WordSum) : MwordSum :=
  S.map fun t => (y :: t.2.foldr insAtom [], [m * t.1])

/-- The value as a formal sum in words at infinity. -/
def slRaw : MwordSum :=
  slWords.flatMap fun a => (splits a.1.reverse).flatMap fun p =>
    (pathWords slCodeU p.1).flatMap fun x => (splits p.2).flatMap fun q =>
      (pathWords slCodeS q.1).flatMap fun y => (pathWords (slCodeG 0 1 23) q.2).flatMap fun z =>
        slTerm (-a.2) y (symMul (symPrune 1 (symAt slRootG z)) (slJ x))

/-- A formal sum as an input for the expansion. -/
def slInput (S : MwordSum) : MwordTable.Input := S.map fun p => (p.2, p.1.tail, p.1.headD [])

/-- The 173 terms. -/
def slTarget : MwordTarget :=
  slValue.flatMap fun a => (splits a.1.reverse).flatMap fun q =>
    (pathWords slCodeS q.1).flatMap fun y => (pathWords (slCodeG 0 1 2) q.2).flatMap fun z =>
      [([], y, ([z], [a.2.1])), ([], y, ([z, [0, 1]], [a.2.2]))]

/-- The words in `u` that occur. -/
def slX : List (List ℕ) :=
  [[], [0], [17], [18], [19], [17, 18], [19, 17], [18, 17], [0, 18]]

theorem slX_mem : (slWords.all fun a => (splits a.1.reverse).all fun p =>
    (pathWords slCodeU p.1).all fun x => slX.contains x) = true := by decide +kernel

theorem slG_mem : (slWords.all fun a => (splits a.1.reverse).all fun p =>
    (splits p.2).all fun q => (pathWords (slCodeG 0 1 23) q.2).all fun z =>
      z.all fun i => [0, 1, 23].contains i) = true := by decide +kernel

theorem sl_check : (forceSum (collect slRaw) fun S =>
    mwordChain₂ slTabS slTabG slV (slInput S) slTarget) = true := by decide +kernel

end QED.ThreeLoopE

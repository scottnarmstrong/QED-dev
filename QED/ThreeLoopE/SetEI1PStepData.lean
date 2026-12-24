/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVGlueSym
public import QED.ThreeLoopE.SetEI1S2Data
public import QED.ThreeLoopE.SetEI1UStepWords

/-!
# The `p` step on side A: tables and the check

After the integration in `p` the 279 terms of `i1uF` are sums of words at infinity in the letters
`0, 1, ρ = q / m, 1 / (t + 1), q / ((q + 1) (t + 1)), m / ((q + 1) (t + 1) ^ 2), t` with
`m = q t + q + t`, times one of the prefactors `1 / (t + 1)`, `t / (t + 1)`, `q / m`. The five parts
are added before anything is expanded: single terms contain the difference of the letters `2` and
`5`, which changes sign, and it cancels in the sum. `i1p_check b` compares the coefficient of the
prefactor `b` with that in the 201 terms of `s2F`, everything multiplied by `6`.
-/

@[expose] public section

namespace QED.ThreeLoopE

open QED.Polylog QED.Polylog.MwordSum

/-- Table for the letters in `q`. -/
def i1pTabQ : MwordTable where
  gaps := [(0, 1, []), (0, 2, [(0, 1), (2, -1)]), (0, 3, []), (0, 4, [(0, 1), (1, -1)]), (0, 5,
    [(1, -1), (2, 1)]), (0, 6, []), (1, 2, [(1, 1), (2, -1)]), (1, 3, []), (2, 3, [(2, -1)]), (2,
    4, [(0, 1), (1, -1), (2, -1)]), (3, 4, [(1, -1)]), (3, 5, [(1, -1)]), (4, 5, [(1, -1)])]
  lead := [(0, 0), (0, 1), (1, 3), (0, 4), (1, 4), (0, 5), (0, 2)]
  scales := [0, 1]
  atoms := []

/-- Table for the letters in `t`; the limit letters are `0` and `1`. -/
def i1pTabT : MwordTable where
  gaps := [(0, 1, []), (0, 2, [(0, 1)]), (0, 3, [(0, -1)]), (0, 4, [(1, -1)]), (0, 5, [(0, 1), (1,
    -2)]), (1, 4, [(0, 1), (1, -1)]), (3, 4, [(0, -1), (1, -1)]), (4, 5, [(1, -2)])]
  lead := [(0, 0), (0, 1), (1, 1), (-1, 1), (0, 1), (1, 1)]
  scales := [-1, 0, 1]
  atoms := ([0, 0, 1], []) :: ([0, 1, 0], []) :: ([1, 0, 0], []) :: i1uTabT.atoms

/-- The words in `q` that occur. -/
def i1pV : List (List ℕ) :=
  [[], [0], [1], [2], [0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1]]

/-- One word at infinity. -/
def i1pAt (c : ℤ) (w : List ℕ) : MwordSum := if c = 0 then [] else [([[], w], [c])]

/-- An integer. -/
def i1pInt (c : ℤ) : MwordSum := if c = 0 then [] else [([[]], [c])]

/-- The product, not collected; the second factor is evaluated only once. -/
def i1pMul (S T : MwordSum) : MwordSum :=
  match S with
  | [] => []
  | p :: S => forceSum T fun T => mulAll (p :: S) T

/-- The letters in `p` as letters in `q`. -/
def i1pLet : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | _ => 5

/-- `q t / ((t + 1) m ^ 2 (ρ - x))` for the letter `x`, in the basis of the prefactors. -/
def i1pCoef : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, 2 => -1
  | 3, 2 => -1
  | 4, 0 => 1
  | 4, 1 => 1
  | 4, 2 => -1
  | _, _ => 0

/-- The double pole. -/
def i1pDouble (b : ℕ) : List ℕ → MwordSum
  | [] => i1pInt (i1pCoef 0 b)
  | x :: v => i1pAt (i1pCoef x b) (x :: v) ++ i1pAt (-i1pCoef x b) (2 :: v)

/-- The coefficient of the prefactor `b` in the integral over `p` of a word in the part `k`. -/
def i1pRow (k b : ℕ) (u : List ℕ) : MwordSum :=
  match k with
  | 1 => if b = 0 then i1pAt 1 (0 :: u) ++ i1pAt (-1) (2 :: u) else []
  | 2 => i1pDouble b u
  | 3 => if b = 1 then i1pAt 1 (0 :: u) ++ i1pAt (-1) (2 :: u) else []
  | 4 => if b = 2 then i1pAt 1 (2 :: u) else []
  | _ => i1pAt (i1pCoef 4 b) (2 :: u) ++ i1pMul (i1pInt (-1)) (i1pDouble b u)

/-- The words of `mwordMoeb`, with `μ` for the letters. -/
def i1pMoeb (μ : ℕ → ℕ) : List ℕ → List (ℤ × List ℕ)
  | [] => [(1, [])]
  | c :: w => (i1pMoeb μ w).map (fun p => (p.1, μ c :: p.2)) ++
      (i1pMoeb μ w).map fun p => (-p.1, 1 :: p.2)

/-- `6 log t ^ n / n!` for `n ≤ 3`. -/
def i1pLog : ℕ → MwordSum
  | 0 => i1pInt 6
  | 1 => [([[], [6]], [-6])]
  | 2 => [([[], [6], [6]], [3])]
  | _ => [([[], [6], [6], [6]], [-1])]

/-- `6` times a word at the point `t`. -/
def i1pFin (μ : ℕ → ℕ) (w : List ℕ) : MwordSum :=
  (splits w).flatMap fun p => if p.2.all (Nat.beq 0) then
    i1pMul ((i1pMoeb μ p.1).flatMap fun a => if a.2 = [] then i1pInt a.1 else i1pAt a.1 a.2)
      (i1pLog p.2.length) else []

/-- The coefficient of a term. -/
def i1pCst (a : List ℕ × ℤ × ℤ × ℤ) : MwordSum :=
  i1pInt a.2.1 ++ (i1pAt a.2.2.1 [0, 1] ++ i1pAt a.2.2.2 [0, 1, 1])

/-- `t`-letters of `i1uF` after `mwordMoeb`. -/
def i1pLetT : ℕ → ℕ
  | 0 => 0
  | _ => 3

/-- `6` times the part of a word in `q` and `t`. -/
def i1pRest (w : List ℕ) : MwordSum :=
  (wordCuts i1uCodeQ w).flatMap fun v => i1pMul [([v.1], [1])]
    ((wordTrans i1uCodeT v.2).flatMap (i1pFin i1pLetT))

/-- A list of terms, integrated over `p`. -/
def i1pLeft (k b : ℕ) (L : List (List ℕ × ℤ × ℤ × ℤ)) : MwordSum :=
  L.flatMap fun a => (wordCuts i1uCodeP a.1.reverse).flatMap fun u =>
    i1pMul (i1pRow k b (u.1.map i1pLet)) (i1pMul (i1pCst a) (i1pRest u.2))

/-- The letters of `s2InT`. -/
def i1pCodeT : ℕ → Option ℕ
  | 0 => some 0
  | 2 => some 1
  | 4 => some 2
  | _ => none

/-- The letters of `s2InQ`. -/
def i1pCodeQ : ℕ → Option ℕ
  | 1 => some 0
  | 3 => some 1
  | 4 => some 0
  | _ => none

/-- `t`-letters of `s2F` after `mwordMoeb`. -/
def i1pLetS : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | _ => 2

/-- `6 e` times a list of terms of `s2F`. -/
def i1pRight (e : ℤ) (L : List (List ℕ × ℤ × ℤ × ℤ)) : MwordSum :=
  L.flatMap fun a => (wordCuts i1pCodeT a.1.reverse).flatMap fun u =>
    i1pMul (i1pInt e) (i1pMul (i1pCst a) (i1pMul (i1pFin i1pLetS u.1)
      ((wordTrans i1pCodeQ u.2).flatMap fun v => [([v], [1])])))

/-- All terms with the prefactor `b`, the 201 terms subtracted. -/
def i1pAll (b : ℕ) : MwordSum :=
  i1pLeft 1 b i1uWords1 ++ (i1pLeft 2 b i1uWords2 ++ (i1pLeft 3 b i1uWords3 ++
    (i1pLeft 4 b i1uWords4 ++ (i1pLeft 5 b i1uWords5 ++
      (i1pRight (-i1pCoef 0 b) s2WordsA ++ (i1pRight (if b = 2 then -1 else 0) s2WordsB ++
        i1pRight (if b = 1 then -1 else 0) s2WordsC))))))

/-- A sum as the input of a table. -/
def i1pInput (S : MwordSum) : MwordTable.Input := S.map fun p => (p.2, p.1.tail, p.1.headD [])

/-- The check for the prefactor `b`. -/
def i1pCheck (b : ℕ) : Bool :=
  forceSum (collect (i1pAll b)) fun S => mwordChain₂ i1pTabQ i1pTabT i1pV (i1pInput S) []

theorem i1p_check₀ : i1pCheck 0 = true := by decide +kernel

theorem i1p_check₁ : i1pCheck 1 = true := by decide +kernel

theorem i1p_check₂ : i1pCheck 2 = true := by decide +kernel

end QED.ThreeLoopE

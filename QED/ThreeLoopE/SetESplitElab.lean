/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRElab
public import QED.ThreeLoopE.SetESplitDefs

/-!
# The numerators of a split, computed at elaboration

`rdNum` reads the numerator of a term of a `ThmR.Data`, `symb` writes it in the symbols of a split,
and `row` takes the coefficient of one monomial of the one-loop block, in the atoms of the massive
two-loop block, divided by a polynomial in `d / 2`.

Nothing here is trusted: the numerators are literals, and the kernel checks the split.
-/

public section

namespace QED.ThreeLoopE.Engine.El

open Lean Meta ThmR.El

/-- A natural number literal. -/
def rdN (e : Expr) : MetaM ℕ :=
  match e.nat? <|> e.rawNatLit? with | some n => pure n | _ => throwError "nat {e}"

/-- The numerator of a term of the data. -/
def rdNum (e : Expr) : MetaM (List (List ℤ × List (ℕ × ℕ))) :=
  rdL (fun e => match e.getAppArgs with
    | #[_, _, a, b] => return (← rdL rdZ a, ← rdL (fun e => match e.getAppArgs with
      | #[_, _, x, y] => return (← rdN x, ← rdN y)
      | _ => throwError "pair {e}") b)
    | _ => throwError "pair {e}") e

/-- A polynomial. -/
def rdPoly (e : Expr) : MetaM CPoly :=
  rdL (fun e => match e.getAppArgs with
    | #[_, _, a, b] => return (← rdL rdN a, ← rdZ b)
    | _ => throwError "pair {e}") e

/-- The atoms of the data in the symbols. -/
def rdReps (e : Expr) : MetaM (List (ℕ × CPoly)) :=
  rdL (fun e => match e.getAppArgs with
    | #[_, _, a, b] => return (← rdN a, ← rdPoly b)
    | _ => throwError "pair {e}") e

/-- Polynomials with integer coefficients. -/
abbrev Hp := Std.HashMap (List ℕ) ℤ

/-- Add a term. -/
def adH (r : Hp) (m : List ℕ) (c : ℤ) : Hp := r.insert m (r.getD m 0 + c)

/-- Product. -/
def mulH (p q : Hp) : Hp :=
  p.fold (fun r m c => q.fold (fun r n e => adH r (madd m n) (c * e)) r) {}

/-- The numerator in the symbols: `reps` are the atoms of the data, `nu` the powers of the lines. -/
def symb (num : List (List ℤ × List (ℕ × ℕ))) (reps : List (ℕ × CPoly)) (nu : List ℕ) : Hp :=
  let l : List ℕ := 0 :: nu.map (· - 1)
  let one : Hp := .ofList [([], 1)]
  num.foldl (fun r t =>
    let p := t.2.foldl (fun p a =>
      let q : Hp := .ofList (reps.lookup a.1).get!
      a.2.fold (fun _ _ p => mulH p q) p) one
    p.fold (fun r m c => t.1.zipIdx.foldl (fun r a =>
      if a.1 == 0 then r else adH r (madd l (madd m [a.2])) (c * a.1 * 2 ^ a.2)) r) r) {}

/-- Without the zeros at the end. -/
def trim (m : List ℕ) : List ℕ := (m.reverse.dropWhile (· == 0)).reverse

/-- The lexicographic order. -/
def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _, [] => false
  | a :: l, b :: m => a < b || (a == b && lexLe l m)

/-- The quotient of the coefficients (from the lowest) `p` by `c`, for `c` with `c.head ≠ 0`. -/
def quo (c : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | k + 1, p =>
    let q := p.headD 0 / c.headD 1
    q :: quo c k ((List.range (max p.length c.length)).map fun i =>
      p.getD i 0 - q * c.getD i 0).tail

/-- The coefficient of the monomial `w ^ e * ∏ x ^ f` of a one-loop block with the photon `i` and
the lines `l₁` (`w = 1 / V`; the parameters in the symbols, `f` starts with the power of the photon
parameter), divided by `c`. The result is in the atoms of the massive two-loop block with the photons
`j, k` and the lines `l₂`; there are `N` parameters. -/
def row (r : Hp) (N i : ℕ) (l₁ : List ℕ) (j k : ℕ) (l₂ : List ℕ) (e : ℕ) (f : List ℕ)
    (c : List ℤ) : CPoly :=
  let vs := (l₂ ++ [j, k]).map (· + 1) ++ (List.range 5).map (N + 2 + ·)
  let us := (i :: l₁).map (· + 1)
  let g : Std.HashMap (List ℕ) (List (ℕ × ℤ)) := r.fold (fun g m a =>
    if a != 0 && m.getD (N + 1) 0 == e && us.map (m.getD · 0) == f then
      let v := vs.map (m.getD · 0)
      g.insert v ((m.getD 0 0, a) :: g.getD v [])
    else g) {}
  let s := g.fold (fun s v l =>
    let d := l.foldl (fun d t => max d t.1) 0
    (quo c (d + 1) ((List.range (d + 1)).map fun n => (l.lookup n).getD 0)).zipIdx.foldl
      (fun s a => if a.1 == 0 then s else (trim (v ++ [a.2]), a.1) :: s) s) []
  s.mergeSort fun a b => lexLe a.1 b.1

/-- `c₁ P₁ + c₂ P₂`. -/
def comb (c₁ P₁ c₂ P₂ : CPoly) : CPoly :=
  let h (l : CPoly) : Hp := l.foldl (fun r t => adH r t.1 t.2) {}
  let r := (mulH (h c₂) (h P₂)).fold (fun r m c => adH r m c) (mulH (h c₁) (h P₁))
  ((r.toList.filter (·.2 != 0)).map fun t => (trim t.1, t.2)).mergeSort fun a b => lexLe a.1 b.1

end QED.ThreeLoopE.Engine.El

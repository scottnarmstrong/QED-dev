/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRDefs

/-!
# Numerators from expressions

`Ex` is an expression in packed variables; the variable `9` is the dimension. `Ex.toNum` expands it
into the numerator of a term. It is not trusted: the result is compared in the kernel.
-/

@[expose] public section

namespace QED.ThreeLoopE.ThmR

/-- Expressions in the packed variables. -/
inductive Ex
  | v (i : ℕ)
  | c (z : ℤ)
  | add (a b : Ex)
  | mul (a b : Ex)

namespace Ex

instance : Add Ex := ⟨add⟩
instance : Mul Ex := ⟨mul⟩
instance : Sub Ex := ⟨fun a b => add a (mul (c (-1)) b)⟩

/-- Powers. -/
def pw (a : Ex) : ℕ → Ex
  | 0 => c 1
  | 1 => a
  | n + 1 => a * pw a n

/-- Sum of sorted packed polynomials. -/
def merge : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
  | n + 1, x :: a, y :: b => if x.1 < y.1 then x :: merge n a (y :: b) else
      if y.1 < x.1 then y :: merge n (x :: a) b else
        if x.2 + y.2 = 0 then merge n a b else (x.1, x.2 + y.2) :: merge n a b
  | _, a, b => a ++ b

/-- The expanded packed polynomial, sorted. -/
def expand : Ex → List (ℕ × ℤ)
  | v i => [(32 ^ i, 1)]
  | c z => if z = 0 then [] else [(0, z)]
  | add a b => let p := a.expand; let q := b.expand; merge (p.length + q.length) p q
  | mul a b =>
    let p := a.expand
    let q := b.expand
    let l := p.map fun x => q.map fun y => (x.1 + y.1, x.2 * y.2)
    ((List.range p.length.log2.succ).foldl (fun l _ =>
      (List.range ((l.length + 1) / 2)).map fun i =>
      let a := l.getD (2 * i) []
      let b := l.getD (2 * i + 1) []
      merge (a.length + b.length) a b) l).headD []

/-- The numerator: `at'` gives the atom and the denominator `h` of each variable. -/
def toNum (e : Ex) (at' : List (ℕ × ℕ)) (z : ℤ) : List (List ℤ × List (ℕ × ℕ)) :=
  let p := (e.expand.map fun t => (t.1 % 32 ^ 9, t.1 / 32 ^ 9, t.2)).mergeSort fun a b => a.1 ≤ b.1
  (p.splitBy fun a b => a.1 == b.1).map fun g =>
    let m := ((List.range at'.length).map fun i =>
      ((at'.getD i (0, 1)).1, (g.headD (0, 0, 0)).1 / 32 ^ i % 32)).zipIdx.filter (·.1.2 != 0)
    let h : ℕ := (m.map fun t => (at'.getD t.2 (0, 1)).2 ^ t.1.2).prod
    ((List.range ((g.map (·.2.1)).max?.getD 0 + 1)).map fun k =>
      ((g.filter (·.2.1 == k)).map (·.2.2)).sum * z / h, m.map (·.1))

end Ex

end QED.ThreeLoopE.ThmR

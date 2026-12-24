/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRFst
public import Lean.ToExpr

/-!
# A decoder for packed certificates

The decoder rebuilds the literals of a certificate from packed numbers. It is not trusted: the
kernel checks the rebuilt literals.
-/

public section

namespace QED.ThreeLoopE.ThmR

deriving instance Lean.ToExpr for Term
deriving instance Lean.ToExpr for Data
deriving instance Lean.ToExpr for Ray
deriving instance Lean.ToExpr for Cone
deriving instance Lean.ToExpr for Tree
deriving instance Lean.ToExpr for Fst

/-- A number written in base 91 with the characters from `#` to `~` without the backslash. -/
def num (s : String) : ℕ :=
  s.foldl (fun n c => 91 * n + (c.toNat - if c.toNat < 92 then 35 else 36)) 0

/-- The digits of packed numbers: base `b`, `k` digits in each number. -/
def unpack (b k : ℕ) (l : List ℕ) : List ℕ :=
  l.flatMap fun x => (List.range k).map fun i => x / b ^ i % b

/-- The first `m` rows of length `k`. -/
def rows (k m : ℕ) (l : List ℕ) : List (List ℕ) :=
  (List.range m).map fun i => (l.drop (k * i)).take k

/-- The product of a form and a vector. -/
def dot (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum

/-- The coordinates on the simplex `V`, as combinations of at most two forms of the path. -/
def dual (V path : List (List ℤ)) : Option (ℕ × List (List (ℕ × ℕ))) := do
  let u := (path.map fun h => V.map (dot h)).zipIdx
  let ok (j : ℕ) (x : List ℤ) : Bool := x.zipIdx.all fun p => if p.2 == j then p.1 > 0 else p.1 == 0
  let co : List (List (ℕ × ℕ) × ℤ) ← (List.range V.length).mapM fun j =>
    match u.find? fun x => ok j x.1 with
    | some x => some ([(x.2, 1)], x.1.getD j 0)
    | none => u.findSome? fun x => u.findSome? fun y => do
        let i ← (List.range V.length).find? fun i => i != j && x.1.getD i 0 != 0
        let a : ℕ := (y.1.getD i 0).natAbs
        let b : ℕ := (x.1.getD i 0).natAbs
        let w := List.zipWith (fun s t => (a : ℤ) * s + (b : ℤ) * t) x.1 y.1
        if x.1.getD i 0 * y.1.getD i 0 < 0 && ok j w then some ([(x.2, a), (y.2, b)], w.getD j 0)
          else none
  let De := co.foldl (fun s c => Nat.lcm s c.2.natAbs) 1
  return (De, co.map fun c => c.1.map fun p => (p.1, p.2 * (De / c.2.natAbs)))

/-- The tree from its shape and forms. The simplex of a leaf consists of the rays in its region, or
is the next one of the list `ex`. -/
def build (R F : List (List ℤ)) (path : List (List ℤ)) (rs : List ℕ) :
    ℕ → List ℕ → List ℕ → List (List ℕ) → Option (Tree × List ℕ × List ℕ × List (List ℕ))
  | _ + 1, 0 :: sh, ix, ex => do
    let g (s : List ℕ) := dual (s.map fun i => R.getD i []) path
    match if rs.length = (R.headD []).length then g rs else none, ex with
    | some c, _ => return (.leaf 0 rs c.1 c.2, sh, ix, ex)
    | none, e :: ex => return (.leaf 0 e (← g e).1 (← g e).2, sh, ix, ex)
    | _, _ => none
  | m + 1, _ :: sh, i :: ix, ex => do
    let h := F.getD i []
    let f (h : List ℤ) := rs.filter fun i => dot h (R.getD i []) ≥ 0
    let (p, sh, ix, ex) ← build R F (h :: path) (f h) m sh ix ex
    let (q, sh, ix, ex) ← build R F (h.map (- ·) :: path) (f (h.map (- ·))) m sh ix ex
    return (.node h p q, sh, ix, ex)
  | _, _, _, _ => none

/-- The simplices of the leaves. -/
def Tree.sxs : Tree → List (List ℕ)
  | .leaf _ s _ _ => [s]
  | .node _ p q => p.sxs ++ q.sxs

/-- Number the leaves from `k` on. -/
def Tree.numb (k : ℕ) : Tree → Tree
  | .leaf _ s De co => .leaf k s De co
  | .node h p q => .node h (p.numb k) (q.numb (k + p.sxs.length))

/-- The subtrees with at most `k` leaves, with their paths. -/
def Tree.parts (k : ℕ) (path : List (List ℤ)) : Tree → List (List (List ℤ) × Tree)
  | .node h p q => if (p.sxs ++ q.sxs).length ≤ k then [(path, .node h p q)] else
      p.parts k (h :: path) ++ q.parts k (h.map (- ·) :: path)
  | t => [(path, t)]

/-- A ray with its tables. -/
def mkRay (S : Data) (v : List ℤ) (cls : List (List ℕ)) : Ray :=
  let mn (p : Poly) : ℤ := (p.map fun m => idot m.1 v).min?.getD 0
  let r : Ray := ⟨v, S.P.map mn, S.P.map fun p => (maskOf v (mn p) p).getD 0,
    S.atoms.map fun a => mn a.1, [], cls⟩
  { r with rep := (List.range S.atoms.length).map fun a =>
      if peq (S.lN r a) (S.lP r (S.at a).2) then 0 else
        ((List.range a).find? fun b => S.oA r a == S.oA r b && S.feq r a b).getD a + 1 }

/-- The simplex `s` with its groups of terms. -/
def mkCone (S : Data) (R : List Ray) (s : List ℕ) : Cone :=
  let key (i : ℕ) := s.map fun j =>
    ((R.getD j ray0).flat (S.tm i), (R.getD j ray0).oP.getD (S.tm i).u 0)
  let l := List.range S.terms.length
  ⟨s, (l.filter fun i => (List.range i).all fun j => key j != key i).map fun i =>
    l.filter fun j => key j == key i⟩

end QED.ThreeLoopE.ThmR

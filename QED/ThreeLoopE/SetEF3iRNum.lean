/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRSrc
public import QED.ThreeLoopE.SetEF3iSharpDefs
public meta import QED.ThreeLoopE.SetEF3iRSrc
public meta import QED.ThreeLoopE.SetEF3iSharpDefs
public meta import QED.ThreeLoopE.SetEThmRElab

/-!
# The data of f3i for Theorem R

`data` has 26 polynomials, 40 atoms and 12 terms, twice `iSharp`: the forest elements
`1, P, A, B, PA, PB` and the same with the one-soft operation `C`. The numerators `n0`, .., `n11`
are literals, computed from `iLabels` at elaboration. `intg` is the integrand, a packed polynomial
in the scalar products of the momenta; the part `n0_i` of `n0` belongs to the Gaussian mean of its
part `intg_i`. The computation is not trusted: everything
that is used about `data` is checked by the kernel.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3i.R

open ThmR ThmR.El

/-- The polynomials and the numerators of the atoms. -/
def polys : List ThmR.Poly :=
  let m := (rows 8 (mons.length / 8) mons).map fun l =>
    (l.take 7, let c := l.getD 7 0; if c = 7 then (-1 : ℤ) else c)
  ((lenP ++ lenA).foldl (fun s k => (s.1.drop k, s.2 ++ [s.1.take k])) (m, [])).2

/-- The data without the numerators. -/
def dataS : ThmR.Data := ⟨polys.take 26, (polys.drop 26).zip denA, [1, 1, 1, 3, 2, 2, 2],
  [⟨0, [(1, 0)], []⟩, ⟨2, [(3, 4), (5, 4), (6, 7)], []⟩, ⟨8, [(5, 4), (9, 10)], []⟩,
    ⟨11, [(3, 4), (12, 13)], []⟩, ⟨14, [(5, 4), (3, 4), (6, 7)], []⟩,
    ⟨15, [(3, 4), (5, 4), (6, 7)], []⟩, ⟨2, [(6, 7), (16, 17)], []⟩,
    ⟨2, [(3, 4), (5, 4), (6, 7)], []⟩, ⟨14, [(5, 4), (6, 7), (18, 19)], []⟩,
    ⟨15, [(3, 4), (6, 7), (20, 21)], []⟩, ⟨14, [(5, 4), (3, 4), (6, 7)], []⟩,
    ⟨15, [(3, 4), (5, 4), (6, 7)], []⟩]⟩

/-- The variables of `iNum` in the atoms of the first term: `(a, h)` is the atom `a` over `h`. -/
def atVar : List (ℕ × ℤ) :=
  [(6, 1), (7, 1), (8, 1), (0, 2), (1, -2), (2, -2), (3, 2), (4, -2), (5, 2)]

/-- The numerators of the other terms, from the numerator `N` of the graph. -/
meta def nums (N : Pk) : List (List (List ℤ × List (ℕ × ℕ))) :=
  let P := part [6, 7, 8] 4 N
  let A := part [8] 3
  let B := part [6] 3
  let C := [(22, 1), (36, 1), (37, 1), (21, 2), (0, 0), (0, 0), (25, 2), (26, -2), (27, 2)]
  let CA := [(22, 1), (38, 1), (0, 0), (21, 2), (0, 0), (0, 0), (30, 2), (0, 0), (13, 2)]
  let CB := [(22, 1), (0, 0), (39, 1), (21, 2), (0, 0), (0, 0), (18, 2), (0, 0), (33, 2)]
  [num (-2) [(22, 1), (28, 1), (29, 1), (21, 2), (23, -2), (24, -2), (25, 2), (26, -2), (27, 2)] P,
    num (-2) [(10, 1), (14, 1), (0, 0), (9, 2), (11, -2), (0, 0), (12, 2), (0, 0), (13, 2)] (A N),
    num (-2) [(16, 1), (0, 0), (20, 1), (15, 2), (0, 0), (17, -2), (18, 2), (0, 0), (19, 2)] (B N),
    num 2 [(22, 1), (32, 1), (0, 0), (21, 2), (31, -2), (0, 0), (30, 2), (0, 0), (13, 2)] (A P),
    num 2 [(22, 1), (0, 0), (35, 1), (21, 2), (0, 0), (34, -2), (18, 2), (0, 0), (33, 2)] (B P),
    num (-1) C (soft N), num 1 C (soft P), num 1 CA (soft (A N)), num 1 CB (soft (B N)),
    num (-1) CA (soft (A P)), num (-1) CB (soft (B P))]

run_cmd do
  let T ← Lean.Elab.Command.liftTermElabM (rdT (Lean.mkConst ``iLabels))
  let l (n : ℕ) (f : Fin n → ℤ) := (List.finRange n).map f
  let R := split 400 <| expn [[1, 0, 0], [0, 1, 0], [0, 0, 1]] [0, 0, 0] iNuL
    ((List.finRange 9).map fun i => l 3 (iLine i)) (l 9 iExt) T
  let N := R.map fun p => mean (.ofList p)
  addJoin `intg R
  addJoin `n0 (N.map (num 2 atVar))
  for (x, i) in (nums (N.foldl (fun r p => p.fold ad r) {})).zipIdx do
    addList (.mkSimple s!"n{i + 1}") 1000 x
  addLit `dP dataS.P
  addLit `dA dataS.atoms

/-- **Twice the density of f3i**, as data of Theorem R. -/
noncomputable def data : ThmR.Data := ⟨dP, dA, [1, 1, 1, 3, 2, 2, 2],
  [⟨0, [(1, 0)], n0⟩, ⟨2, [(3, 4), (5, 4), (6, 7)], n1⟩, ⟨8, [(5, 4), (9, 10)], n2⟩,
    ⟨11, [(3, 4), (12, 13)], n3⟩, ⟨14, [(5, 4), (3, 4), (6, 7)], n4⟩,
    ⟨15, [(3, 4), (5, 4), (6, 7)], n5⟩, ⟨2, [(6, 7), (16, 17)], n6⟩,
    ⟨2, [(3, 4), (5, 4), (6, 7)], n7⟩, ⟨14, [(5, 4), (6, 7), (18, 19)], n8⟩,
    ⟨15, [(3, 4), (6, 7), (20, 21)], n9⟩, ⟨14, [(5, 4), (3, 4), (6, 7)], n10⟩,
    ⟨15, [(3, 4), (5, 4), (6, 7)], n11⟩]⟩

end QED.ThreeLoopE.SetEF3i.R

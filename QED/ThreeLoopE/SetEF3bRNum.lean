/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bRSrc
public import QED.ThreeLoopE.SetEF3bSharpDefs
public meta import QED.ThreeLoopE.SetEF3bRSrc
public meta import QED.ThreeLoopE.SetEF3bSharpDefs
public meta import QED.ThreeLoopE.SetEThmRElabS

/-!
# The data of f3b for Theorem R

`data` has 29 polynomials, 36 atoms and 20 terms, four times `bSharp`: the forest elements
`1, P, B, A, PA, BA, D, AD, E, AE, BE, ABE, DE, ADE` and the mass parts of `A, BA, AE`.
The numerators `n0`, .., `n19` are literals, computed from `bLabels` and `bDelLabels` at
elaboration. The computation is not trusted: everything that is used about `data` is checked by the
kernel.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3b.R

open ThmR ThmR.El

/-- The polynomials and the numerators of the atoms. -/
meta def polys : List ThmR.Poly := polysOf 7 (lenP ++ lenA) mons

/-- The data without the numerators. -/
meta def dataS : ThmR.Data := ⟨polys.take 29, (polys.drop 29).zip denA, [1, 1, 1, 2, 2, 3, 2],
  [⟨0, [(1, 0)], []⟩, ⟨2, [(3, 4), (5, 4), (6, 7)], []⟩, ⟨8, [(9, 4), (10, 11)], []⟩,
    ⟨12, [(5, 4), (13, 14)], []⟩, ⟨12, [(15, 16), (13, 14)], []⟩, ⟨12, [(5, 4), (13, 14)], []⟩,
    ⟨17, [(5, 4), (3, 4), (6, 7)], []⟩, ⟨18, [(9, 4), (5, 4), (19, 20)], []⟩,
    ⟨18, [(9, 4), (15, 16), (19, 20)], []⟩, ⟨18, [(9, 4), (5, 4), (19, 20)], []⟩,
    ⟨12, [(13, 14), (15, 16)], []⟩, ⟨12, [(5, 4), (13, 14)], []⟩, ⟨18, [(19, 20), (21, 22)], []⟩,
    ⟨18, [(5, 4), (19, 20), (23, 24)], []⟩, ⟨18, [(15, 16), (19, 20), (23, 24)], []⟩,
    ⟨18, [(5, 4), (19, 20), (23, 24)], []⟩, ⟨18, [(9, 4), (19, 20), (15, 16)], []⟩,
    ⟨18, [(5, 4), (9, 4), (19, 20)], []⟩, ⟨18, [(19, 20), (23, 24), (15, 16)], []⟩,
    ⟨18, [(5, 4), (19, 20), (23, 24)], []⟩]⟩

/-- The numerators of the terms, from the numerator `N` of the graph, the mass insertion `Del` and
the numerator `D3` of the soft lines. -/
meta def nums (N Del D3 : Pk) : List (List (List ℤ × List (ℕ × ℕ))) :=
  let A : List (ℕ × ℤ) :=
    [(12, 1), (13, 1), (28, 1), (9, 2), (10, -2), (27, 2), (11, 2), (26, -2), (15, 2)]
  let P : List (ℕ × ℤ) :=
    [(19, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (16, 2), (17, -2), (18, 2)]
  let PA : List (ℕ × ℤ) :=
    [(19, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (29, 2), (30, -2), (15, 2)]
  let B : List (ℕ × ℤ) :=
    [(0, 0), (24, 1), (25, 1), (20, 2), (0, 0), (0, 0), (21, 2), (22, -2), (23, 2)]
  let BA : List (ℕ × ℤ) :=
    [(0, 0), (32, 1), (34, 1), (20, 2), (0, 0), (0, 0), (31, 2), (33, -2), (15, 2)]
  let R : List (ℕ × ℤ) :=
    [(12, 1), (13, 1), (14, 1), (9, 2), (10, -2), (0, 0), (11, 2), (0, 0), (15, 1)]
  let S : List (ℕ × ℤ) :=
    [(35, 1), (32, 1), (14, 1), (20, 2), (0, 0), (0, 0), (31, 2), (0, 0), (15, 1)]
  let E : List (ℕ × ℤ) :=
    [(35, 1), (32, 1), (14, 1), (20, 2), (0, 0), (0, 0), (31, 2), (0, 0), (15, 2)]
  let p := part [6, 7, 8] 5 N
  let b := part [3] 3
  let l := part [8] 1
  let m (p : Pk) := add (shF p) (shR p)
  let D := hard D3
  let e := softE N
  let eD := softE Del
  let be := softE (b N)
  let dE := softE D
  [num 4 [(6, 1), (7, 1), (8, 1), (0, 2), (1, -2), (2, 2), (3, 2), (4, -2), (5, 2)] N,
    num (-4) P p, num (-4) B (b N), num (-4) A (l N), num (-2) R (m Del), num 2 R (shF Del),
    num 4 PA (l p), num 4 BA (l (b N)), num 2 S (m (b Del)), num (-2) S (shF (b Del)),
    num (-4) R D, num 4 R (l D), num (-2) E e, num 2 E (l e), num 1 S (m eD),
    num (-1) S (shF eD), num 2 E be, num (-2) E (l be), num 2 S dE, num (-2) S (l dE)]

run_cmd do
  let T ← Lean.Elab.Command.liftTermElabM (rdT (Lean.mkConst ``bLabels))
  let TD ← Lean.Elab.Command.liftTermElabM (rdT (Lean.mkConst ``bDelLabels))
  let l (n : ℕ) (f : Fin n → ℤ) := (List.finRange n).map f
  let L := (List.finRange 9).map fun i => l 3 (SetEF3b.bLine i)
  let I : List (List ℤ) := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
  let g B w nu T := mean <| expn B w nu L (l 9 SetEF3b.bExt) T
  let N := g [[1, 0, 0], [0, 1, 0], [0, -1, -1]] [0, 0, 1] SetEF3b.bNuL T
  let Del := g I [0, 0, 0] SetEF3b.bNuR TD
  let D3 := g I [0, 0, 0] [0, 0, 0, 1, 1, 1, 0, 0, 0] [([0, 0, 0, 0, 0, 0, 0, 0, 0], [1])]
  for (x, i) in (nums N Del D3).zipIdx do addList (.mkSimple s!"n{i}") 2000 x
  addLit `dP dataS.P
  addLit `dA dataS.atoms

/-- **Four times the density of f3b**, as data of Theorem R. -/
noncomputable def data : ThmR.Data := ⟨dP, dA, [1, 1, 1, 2, 2, 3, 2],
  [⟨0, [(1, 0)], n0⟩, ⟨2, [(3, 4), (5, 4), (6, 7)], n1⟩, ⟨8, [(9, 4), (10, 11)], n2⟩,
    ⟨12, [(5, 4), (13, 14)], n3⟩, ⟨12, [(15, 16), (13, 14)], n4⟩, ⟨12, [(5, 4), (13, 14)], n5⟩,
    ⟨17, [(5, 4), (3, 4), (6, 7)], n6⟩, ⟨18, [(9, 4), (5, 4), (19, 20)], n7⟩,
    ⟨18, [(9, 4), (15, 16), (19, 20)], n8⟩, ⟨18, [(9, 4), (5, 4), (19, 20)], n9⟩,
    ⟨12, [(13, 14), (15, 16)], n10⟩, ⟨12, [(5, 4), (13, 14)], n11⟩,
    ⟨18, [(19, 20), (21, 22)], n12⟩, ⟨18, [(5, 4), (19, 20), (23, 24)], n13⟩,
    ⟨18, [(15, 16), (19, 20), (23, 24)], n14⟩, ⟨18, [(5, 4), (19, 20), (23, 24)], n15⟩,
    ⟨18, [(9, 4), (19, 20), (15, 16)], n16⟩, ⟨18, [(5, 4), (9, 4), (19, 20)], n17⟩,
    ⟨18, [(19, 20), (23, 24), (15, 16)], n18⟩, ⟨18, [(5, 4), (19, 20), (23, 24)], n19⟩]⟩

end QED.ThreeLoopE.SetEF3b.R

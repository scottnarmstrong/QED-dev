/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gRSrc
public import QED.ThreeLoopE.SetEF3gSharpDefs
public meta import QED.ThreeLoopE.SetEF3gRSrc
public meta import QED.ThreeLoopE.SetEF3gSharpDefs
public meta import QED.ThreeLoopE.SetEThmRElabS

/-!
# The data of f3g for Theorem R

`data` has 26 polynomials, 44 atoms and 10 terms, four times `fgSharp`: the forest elements
`1, P, Q, A`, the two mass parts of `A`, and `PA, QA, D, AD`. In the first term the monomials in the
covariances of the first two loop momenta alone are written with the differences `u0 = r00 - r01`
and `u1 = r11 - r01`; the expanded form has the order -1 on one ray.
The numerators `n0`, .., `n9` are literals, computed from `fgLabels` and `fgDelLabels` at
elaboration. The computation is not trusted: everything that is used about `data` is checked by the
kernel.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3g.R

open ThmR ThmR.El

/-- The polynomials and the numerators of the atoms. -/
meta def polys : List ThmR.Poly := polysOf 7 (lenP ++ lenA) mons

/-- The data without the numerators. -/
meta def dataS : ThmR.Data := ⟨polys.take 26, (polys.drop 26).zip denA, [1, 1, 1, 2, 3, 2, 2],
  [⟨0, [(1, 2)], []⟩, ⟨3, [(4, 5), (6, 5), (7, 8)], []⟩, ⟨9, [(10, 5), (6, 5), (11, 12)], []⟩,
    ⟨13, [(6, 5), (14, 15)], []⟩, ⟨13, [(16, 17), (14, 15)], []⟩, ⟨13, [(6, 5), (14, 15)], []⟩,
    ⟨18, [(6, 5), (4, 5), (7, 8)], []⟩, ⟨19, [(6, 5), (10, 5), (11, 12)], []⟩,
    ⟨13, [(16, 17), (14, 15)], []⟩, ⟨13, [(6, 5), (14, 15)], []⟩]⟩

/-- The numerators of the terms, from the numerator `N` of the graph, the mass insertion `Del` and
the numerator `D3` of the soft lines. -/
meta def nums (N Del D3 : Pk) : List (List (List ℤ × List (ℕ × ℕ))) :=
  let A : List (ℕ × ℤ) :=
    [(29, -1), (30, 1), (31, -1), (28, 2), (27, -2), (32, -2), (34, 2), (26, -2), (33, 2)]
  let P : List (ℕ × ℤ) :=
    [(17, -1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 2), (18, -2), (19, 2)]
  let Q : List (ℕ × ℤ) :=
    [(0, 0), (21, 1), (0, 0), (24, 2), (0, 0), (22, -2), (0, 0), (0, 0), (23, 2)]
  let PA : List (ℕ × ℤ) :=
    [(38, -1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (36, 2), (39, -2), (37, 2)]
  let QA : List (ℕ × ℤ) :=
    [(0, 0), (40, 1), (0, 0), (43, 2), (0, 0), (42, -2), (0, 0), (0, 0), (41, 2)]
  let R : List (ℕ × ℤ) :=
    [(3, -1), (4, 1), (35, 1), (0, 2), (1, -2), (0, 0), (2, 2), (0, 0), (5, 1)]
  let U : List (ℕ × ℤ) :=
    [(0, 0), (0, 0), (0, 0), (6, 2), (15, 2), (0, 0), (16, 2), (0, 0), (0, 0)]
  let u := part [3, 4, 6] 5 <| part [0, 1, 2, 5, 7, 8] 0 N
  let N' := N.filter fun k _ => !u.contains k
  let u := subst #[[], [], [], mulO [(V 3, 1)], mulO [(V 3, -1), (V 4, 1)], [],
    mulO [(V 3, 1), (V 4, -1), (V 6, 1)]] [3, 4, 6] u
  let p := part [6, 7, 8] 5 N
  let q := part [3, 5, 8] 5 N
  let D := hard D3
  let l := part [8] 1
  [num 4 [(12, -1), (13, 1), (14, -1), (6, 2), (7, -2), (8, -2), (9, 2), (10, -2), (11, 2)] N' ++
      num 4 U u,
    num (-4) P p, num (-4) Q q, num (-4) A (l N), num (-2) R (add (shF Del) (shR Del)),
    num 2 R (shF Del), num 4 PA (l p), num 4 QA (l q), num (-4) R D, num 4 R (l D)]

run_cmd do
  let T ← Lean.Elab.Command.liftTermElabM (rdT (Lean.mkConst ``fgLabels))
  let TD ← Lean.Elab.Command.liftTermElabM (rdT (Lean.mkConst ``fgDelLabels))
  let l (n : ℕ) (f : Fin n → ℤ) := (List.finRange n).map f
  let L := (List.finRange 9).map fun i => l 3 (SetEF3g.fgLine i)
  let I : List (List ℤ) := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
  let g B w nu T := mean <| expn B w nu L (l 9 SetEF3g.fgExt) T
  let N := g [[1, 0, 0], [0, 1, 0], [-1, -1, 1]] [0, 0, 1] SetEF3g.fgNuL T
  let Del := g I [0, 0, 0] [1, 1, 0, 2, 3, 0, 2, 0, 0] TD
  let D3 := g I [0, 0, 0] [0, 0, 0, 1, 1, 0, 1, 0, 0] [([0, 0, 0, 0, 0, 0, 0, 0, 0], [1])]
  for (x, i) in (nums N Del D3).zipIdx do addList (.mkSimple s!"n{i}") 2000 x
  addLit `dP dataS.P
  addLit `dA dataS.atoms

/-- **Four times the density of f3g**, as data of Theorem R. -/
noncomputable def data : ThmR.Data := ⟨dP, dA, [1, 1, 1, 2, 3, 2, 2],
  [⟨0, [(1, 2)], n0⟩, ⟨3, [(4, 5), (6, 5), (7, 8)], n1⟩, ⟨9, [(10, 5), (6, 5), (11, 12)], n2⟩,
    ⟨13, [(6, 5), (14, 15)], n3⟩, ⟨13, [(16, 17), (14, 15)], n4⟩, ⟨13, [(6, 5), (14, 15)], n5⟩,
    ⟨18, [(6, 5), (4, 5), (7, 8)], n6⟩, ⟨19, [(6, 5), (10, 5), (11, 12)], n7⟩,
    ⟨13, [(16, 17), (14, 15)], n8⟩, ⟨13, [(6, 5), (14, 15)], n9⟩]⟩

end QED.ThreeLoopE.SetEF3g.R

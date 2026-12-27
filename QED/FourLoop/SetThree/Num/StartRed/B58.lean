/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.StartRed.B58Data1

/-!
# The label `[1, 1, 0, 1, 1, 3, 0, 1, 0]` on the mass shell: reduction to master integrals

The value of the label is a combination of the masters `I18`, `I16`, `I14`, `I12`, `I15`, `I9`,
  `I5`, with rational functions
of the dimension as coefficients (`reduction`). The certificate is a list of multipliers for the
relations from moves of the loop momenta and from symmetries; it is checked by the kernel.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.Algebra.CompactCert.Tree QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.StartRed.B58

noncomputable section

/-- The sizes. -/
theorem small : smallOk box 1 9 rels codes rows q
    14 0 0 target.length masters.length 1787 = true := by
  decide +kernel

/-- The columns cancel, and the first rows carry the two sides of the result. -/
theorem arith : arithOk box codes first anch layers rest 1787 (fun v =>
    sideOk box 9 1 (rows.get fun k => k) v (q.at2 box.W (str1 box.W box.D) (str2 box.W box.D box.E))
      q.norm 14 0 0 target 0 &&
    sideOk box 9 0 (rows.get fun k => k) v
      (Poly3.at2 box.W (str1 box.W box.D) (str2 box.W box.D box.E) [(0, 0, 0, 1)]) (Poly3.norm
  [(0, 0, 0, 1)])
      0 0 0 masters target.length) = true := by
  decide +kernel

/-- The entries of the columns are entries of the relations. -/
theorem link : (colsOf layers rest).all (linkCol 9 (units 9 ++ rels) zeros (rows.get fun k => k)
    (codes.get fun a => a) 1787) = true := by
  decide +kernel

/-- The number of entries of the columns. -/
theorem count_cols : (colsOf layers rest).sum cLen = 14141 := by
  decide +kernel

/-- The number of entries of the relations. -/
theorem count_rows : rows.sum (kept 9 (units 9 ++ rels) zeros) = 14141 := by
  decide +kernel

/-- The labels of the columns differ. -/
theorem labels_ok : sortedL (labels (colsOf layers rest)) 0 = true := by
  decide +kernel

end

/-- The moves: the number of the relation, a sign, and the changes of the nine variables. -/
def moves : List (ℕ × ℤ × Mov) := [   (2, -1, ⟨0, 0, 0, [⟨[(0, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[],
  0, 0, 0⟩, ⟨[(0, 1), (3, 1)], -1, -1, 0⟩, ⟨[(1, -1), (3, 1), (8, 1)], -1, -1, 0⟩, ⟨[(0, 1), (5,
  1), (6, -1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (1, -1), (8, 1)], 0, 0, 0⟩]⟩),
  (3, -1, ⟨0, 0, 1, [⟨[(0, -1), (1, -1), (8, 1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1,
  -1), (3, -1), (4, 1)], 0, 0, 0⟩, ⟨[(1, 1), (3, -1), (4, 1)], 0, 0, 0⟩, ⟨[(0, -1), (6, 1), (7,
  -1), (8, 1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1), (1, 1), (8, 1)], 0, 0, 0⟩]⟩),
  (4, -1, ⟨0, 0, 2, [⟨[(0, 1), (1, 1), (3, -1), (5, 1), (6, -1), (8, -1)], 1, 1, 0⟩, ⟨[], 0, 0,
  0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (1, 1), (2, -1), (3, -1), (5, 1), (6, -1), (7, 1), (8, -1)], 0, 0,
  0⟩, ⟨[(2, -1), (4, -1), (5, 1)], 0, 0, 0⟩, ⟨[(2, 1), (4, -1), (5, 1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩,
  ⟨[], 0, 0, 0⟩, ⟨[(4, -1), (5, 1), (7, -1)], 1, 1, 0⟩]⟩),   (5, 1, ⟨0, 0, 3, [⟨[(0, -1), (3, 1)],
  -1, -1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1), (3, 1)], 1, -1, 0⟩, ⟨[(4, 1), (8, -1)], 1,
  -1, 0⟩, ⟨[(2, -1), (4, 1), (7, 1), (8, -1)], 0, -2, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(4, 1),
  (8, -1)], -1, -1, 0⟩]⟩),   (6, -1, ⟨0, 1, 0, [⟨[], 0, 0, 0⟩, ⟨[(0, -1), (1, -1), (8, 1)], 0, 0,
  0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(1, -1), (3, 1), (8, 1)], -1, -1, 0⟩, ⟨[(0, 1), (5, 1), (6,
  -1)], 0, 0, 0⟩, ⟨[(0, -1), (5, 1), (6, -1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (1, -1), (8,
  1)], 0, 0, 0⟩]⟩),   (7, -1, ⟨0, 1, 1, [⟨[], 0, 0, 0⟩, ⟨[(1, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[],
  0, 0, 0⟩, ⟨[(1, 1), (3, -1), (4, 1)], 0, 0, 0⟩, ⟨[(0, -1), (6, 1), (7, -1), (8, 1)], 0, 0, 0⟩,
  ⟨[(1, 1), (6, 1), (7, -1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1), (1, 1), (8, 1)], 0, 0, 0⟩]⟩),
  (8, -1, ⟨0, 1, 2, [⟨[], 0, 0, 0⟩, ⟨[(0, -1), (1, -1), (3, 1), (4, -1), (6, 1), (7, -1), (8, 1)],
  0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(2, -1), (4, -1), (5, 1)], 0, 0, 0⟩, ⟨[(2, 1), (4,
  -1), (5, 1)], 0, 0, 0⟩, ⟨[(0, -1), (1, -1), (2, 1), (3, 1), (4, -1), (6, 1), (8, 1)], -1, -1,
  0⟩, ⟨[], 0, 0, 0⟩, ⟨[(4, -1), (5, 1), (7, -1)], 1, 1, 0⟩]⟩),   (9, 1, ⟨0, 1, 3, [⟨[], 0, 0, 0⟩,
  ⟨[(0, 1), (3, -1), (4, 1), (8, -1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(4, 1), (8, -1)],
  1, -1, 0⟩, ⟨[(2, -1), (4, 1), (7, 1), (8, -1)], 0, -2, 0⟩, ⟨[(0, 1), (2, -1), (3, -1), (4, 1),
  (7, 1), (8, -1)], 1, -1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(4, 1), (8, -1)], -1, -1, 0⟩]⟩),   (10, -1, ⟨0, 2,
  0, [⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (1, 1), (3, -1), (5, 1), (6, -1), (8, -1)], 1, 1,
  0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, 1), (5, 1), (6, -1)], 0, 0, 0⟩, ⟨[(0, -1), (5, 1), (6,
  -1)], 0, 0, 0⟩, ⟨[(1, 1), (5, 1), (6, -1), (8, -1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩]⟩),   (11, -1, ⟨0,
  2, 1, [⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1), (1, -1), (3, 1), (4, -1), (6, 1), (7, -1), (8,
  1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(0, -1), (6, 1), (7, -1), (8, 1)], 0, 0, 0⟩,
  ⟨[(1, 1), (6, 1), (7, -1)], 0, 0, 0⟩, ⟨[(1, -1), (6, 1), (7, -1)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩]⟩),
  (12, -1, ⟨0, 2, 2, [⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(2, 2)], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0,
  0⟩, ⟨[(2, 1), (4, -1), (5, 1)], 0, 0, 0⟩, ⟨[(0, -1), (1, -1), (2, 1), (3, 1), (4, -1), (6, 1),
  (8, 1)], -1, -1, 0⟩, ⟨[(2, 1), (7, 1)], -1, -1, 0⟩, ⟨[], 0, 0, 0⟩]⟩),   (13, 1, ⟨0, 2, 3, [⟨[],
  0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(2, -1), (7, 1)], -1, -1, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[], 0, 0, 0⟩, ⟨[(2,
  -1), (4, 1), (7, 1), (8, -1)], 0, -2, 0⟩, ⟨[(0, 1), (2, -1), (3, -1), (4, 1), (7, 1), (8, -1)],
  1, -1, 0⟩, ⟨[(2, -1), (7, 1)], 1, -1, 0⟩, ⟨[], 0, 0, 0⟩]⟩)]

/-- The symmetries, with the rows and the labels which they connect. -/
def syms : List (Perm × List (ℕ × ℕ)) := [   (⟨0, 0, [(1, 1), (3, 7), (5, 3), (7, 5)], [[-1, -1,
  -1, -2], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]], [[0, 0, 1], [0, 1, 0], [-1, -1, -1]], (-1,
  1), ([[0, -1, 0, 0], [-1, 0, 0, 0], [1, 1, -1, 0]], [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0,
  0]])⟩, [(989829957238, 28025714294)]),   (⟨0, 0, [(1, 1), (3, 5), (5, 3), (7, 7)], [[-1, -1, -1,
  -2], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]], [[-1, -1, -1], [0, 1, 0], [0, 0, 1]], (-1, 1),
  ([[0, -1, 0, 0], [-1, 0, 0, 0], [1, 1, -1, 0]], [[0, 0, 1, 0], [1, 0, 0, 0], [-1, 1, -1, 0]])⟩,
  [(1058549433974, 27758327414)]),   (⟨0, 0, [(0, 0), (1, 1), (4, 4), (5, 7)], [[1, 0, 0, 0], [0,
  1, 0, 0], [1, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [-1, -1, 1]], (1, 1), ([[1, 0, 0,
  0], [0, 1, 0, 0], [-1, -1, 0, 1]], [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]])⟩,
  [(1127000532599, 27756291703)]),   (⟨0, 0, [(3, 3), (4, 4), (5, 7)], [[1, 0, 0, 0], [0, 1, 0,
  0], [1, 1, 1, 0], [0, 0, 0, 1]], [[1, 0, 0], [0, 1, 0], [-1, -1, 1]], (1, 1), ([[1, 0, 0], [-1,
  1, 0], [0, -1, 1]], [[1, 0, 0], [-1, 1, 0], [0, 0, 1]])⟩, [(1127000536678, 27756295782)]),
  (⟨0, 0, [(3, 3), (4, 5), (5, 7)], [[1, 0, 0, 0], [-1, 0, -1, 0], [1, 1, 1, 0], [0, 0, 0, 1]],
  [[1, 0, 0], [0, 1, 1], [-1, -1, 0]], (1, 1), ([[1, 0, 0], [-1, 1, 0], [0, -1, 1]], [[1, 0, 0],
  [-1, 1, -1], [0, 0, 1]])⟩, [(1195720013414, 27757278822)])]

/-- The vanishing labels. -/
def vanish : List Zer := [   ⟨0, 1, [0, 3, 5, 6], [2, 4, 7, 8], [0, -1, 1], -1, [[0, -1, 0, 0, 0],
  [-1, 0, 0, 0, 0], [1, 1, 0, -1, 0]]⟩,   ⟨0, 2, [0, 3, 5, 6], [1, 4, 7, 8], [0, -1, 1], 1, [[0,
  1, 0, 0, 0], [-1, -1, 0, 1, 0], [1, 0, 0, 0, 0]]⟩,   ⟨0, 1, [0, 2, 3, 7], [4, 5, 6, 8], [0, -1,
  0], -1, [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0], [0, 0, -1, 0, 0]]⟩,   ⟨0, 0, [1, 2, 6, 7], [3, 4,
  5, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩,   ⟨0, 2, [0, 1, 3,
  4], [5, 6, 7, 8], [0, 0, 1], 1, [[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0, 0, 0, 0]]⟩,   ⟨0, 0,
  [1, 5], [2, 3, 4, 6, 7, 8], [1, 0, -1], 1, [[1, 0, 0], [0, 1, 0], [-1, -1, 1]]⟩,   ⟨0, 0, [1,
  6], [2, 3, 4, 5, 7, 8], [1, 0, 0], 1, [[1, 0, 0], [0, 1, 0], [0, -1, 1]]⟩,   ⟨0, 0, [4, 6], [1,
  2, 3, 5, 7, 8], [1, -1, 1], 1, [[1, 0, 0], [-1, 1, 0], [1, -1, 1]]⟩,   ⟨0, 1, [4, 6], [0, 2, 3,
  5, 7, 8], [1, -1, 1], -1, [[1, -1, 0], [-1, 0, 0], [1, 0, -1]]⟩,   ⟨0, 2, [4, 6], [0, 1, 3, 5,
  7, 8], [1, -1, 1], 1, [[1, 1, -1], [-1, 0, 1], [1, 0, 0]]⟩,   ⟨0, 1, [0, 3, 5, 6], [1, 2, 4, 7,
  8], [0, -1, 1], -1, [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0], [1, 1, 0, -1, 0]]⟩,   ⟨0, 0, [1, 2, 7],
  [3, 4, 5, 6, 8], [1, 0, 0], 1, [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]⟩,   ⟨0, 1, [0, 2, 3,
  7], [1, 4, 5, 6, 8], [0, -1, 0], -1, [[0, -1, 0, 0, 0], [-1, 0, 0, 0, 0], [0, 0, -1, 0, 0]]⟩,
  ⟨0, 0, [2, 4, 5, 7], [1, 3, 6, 8], [-1, 1, 0], -1, [[-1, 0, 0, 0, 0], [1, 0, -1, 0, 0], [0, -1,
  0, 0, 0]]⟩,   ⟨0, 1, [2, 4, 5, 7], [0, 3, 6, 8], [-1, 1, 0], 1, [[-1, 0, 1, 0, 0], [1, 0, 0, 0,
  0], [0, 1, 0, 0, 0]]⟩,   ⟨0, 0, [1, 2, 6, 7], [0, 3, 4, 5, 8], [1, 0, 0], 1, [[1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0], [0, 0, 1, 0, 0]]⟩]

/-- Every template is the relation of a move. -/
theorem moves_ok : moves.all (relOk shell 0 rels) = true := by
  decide +kernel

/-- The symmetries hold. -/
theorem syms_ok : syms.all (symOk shell 0 rels) = true := by
  decide +kernel

/-- Every row belongs to a move or to a symmetry. -/
theorem rows_ok : rows.all (rowOk (shell.sec 0).N moves syms) = true := by
  decide +kernel

/-- Every listed set of zeros is one of the sets of vanishing labels. -/
theorem vanish_ok : zeroOk shell 0 vanish zeros = true := by
  decide +kernel

/-- The checks of the certificate. -/
theorem checks : Checks box 1 9 rels zeros codes rows first anch layers rest q 14 0 0
    target masters.length 1787 14141 fun v =>
      sideOk box 9 0 (rows.get fun k => k) v
      (Poly3.at2 box.W (str1 box.W box.D) (str2 box.W box.D box.E) [(0, 0, 0, 1)]) (Poly3.norm
  [(0, 0, 0, 1)])
      0 0 0 masters target.length :=
  ⟨small, arith, link, count_cols, count_rows, labels_ok⟩

/-- The master `I18`: the label `[0, 0, 0, 1, 1, 1, 0, 0, 0]`. -/
theorem value_I18 {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    shell.value d t 27488908902 = shell.value d t 68719478647 :=
  value_perm_shell (r := ⟨0, 1, [(3, 0), (4, 1), (5, 2)], [[1, 0, 0, 0], [0, 0, -1, 0], [1, 1, 1,
  0], [0, 0, 0, 1]], [[1,
      0, 0], [-1, 1, 1], [0, -1, 0]], (1, 1), ([[1, 0, 0], [-1, 1, 0], [0, -1, 1]], [[1, 0, 0],
  [0, 1,
      -1], [0, 0, 1]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I16`: the label `[1, 1, 0, 0, 1, 1, 0, 0, 0]`. -/
theorem value_I16 {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    shell.value d t 27488904823 = shell.value d t 343597414263 :=
  value_perm_shell (r := ⟨0, 5, [(0, 2), (1, 3), (4, 1), (5, 0)], [[0, 0, 1, 0], [1, 0, 0, 0], [0,
  1, 0, 0], [0, 0, 0, 1]],
      [[0, 1, 0], [0, 0, 1], [1, 0, 0]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [-1, -1, 0, 1]],
  [[-1,
      -1, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I14`: the label `[1, 1, 0, 0, 0, 1, 0, 1, 0]`. -/
theorem value_I14 {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    shell.value d t 27757274743 = shell.value d t 137438984055 :=
  value_perm_shell (r := ⟨0, 2, [(0, 2), (1, 3), (5, 0), (7, 1)], [[1, 0, 0, 0], [0, 1, 0, 0], [0,
  0, 1, 0], [0, 0, 0, 1]],
      [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0], [0, 1, 0, 0], [-1, -1, 1, 0]], [[1,
      0, 0, 0], [0, 1, 0, 0], [-1, -1, 1, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I12`: the label `[0, 1, 0, 1, 0, 1, 0, 1, 0]`. -/
theorem value_I12 {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    shell.value d t 27757278838 = shell.value d t 412316890999 :=
  value_perm_shell (r := ⟨0, 6, [(1, 2), (3, 0), (5, 1), (7, 3)], [[1, 0, 0, 0], [0, 1, 0, 0], [0,
  0, 1, 0], [0, 0, 0, 1]],
      [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (-1, -1), ([[0, -1, 0, 0], [-1, 0, 0, 0], [1, 1, -1, 0]],
      [[0, -1, 0, 0], [-1, 0, 0, 0], [1, 1, -1, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I15`: the label `[0, 0, 0, 1, 1, 1, 0, 1, 0]`. -/
theorem value_I15 {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    shell.value d t 27757344358 = shell.value d t 274877937527 :=
  value_perm_shell (r := ⟨0, 4, [(3, 1), (4, 0), (5, 2), (7, 3)], [[0, 1, 1, 0], [1, 0, -1, 0],
  [0, 0, 1, 0], [0, 0, 0,
      1]], [[0, 1, 1], [1, 0, -1], [0, 0, 1]], (1, -1), ([[1, 0, 0, 0], [-1, 1, 0, 0], [0, -1, 1,
  0]],
      [[1, 0, -1, 0], [-1, -1, 1, 0], [0, 1, -1, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I9`: the label `[1, 1, 0, 0, 1, 1, 0, 1, 0]`. -/
theorem value_I9 {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    shell.value d t 27757340279 = shell.value d t 481036826487 :=
  value_perm_shell (r := ⟨0, 7, [(0, 0), (1, 1), (4, 2), (5, 3), (7, 4)], [[1, 0, 0, 0], [0, 1, 0,
  0], [0, 0, 1, 0], [0, 0,
      0, 1]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]], (1, 1), ([[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [-1,
  -1,
      0, 1, 0]], [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [-1, -1, 0, 1, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The master `I5`: the label `[1, 1, 0, 1, 1, 1, 0, 1, 0]`. -/
theorem value_I5 {d t : ℝ} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :
    shell.value d t 27757344375 = shell.value d t 549763643255 :=
  value_perm_shell (r := ⟨0, 8, [(0, 1), (1, 0), (3, 3), (4, 2), (5, 4), (7, 5)], [[-1, -1, -1,
  -2], [0, 1, 0, 0], [1, 0,
      0, 0], [0, 0, 0, 1]], [[0, 0, 1], [0, 1, 0], [-1, -1, -1]], (1, -1), ([[1, 0, 0, 0, 0, 0], [0,
      1, 0, 0, 0, 0], [-1, -1, 0, 0, 1, 0]], [[0, 0, 0, 0, -1, 0], [0, -1, 0, 0, 0, 0], [-1, 0, 0,
  0,
      0, 0]])⟩)
    hd h0 ht (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The reduction** of the label `[1, 1, 0, 1, 1, 3, 0, 1, 0]`. -/
theorem reduction {d t : ℝ} (hd : Irr d) (h4 : 4 < d) (h5 : d < 5) (ht : 0 < t) : (2048 * (d - 4)
  * (2 * d - 9) * (2 * d - 7) * (d - 3) ^ 2 : ℂ) * shell.value d t 27759441527 = -3 * (2 * d - 7)
  * (d - 2) ^ 3 * (20 * d ^ 3 - 179 * d ^ 2 + 507 * d - 438) * shell.value d t 68719478647 + 8 *
  (d - 4) * (d - 3) * (d - 2) * (2 * d - 7) * (3 * d - 8) * (d ^ 2 - 23 * d + 72) * shell.value d
  t 343597414263 - 4 * (d - 4) * (d - 2) * (3 * d - 8) * (d - 3) ^ 2 * (4 * d ^ 2 - 17 * d + 12) *
  shell.value d t 137438984055 - 2 * (d - 3) * (2 * d - 7) * (2 * d - 5) * (3 * d - 8) * (19 * d ^
  2 - 143 * d + 270) * shell.value d t 412316890999 - 4 * (d - 3) * (d - 2) * (2 * d - 7) * (3 * d
  - 8) * (18 * d ^ 3 - 215 * d ^ 2 + 865 * d - 1170) * shell.value d t 274877937527 - 128 * (d -
  4) * (2 * d - 7) * (d - 3) ^ 3 * (5 * d ^ 2 - 40 * d + 81) * shell.value d t 481036826487 + 384
  * (d - 5) * (2 * d - 7) * (3 * d - 10) * (d - 4) ^ 2 * (d - 3) ^ 2 * shell.value d t
  549763643255 := by
  have h0 : 0 < d := by linarith
  have g0 : (d - 6 : ℂ) ≠ 0 := by
    have h : (d - 6 : ℝ) ≠ 0 := by exact ne_of_lt (by linarith)
    exact_mod_cast h
  have g1 : (d - 2 : ℂ) ≠ 0 := by
    have h : (d - 2 : ℝ) ≠ 0 := by exact ne_of_gt (by linarith)
    exact_mod_cast h
  have g2 : (d - 5 : ℂ) ≠ 0 := by
    have h : (d - 5 : ℝ) ≠ 0 := by exact ne_of_lt (by linarith)
    exact_mod_cast h
  have g3 : (d - 4 : ℂ) ≠ 0 := by
    have h : (d - 4 : ℝ) ≠ 0 := by exact ne_of_gt (by linarith)
    exact_mod_cast h
  have g4 : (2 * d ^ 2 - 9 * d - 7 : ℂ) ≠ 0 := by
    have h : (2 * d ^ 2 - 9 * d - 7 : ℝ) ≠ 0 := by exact ne_of_lt (by nlinarith)
    exact_mod_cast h
  have h := checks.reduction _ _ _ _ (solves_sector h0 hd ht.le (shell_fine hd ht (by norm_num))
    rfl le_rfl small moves_ok syms_ok rows_ok vanish_ok 0)
  have e0 := secVal_shell (d := d) (t := t)
    (l := [1, 1, 0, 1, 1, 3, 0, 1, 0]) (κ := 27759441527) (s := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e1 := secVal_shell (d := d) (t := t)
    (l := [0, 0, 0, 1, 1, 1, 0, 0, 0]) (κ := 27488908902) (s := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e2 := secVal_shell (d := d) (t := t)
    (l := [1, 1, 0, 0, 1, 1, 0, 0, 0]) (κ := 27488904823) (s := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e3 := secVal_shell (d := d) (t := t)
    (l := [1, 1, 0, 0, 0, 1, 0, 1, 0]) (κ := 27757274743) (s := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e4 := secVal_shell (d := d) (t := t)
    (l := [0, 1, 0, 1, 0, 1, 0, 1, 0]) (κ := 27757278838) (s := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e5 := secVal_shell (d := d) (t := t)
    (l := [0, 0, 0, 1, 1, 1, 0, 1, 0]) (κ := 27757344358) (s := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e6 := secVal_shell (d := d) (t := t)
    (l := [1, 1, 0, 0, 1, 1, 0, 1, 0]) (κ := 27757340279) (s := 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e7 := secVal_shell (d := d) (t := t)
    (l := [1, 1, 0, 1, 1, 1, 0, 1, 0]) (κ := 27757344375) (s := 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp only [q, target, masters, masters0, masters1, masters2, List.map_append, List.sum_append,
  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Poly3.eval, e0, e1, e2, e3, e4, e5, e6, e7, value_I18 hd h0 ht, value_I16 hd h0 ht, value_I14
  hd h0 ht, value_I12 hd h0 ht, value_I15 hd h0 ht, value_I9 hd h0 ht, value_I5 hd h0 ht] at h
  norm_num at h
  have g : (2 * (d - 6) ^ 1 * (d - 2) ^ 1 * (d - 5) ^ 2 * (d - 4) ^ 3 * (2 * d ^ 2 - 9 * d - 7) ^
  1 : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
  (pow_ne_zero _ g0)) (pow_ne_zero _ g1)) (pow_ne_zero _ g2)) (pow_ne_zero _ g3)) (pow_ne_zero _
  g4)
  refine mul_left_cancel₀ g ?_
  linear_combination (1 : ℂ) * h

end QED.FourLoop.SetThree.Num.StartRed.B58

end

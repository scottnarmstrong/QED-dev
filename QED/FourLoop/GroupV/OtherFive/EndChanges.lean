/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.EndHosts

/-!
# The functions with a numerator: the changes of the families

A product `2 v ⬝ w` of two momenta is an integer combination of the lines and numerators of a host,
of `1` and of `z`.

* `endChg s`: the combinations, written as changes of the families for the external square `s t`;
* `rowOk`: the check that a label of a further family is a combination of labels of its host. A row
  has the number of the function, its label, and the terms: a label of the host, the power of `z`,
  and the coefficient.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.GroupV.OtherFive

/-- The unit matrix. -/
def unit5 : List (List ℤ) :=
  [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]

/-- The eleven lines are the same. -/
def same11 : List (ℕ × ℕ) := (List.range 11).map fun a => (a, a)

/-- The change from the family `k` to its host `k'`. The first numerator is the combination `l` of
the forms of the host, where the form `a` has the number `a + 2`, plus the constant `c` and `e`
times the external square `s t`. The other two numerators are the same. -/
def endC (s : ℤ) (k k' : ℕ) (e c : ℤ) (l : List (ℕ × ℤ)) : Chg :=
  ⟨k, k', unit5, unit5, same11, 1, (List.range 4).map fun a => (List.range 11).map fun b =>
    if a = b then 1 else 0, 1, List.replicate 11 (0, []) ++
      [(e, (0, c) :: (1, s * e) :: l), (0, [(14, 1)]), (0, [(15, 1)])]⟩

/-- The changes of the families, part 1. -/
def endChg1 (s : ℤ) : List Chg := [
  endC s 17 0 1 1 [(4, 2), (8, -1), (9, 1), (10, -1)],
  endC s 18 0 0 0 [(13, 1)],
  endC s 19 3 1 1 [(6, -1), (7, 1), (8, -1)],
  endC s 20 0 0 0 [(13, 1), (14, 1)],
  endC s 21 1 1 1 [(6, -1), (7, 1), (8, -1), (13, 1), (15, 1)],
  endC s 22 1 1 1 [(9, -1), (10, 1), (12, -1), (14, -1)],
  endC s 23 14 0 0 [(13, 1)],
  endC s 24 1 0 0 [(8, -1), (9, 1), (11, -1), (12, 1), (14, 1)],
  endC s 25 5 0 0 [(2, 2), (13, 1)],
  endC s 26 10 0 0 [(14, 1)],
  endC s 27 1 1 1 [(6, -1), (7, 1), (8, -1)],
  endC s 28 1 0 0 [(15, 1)],
  endC s 29 6 1 1 [(6, -1), (7, 1), (9, -1), (10, 1), (11, -1), (13, -1)],
  endC s 30 9 1 1 [(7, -1), (9, 1), (11, -1)],
  endC s 31 9 0 0 [(2, 2), (13, 1)],
  endC s 32 4 (-1) (-1) [(4, 2), (6, 1), (7, -1), (9, 1), (11, -1), (12, 1), (13, 1), (14, 1)],
  endC s 33 11 0 0 [(4, 2), (6, 1), (7, -1), (11, 1), (12, -1), (13, 1)],
  endC s 34 10 1 1 [(6, -1), (9, 1), (10, -1), (14, -1)]]

/-- The changes of the families, part 2. -/
def endChg2 (s : ℤ) : List Chg := [
  endC s 35 2 0 0 [(3, 2)],
  endC s 36 2 1 1 [(6, -1), (7, 1), (8, -1)],
  endC s 37 1 0 0 [(4, 2), (8, -1), (9, 1), (11, -1), (12, 1), (14, 1)],
  endC s 38 4 0 0 [(13, 1)],
  endC s 39 5 0 0 [(13, 1)],
  endC s 40 5 1 1 [(6, -1), (8, 1), (9, -1), (13, -1)],
  endC s 41 5 0 0 [(15, 1)],
  endC s 42 5 0 0 [(14, 1)],
  endC s 43 9 0 0 [(14, 1)],
  endC s 44 14 1 1 [(6, -1), (9, 1), (12, -1)],
  endC s 45 0 1 1 [(8, -1), (9, 1), (10, -1), (15, 1)],
  endC s 46 1 0 0 [(8, -1), (9, 1), (11, -1), (12, 1), (13, 1), (14, 1)],
  endC s 47 1 0 0 [(13, 1), (15, 1)],
  endC s 48 4 1 1 [(6, -1), (8, 1), (9, -1), (13, -1), (15, 1)],
  endC s 49 4 0 0 [(3, 2), (4, 2), (6, 1), (7, -2), (8, 1), (10, 1), (11, -2), (12, 1), (13, 2),
      (14, 2), (15, 1)],
  endC s 50 4 0 0 [(15, 1)],
  endC s 51 5 1 1 [(6, -1), (8, 1), (9, -1)],
  endC s 52 6 0 0 [(14, 1)]]

/-- The changes of the families, part 3. -/
def endChg3 (s : ℤ) : List Chg := [
  endC s 53 8 0 0 [(14, 1)],
  endC s 54 8 0 0 [(2, 2), (13, 1)],
  endC s 55 8 1 1 [(2, 2), (6, -1), (9, 1), (10, -1)],
  endC s 56 8 1 1 [(6, -1), (9, 1), (10, -1), (13, -1)],
  endC s 57 8 0 0 [(4, 2), (7, -1), (8, 1), (11, -1), (12, 1), (14, -1), (15, 2)],
  endC s 58 8 1 1 [(8, -1), (9, 1), (12, -1), (15, -1)],
  endC s 59 8 0 0 [(2, 2), (3, 2), (7, -1), (8, 1), (11, -1), (12, 1), (13, 2), (15, 1)],
  endC s 60 8 0 0 [(3, 2), (6, 1), (7, -1), (10, 1), (11, -1), (13, 1)],
  endC s 61 8 1 1 [(6, -1), (9, 1), (10, -1), (13, -1), (14, -1)],
  endC s 62 8 0 0 [(4, 2), (15, 1)],
  endC s 63 9 0 0 [(13, 1)],
  endC s 64 9 0 0 [(6, 1), (7, -1), (10, 1), (11, -1), (13, 1)],
  endC s 65 9 1 1 [(7, -1), (8, 1), (12, -1), (14, -1)],
  endC s 66 10 1 1 [(7, -1), (9, 1), (10, -1), (11, 1), (12, -1), (14, -1)],
  endC s 67 10 0 0 [(2, 2), (13, 1), (14, 1)],
  endC s 68 1 0 0 [(13, 1)],
  endC s 69 1 0 0 [(3, 2)],
  endC s 70 9 0 0 [(3, 2), (13, 1)]]

/-- The changes of the families, part 4. -/
def endChg4 (s : ℤ) : List Chg := [
  endC s 71 9 0 0 [(3, 2), (6, 1), (7, -1), (10, 1), (11, -1), (13, 1)],
  endC s 72 9 0 0 [(2, 2), (3, 2), (13, 2)],
  endC s 73 6 1 1 [(6, -1), (8, 1), (9, -1), (14, 1)],
  endC s 74 4 0 0 [(2, 2), (3, 2), (4, 2), (7, -2), (8, 2), (11, -2), (12, 2), (13, 2), (14, 2)],
  endC s 75 6 1 1 [(6, -1), (8, 1), (9, -1), (13, -1)],
  endC s 76 14 0 0 [(9, -1), (10, 1), (11, -1), (12, 1)],
  endC s 77 9 1 1 [(2, 2), (3, 2), (7, -1), (8, 1), (12, -1), (13, 2)],
  endC s 78 15 0 0 [(14, 1)],
  endC s 79 6 0 0 [(13, 1), (14, 1)],
  endC s 80 4 0 0 [(4, 2), (7, -1), (8, 1), (11, -1), (12, 1), (14, 1)],
  endC s 81 4 1 1 [(9, -1), (10, 1), (12, -1), (14, -1)],
  endC s 82 9 0 0 [(2, 2), (13, 1), (14, 1)],
  endC s 83 4 (-2) (-2) [(3, 2), (4, 2), (6, 2), (7, -2), (9, 2), (11, -2), (12, 2), (13, 2), (14,
      2)],
  endC s 84 9 1 1 [(2, 2), (3, 2), (7, -1), (9, 1), (11, -1), (13, 2)],
  endC s 85 8 0 0 [(2, 2), (13, 1), (14, 1)],
  endC s 86 8 1 1 [(3, 2), (4, 2), (7, -2), (8, 1), (9, 1), (11, -2), (12, 1), (13, 1), (14, -1),
      (15, 2)],
  endC s 87 8 2 2 [(2, 2), (3, 2), (4, 2), (5, 2), (7, -2), (9, 2), (11, -2), (13, 2), (15, 2)],
  endC s 88 8 0 0 [(3, 2), (13, 1)]]

/-- The changes of the families, part 5. -/
def endChg5 (s : ℤ) : List Chg := [
  endC s 89 9 1 1 [(6, -1), (9, 1), (10, -1), (13, -1), (14, -1)],
  endC s 90 10 2 2 [(2, 2), (3, 2), (4, 2), (5, 2), (8, -2), (9, 2), (12, -2), (13, 2), (14, 2),
      (15, 2)],
  endC s 91 9 2 2 [(3, 2), (4, 2), (7, -2), (8, 1), (9, 1), (11, -1), (12, -1), (13, 1), (14, -1),
      (15, 1)],
  endC s 92 9 2 2 [(2, 2), (3, 2), (4, 2), (5, 2), (7, -2), (9, 2), (11, -2), (13, 2), (15, 2)],
  endC s 93 5 0 0 [(2, 2), (3, 2), (13, 2)],
  endC s 94 5 0 0 [(9, -1), (10, 1), (11, -1), (12, 1)],
  endC s 95 10 0 0 [(15, 1)],
  endC s 96 8 0 0 [(4, 2), (7, -1), (8, 1), (11, -1), (12, 1), (15, 2)],
  endC s 97 8 0 0 [(3, 2), (7, -1), (8, 1), (11, -1), (12, 1), (13, 1), (14, -1), (15, 1)],
  endC s 98 10 0 0 [(3, 2), (5, 2), (6, 2), (7, -1), (8, -1), (10, 1), (11, 1), (12, -2), (13, 2),
      (14, 1), (15, 1)],
  endC s 99 10 1 1 [(2, 2), (3, 2), (4, 2), (8, -1), (9, 1), (12, -1), (13, 2), (14, 2), (15, 2)],
  endC s 100 2 0 0 [(13, 1)],
  endC s 101 8 0 0 [(13, 1)],
  endC s 102 8 0 0 [(6, 1), (8, -1), (10, 1), (12, -1), (13, 1), (14, 1), (15, -1)],
  endC s 103 10 0 0 [(13, 1)],
  endC s 104 11 0 0 [(13, 1)],
  endC s 105 4 0 0 [(2, 2), (13, 1)],
  endC s 106 4 0 0 [(4, 2), (5, 2), (6, 1), (7, -1), (10, 1), (11, -1), (13, 1), (14, 2)]]

/-- The changes of the families, part 6. -/
def endChg6 (s : ℤ) : List Chg := [
  endC s 107 8 1 1 [(3, 2), (7, -1), (9, 1), (11, -1), (13, 1)],
  endC s 108 6 0 0 [(3, 2), (6, 1), (7, -1), (11, 1), (12, -1), (13, 2), (14, 1)],
  endC s 109 15 1 1 [(3, 2), (7, -1), (8, 1), (12, -1), (13, 1), (14, -1)],
  endC s 110 6 1 1 [(3, 2), (7, -1), (8, 1), (9, -1), (11, 1), (12, -1), (13, 1), (14, 1), (15, 1)],
  endC s 111 6 0 0 [(3, 2), (13, 1), (15, 1)],
  endC s 112 15 1 1 [(2, 2), (4, 2), (7, -1), (9, 1), (11, -1), (13, 1), (14, 1), (15, 1)],
  endC s 113 15 0 0 [(2, 2), (13, 1), (14, 1)],
  endC s 114 9 1 1 [(4, 2), (7, -1), (8, 1), (12, -1), (14, -1), (15, 1)],
  endC s 115 10 1 1 [(3, 2), (7, -1), (9, 1), (10, -1), (11, 1), (12, -1), (13, 1), (14, -1)],
  endC s 116 9 1 1 [(4, 2), (7, -1), (8, 1), (12, -1), (15, 1)],
  endC s 117 10 0 0 [(2, 2), (3, 2), (13, 2), (14, 1), (15, 1)],
  endC s 118 10 0 0 [(3, 2), (13, 1), (15, 1)],
  endC s 119 10 0 0 [(3, 2), (6, 1), (7, -1), (11, 1), (12, -1), (13, 2), (15, 1)],
  endC s 120 6 0 0 [(13, 1)],
  endC s 121 4 1 1 [(6, -1), (8, 1), (9, -1), (13, -1)],
  endC s 122 4 1 1 [(6, -1), (8, 1), (9, -1), (15, 1)],
  endC s 123 8 0 0 [(5, 2), (6, 1), (8, -1), (10, 1), (12, -1), (13, 1), (14, 1)]]

/-- **The products as combinations of the forms of the hosts**, for the external square `s t`. -/
def endChg (s : ℤ) : List Chg :=
  endChg1 s ++ (endChg2 s ++ (endChg3 s ++ (endChg4 s ++ (endChg5 s ++ endChg6 s))))

/-- The change for the label `κ`. -/
def chgOf (s : ℤ) (κ : ℕ) : Chg :=
  (endChg s).getD (κ / 16 ^ 14 - 17) (endC s 17 1 0 0 [(13, 1)])

/-- The check of a row: the label belongs to a further family, and the terms are those of the change
of the family. In the terms the parameter is `t` with `z = -s t`. -/
def rowOk (s : ℤ) (r : ℕ × ℕ × List (ℕ × ℕ × ℤ)) : Bool :=
  let m := chgOf s r.2.1
  decide (r.2.1 / 16 ^ 14 = m.k) && (decide (m.k < 124) && (decide (m.k' < 17) &&
  (decide (m.D = 1) && (Nat.ble (digSum 14 (m.num 14 r.2.1)) 2 &&
  ((List.range 14).all (fun a => bif Nat.blt a 11 then Nat.ble 2 (dgt r.2.1 a) else
    Nat.ble (dgt r.2.1 a) 6) &&
  (decide (m.ls = same11) && decide ((((expn m.fs (m.num 14 r.2.1)).filter fun u =>
    decide (u.2 ≠ 0)).map fun u => (m.base 14 r.2.1 - u.1 / 16, u.1 % 16, u.2)).Perm
      (r.2.2.map fun u => (u.1, u.2.1, (-s) ^ u.2.1 * u.2.2)))))))))

end QED.FourLoop.GroupV.OtherFive

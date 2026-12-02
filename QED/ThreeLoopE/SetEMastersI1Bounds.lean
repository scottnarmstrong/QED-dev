/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI1Def
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# Monomial bounds for the triple-cross period

To bound each numerator monomial on the chart where coordinate `j` is largest, select
16 monomials of `U` and 32 of `F`, with repetition. Their product's exponent in each
coordinate other than `j` is at most 16 times the numerator exponent plus 15. The
large coordinate supplies a bounded factor. Lean checks the integer counts below.
-/

public section

open scoped BigOperators

namespace QED.ThreeLoopE

private def i1Expand (l : List (Nat × Nat)) : List Nat :=
  l.flatMap fun (n, i) => List.replicate n i

private def i1UTerms : List (Nat × List (Fin 8)) :=
  [(1, [0, 1, 2]), (1, [0, 1, 3]), (1, [0, 1, 4]),
    (1, [0, 1, 7]), (1, [0, 2, 4]), (1, [0, 2, 6]),
    (1, [0, 2, 7]), (1, [0, 3, 4]), (1, [0, 3, 6]),
    (1, [0, 3, 7]), (1, [0, 4, 6]), (1, [0, 6, 7]),
    (1, [1, 2, 3]), (1, [1, 2, 5]), (1, [1, 2, 6]),
    (1, [1, 3, 4]), (1, [1, 3, 5]), (1, [1, 3, 6]),
    (1, [1, 3, 7]), (1, [1, 4, 5]), (1, [1, 4, 6]),
    (1, [1, 5, 7]), (1, [1, 6, 7]), (1, [2, 3, 4]),
    (1, [2, 3, 6]), (1, [2, 3, 7]), (1, [2, 4, 5]),
    (1, [2, 4, 6]), (1, [2, 5, 6]), (1, [2, 5, 7]),
    (1, [2, 6, 7]), (1, [3, 4, 5]), (1, [3, 5, 6]),
    (1, [3, 5, 7]), (1, [4, 5, 6]), (1, [5, 6, 7])]

private def i1FTerms : List (Nat × List (Fin 8)) :=
  [(1, [0, 0, 1, 2]), (1, [0, 0, 1, 3]), (1, [0, 0, 1, 4]),
    (1, [0, 0, 1, 7]), (1, [0, 0, 2, 4]), (1, [0, 0, 2, 6]),
    (1, [0, 0, 2, 7]), (1, [0, 0, 3, 4]), (1, [0, 0, 3, 6]),
    (1, [0, 0, 3, 7]), (1, [0, 0, 4, 6]), (1, [0, 0, 6, 7]),
    (1, [0, 1, 1, 2]), (1, [0, 1, 1, 3]), (1, [0, 1, 1, 4]),
    (1, [0, 1, 1, 7]), (1, [0, 1, 2, 2]), (2, [0, 1, 2, 3]),
    (2, [0, 1, 2, 4]), (2, [0, 1, 2, 6]), (2, [0, 1, 2, 7]),
    (1, [0, 1, 3, 3]), (4, [0, 1, 3, 4]), (2, [0, 1, 3, 6]),
    (2, [0, 1, 3, 7]), (1, [0, 1, 4, 4]), (2, [0, 1, 4, 6]),
    (2, [0, 1, 6, 7]), (1, [0, 2, 2, 4]), (1, [0, 2, 2, 6]),
    (1, [0, 2, 2, 7]), (2, [0, 2, 3, 4]), (2, [0, 2, 3, 6]),
    (2, [0, 2, 3, 7]), (1, [0, 2, 4, 4]), (2, [0, 2, 4, 6]),
    (2, [0, 2, 6, 7]), (1, [0, 3, 3, 4]), (1, [0, 3, 3, 6]),
    (1, [0, 3, 3, 7]), (1, [0, 3, 4, 4]), (2, [0, 3, 4, 6]),
    (1, [0, 4, 4, 6]), (1, [1, 1, 2, 3]), (1, [1, 1, 2, 5]),
    (1, [1, 1, 2, 6]), (1, [1, 1, 3, 4]), (1, [1, 1, 3, 5]),
    (1, [1, 1, 3, 6]), (1, [1, 1, 3, 7]), (1, [1, 1, 4, 5]),
    (1, [1, 1, 4, 6]), (1, [1, 1, 5, 7]), (1, [1, 1, 6, 7]),
    (1, [1, 2, 2, 3]), (1, [1, 2, 2, 5]), (1, [1, 2, 2, 6]),
    (1, [1, 2, 3, 3]), (2, [1, 2, 3, 4]), (2, [1, 2, 3, 5]),
    (2, [1, 2, 3, 6]), (2, [1, 2, 3, 7]), (2, [1, 2, 4, 5]),
    (2, [1, 2, 4, 6]), (2, [1, 2, 5, 7]), (2, [1, 2, 6, 7]),
    (1, [1, 3, 3, 4]), (1, [1, 3, 3, 5]), (1, [1, 3, 3, 6]),
    (1, [1, 3, 3, 7]), (1, [1, 3, 4, 4]), (2, [1, 3, 4, 5]),
    (2, [1, 3, 4, 6]), (2, [1, 3, 5, 7]), (1, [1, 4, 4, 5]),
    (1, [1, 4, 4, 6]), (1, [2, 2, 3, 4]), (1, [2, 2, 3, 6]),
    (1, [2, 2, 3, 7]), (1, [2, 2, 4, 5]), (1, [2, 2, 4, 6]),
    (1, [2, 2, 5, 6]), (1, [2, 2, 5, 7]), (1, [2, 2, 6, 7]),
    (1, [2, 3, 3, 4]), (1, [2, 3, 3, 6]), (1, [2, 3, 3, 7]),
    (1, [2, 3, 4, 4]), (2, [2, 3, 4, 5]), (2, [2, 3, 4, 6]),
    (2, [2, 3, 5, 6]), (2, [2, 3, 5, 7]), (1, [2, 4, 4, 5]),
    (1, [2, 4, 4, 6]), (2, [2, 4, 5, 6]), (1, [3, 3, 4, 5]),
    (1, [3, 3, 5, 6]), (1, [3, 3, 5, 7]), (1, [3, 4, 4, 5]),
    (2, [3, 4, 5, 6]), (1, [4, 4, 5, 6])]

private def i1QTerms : List (Int × List (Fin 8)) :=
  [(-1, [0, 2, 4]), (1, [0, 3, 7]), (1, [1, 2, 3]),
    (1, [1, 2, 5]), (1, [1, 3, 5]), (1, [1, 3, 7]),
    (1, [1, 4, 5]), (1, [1, 5, 7]), (1, [2, 3, 7]),
    (1, [2, 5, 7]), (1, [3, 5, 7])]

private def i1ChartTerms : List (List (List Nat × List Nat)) :=
  [[(i1Expand [(7, 0), (9, 7)],
     i1Expand [(7, 6), (8, 27), (11, 34), (6, 90)]),
    (i1Expand [(14, 14), (2, 21)],
     i1Expand [(15, 13), (13, 20), (3, 34), (1, 62)]),
    (i1Expand [(3, 0), (13, 28)],
     i1Expand [(5, 6), (3, 13), (15, 34), (1, 55), (5, 69), (1, 76), (1, 83), (1, 90)]),
    (i1Expand [(6, 7), (1, 14), (9, 21)],
     i1Expand [(5, 6), (2, 34), (13, 41), (5, 55), (6, 76), (1, 90)]),
    (i1Expand [(12, 7), (1, 14), (3, 35)],
     i1Expand [(1, 27), (18, 34), (12, 62), (1, 69)]),
    (i1Expand [(1, 0), (9, 7), (6, 35)],
     i1Expand [(7, 6), (2, 27), (5, 34), (12, 62), (6, 90)]),
    (i1Expand [(1, 14), (15, 28)],
     i1Expand [(1, 6), (5, 27), (8, 34), (15, 41), (3, 83)]),
    (i1Expand [(1, 14), (9, 21), (6, 35)],
     i1Expand [(8, 6), (10, 34), (5, 41), (2, 48), (1, 69), (6, 76)])],
   [(i1Expand [(15, 7), (1, 21)],
     i1Expand [(13, 6), (13, 27), (1, 69), (2, 90), (3, 97)]),
    (i1Expand [(14, 14), (2, 21)],
     i1Expand [(29, 13), (1, 20), (1, 27), (1, 69)]),
    (i1Expand [(1, 0), (15, 28)],
     i1Expand [(11, 6), (1, 13), (7, 34), (12, 69), (1, 76)]),
    (i1Expand [(9, 7), (7, 14)],
     i1Expand [(8, 6), (1, 13), (5, 41), (3, 48), (15, 97)]),
    (i1Expand [(13, 7), (3, 35)],
     i1Expand [(4, 27), (6, 34), (8, 41), (9, 62), (2, 69), (3, 97)]),
    (i1Expand [(5, 7), (10, 21), (1, 35)],
     i1Expand [(7, 6), (5, 27), (2, 34), (5, 41), (1, 76), (4, 90), (8, 97)]),
    (i1Expand [(1, 7), (12, 28), (3, 35)],
     i1Expand [(3, 6), (7, 27), (14, 41), (8, 69)]),
    (i1Expand [(3, 7), (1, 21), (12, 35)],
     i1Expand [(10, 6), (2, 27), (5, 34), (1, 42), (12, 69), (2, 97)])],
   [(i1Expand [(2, 0), (14, 7)],
     i1Expand [(14, 6), (2, 13), (1, 27), (1, 62), (14, 90)]),
    (i1Expand [(15, 14), (1, 21)],
     i1Expand [(11, 13), (4, 20), (5, 55), (2, 62), (10, 69)]),
    (i1Expand [(7, 0), (9, 28)],
     i1Expand [(7, 34), (3, 48), (5, 55), (13, 69), (1, 76), (2, 83), (1, 90)]),
    (i1Expand [(7, 7), (6, 14), (3, 21)],
     i1Expand [(3, 6), (9, 48), (3, 55), (8, 76), (9, 97)]),
    (i1Expand [(10, 7), (6, 14)],
     i1Expand [(5, 34), (15, 62), (10, 69), (2, 83)]),
    (i1Expand [(5, 0), (11, 21)],
     i1Expand [(5, 13), (5, 34), (3, 76), (15, 90), (4, 97)]),
    (i1Expand [(1, 14), (15, 28)],
     i1Expand [(15, 41), (4, 48), (6, 69), (7, 83)]),
    (i1Expand [(1, 7), (11, 21), (4, 35)],
     i1Expand [(6, 6), (2, 41), (8, 48), (4, 69), (12, 76)])],
   [(i1Expand [(9, 0), (6, 7), (1, 21)],
     i1Expand [(6, 6), (2, 13), (8, 27), (9, 62), (7, 90)]),
    (i1Expand [(1, 7), (12, 14), (3, 21)],
     i1Expand [(6, 13), (5, 20), (3, 27), (14, 62), (4, 69)]),
    (i1Expand [(1, 0), (15, 28)],
     i1Expand [(7, 13), (7, 34), (15, 55), (1, 69), (1, 76), (1, 97)]),
    (i1Expand [(4, 7), (12, 21)],
     i1Expand [(11, 41), (2, 48), (15, 55), (1, 90), (3, 97)]),
    (i1Expand [(12, 7), (1, 14), (3, 35)],
     i1Expand [(1, 27), (2, 34), (28, 62), (1, 69)]),
    (i1Expand [(11, 21), (4, 28), (1, 35)],
     i1Expand [(1, 0), (3, 6), (2, 7), (3, 13), (13, 62), (10, 90)]),
    (i1Expand [(16, 28)],
     i1Expand [(9, 27), (6, 41), (2, 48), (9, 62), (3, 69), (3, 83)]),
    (i1Expand [(16, 21)],
     i1Expand [(1, 6), (6, 20), (7, 34), (3, 48), (2, 55), (1, 62), (12, 90)])],
   [(i1Expand [(1, 0), (14, 7), (1, 21)],
     i1Expand [(6, 6), (10, 13), (8, 27), (1, 62), (7, 90)]),
    (i1Expand [(9, 14), (7, 21)],
     i1Expand [(14, 13), (1, 27), (5, 48), (6, 62), (6, 69)]),
    (i1Expand [(1, 0), (15, 28)],
     i1Expand [(7, 13), (7, 34), (15, 55), (1, 69), (1, 76), (1, 97)]),
    (i1Expand [(12, 7), (4, 21)],
     i1Expand [(3, 41), (10, 48), (6, 55), (2, 90), (11, 97)]),
    (i1Expand [(8, 7), (4, 21), (4, 35)],
     i1Expand [(7, 41), (4, 48), (15, 62), (4, 69), (2, 97)]),
    (i1Expand [(2, 16), (14, 21)],
     i1Expand [(1, 1), (5, 7), (3, 13), (4, 50), (15, 90), (1, 97), (3, 98)]),
    (i1Expand [(13, 28), (3, 35)],
     i1Expand [(1, 27), (13, 41), (14, 48), (2, 62), (2, 97)]),
    (i1Expand [(16, 21)],
     i1Expand [(3, 6), (6, 34), (3, 41), (6, 48), (6, 90), (8, 97)])],
   [(i1Expand [(15, 7), (1, 21)],
     i1Expand [(15, 6), (2, 13), (15, 27)]),
    (i1Expand [(8, 14), (8, 21)],
     i1Expand [(5, 13), (3, 20), (7, 27), (4, 62), (13, 69)]),
    (i1Expand [(5, 0), (1, 7), (10, 28)],
     i1Expand [(2, 13), (7, 34), (2, 48), (5, 55), (13, 69), (3, 83)]),
    (i1Expand [(10, 7), (3, 14), (3, 21)],
     i1Expand [(2, 6), (12, 48), (1, 69), (5, 76), (12, 97)]),
    (i1Expand [(2, 14), (7, 21), (7, 35)],
     i1Expand [(3, 27), (12, 34), (2, 48), (14, 69), (1, 90)]),
    (i1Expand [(2, 7), (14, 21)],
     i1Expand [(2, 6), (1, 20), (2, 27), (6, 34), (7, 48), (6, 90), (8, 97)]),
    (i1Expand [(1, 14), (10, 28), (5, 35)],
     i1Expand [(15, 41), (14, 48), (1, 69), (2, 83)]),
    (i1Expand [(1, 14), (10, 21), (5, 35)],
     i1Expand [(1, 6), (5, 27), (7, 34), (1, 41), (15, 69), (3, 83)])],
   [(i1Expand [(4, 0), (8, 7), (3, 21), (1, 35)],
     i1Expand [(6, 6), (7, 13), (5, 27), (9, 42), (5, 62)]),
    (i1Expand [(1, 7), (4, 14), (11, 21)],
     i1Expand [(7, 13), (3, 14), (4, 27), (7, 48), (11, 62)]),
    (i1Expand [(1, 21), (15, 28)],
     i1Expand [(15, 34), (15, 55), (2, 69)]),
    (i1Expand [(11, 7), (5, 21)],
     i1Expand [(1, 13), (3, 41), (9, 48), (6, 55), (3, 90), (10, 97)]),
    (i1Expand [(1, 7), (14, 21), (1, 35)],
     i1Expand [(2, 34), (9, 41), (3, 42), (2, 48), (13, 62), (3, 98)]),
    (i1Expand [(3, 21), (1, 28), (12, 35)],
     i1Expand [(6, 7), (3, 13), (5, 50), (12, 62), (2, 90), (4, 98)]),
    (i1Expand [(1, 28), (15, 35)],
     i1Expand [(3, 14), (12, 41), (3, 48), (14, 62)]),
    (i1Expand [(12, 21), (4, 35)],
     i1Expand [(10, 27), (5, 34), (8, 62), (1, 69), (1, 83), (6, 97), (1, 98)])],
   [(i1Expand [(13, 7), (3, 21)],
     i1Expand [(13, 6), (2, 13), (15, 27), (2, 62)]),
    (i1Expand [(3, 14), (13, 21)],
     i1Expand [(3, 13), (1, 20), (11, 27), (11, 62), (6, 69)]),
    (i1Expand [(1, 0), (15, 28)],
     i1Expand [(7, 13), (7, 34), (15, 55), (1, 69), (1, 76), (1, 97)]),
    (i1Expand [(16, 21)],
     i1Expand [(1, 6), (7, 13), (6, 41), (1, 69), (2, 76), (9, 90), (6, 97)]),
    (i1Expand [(11, 21), (5, 35)],
     i1Expand [(8, 27), (5, 34), (1, 41), (1, 42), (10, 62), (2, 69), (5, 97)]),
    (i1Expand [(5, 21), (11, 35)],
     i1Expand [(1, 0), (5, 6), (3, 27), (7, 50), (8, 62), (1, 90), (7, 97)]),
    (i1Expand [(5, 28), (11, 35)],
     i1Expand [(9, 27), (5, 41), (6, 48), (10, 62), (2, 97)]),
    (i1Expand [(16, 21)],
     i1Expand [(1, 6), (12, 27), (1, 34), (3, 62), (3, 83), (4, 91), (3, 97), (5, 98)])],
   [(i1Expand [(15, 7), (1, 21)],
     i1Expand [(17, 6), (1, 27), (14, 90)]),
    (i1Expand [(15, 14), (1, 21)],
     i1Expand [(1, 13), (14, 20), (2, 62), (15, 69)]),
    (i1Expand [(3, 0), (13, 28)],
     i1Expand [(5, 6), (2, 34), (2, 55), (10, 69), (11, 76), (2, 83)]),
    (i1Expand [(5, 7), (11, 14)],
     i1Expand [(4, 6), (2, 41), (1, 48), (2, 69), (8, 76), (15, 97)]),
    (i1Expand [(7, 7), (1, 21), (8, 35)],
     i1Expand [(8, 34), (4, 62), (9, 69), (2, 76), (7, 83), (2, 97)]),
    (i1Expand [(2, 7), (14, 21)],
     i1Expand [(3, 6), (6, 34), (1, 55), (15, 90), (7, 97)]),
    (i1Expand [(1, 14), (15, 28)],
     i1Expand [(15, 41), (4, 48), (6, 69), (7, 83)]),
    (i1Expand [(3, 7), (3, 21), (4, 29), (6, 35)],
     i1Expand [(3, 6), (6, 34), (12, 69), (9, 83), (2, 97)])],
   [(i1Expand [(2, 0), (14, 7)],
     i1Expand [(18, 6), (13, 27), (1, 90)]),
    (i1Expand [(11, 14), (5, 21)],
     i1Expand [(1, 13), (10, 20), (4, 27), (10, 62), (7, 69)]),
    (i1Expand [(1, 21), (15, 28)],
     i1Expand [(5, 6), (5, 34), (12, 55), (2, 69), (5, 76), (3, 97)]),
    (i1Expand [(9, 0), (7, 28)],
     i1Expand [(6, 41), (6, 62), (2, 83), (18, 97)]),
    (i1Expand [(2, 7), (6, 28), (8, 35)],
     i1Expand [(12, 34), (1, 41), (13, 62), (2, 69), (4, 97)]),
    (i1Expand [(3, 29), (13, 35)],
     i1Expand [(7, 6), (1, 34), (2, 55), (13, 62), (1, 83), (1, 90), (7, 97)]),
    (i1Expand [(11, 28), (5, 35)],
     i1Expand [(7, 27), (7, 41), (8, 62), (6, 83), (4, 97)]),
    (i1Expand [(11, 21), (5, 35)],
     i1Expand [(7, 6), (1, 27), (3, 62), (9, 83), (3, 91), (3, 97), (6, 98)])],
   [(i1Expand [(15, 7), (1, 21)],
     i1Expand [(13, 6), (13, 27), (2, 90), (4, 97)]),
    (i1Expand [(8, 14), (8, 21)],
     i1Expand [(5, 13), (3, 20), (7, 27), (4, 62), (13, 69)]),
    (i1Expand [(1, 0), (15, 28)],
     i1Expand [(4, 6), (6, 34), (11, 55), (3, 69), (3, 76), (5, 97)]),
    (i1Expand [(1, 7), (15, 21)],
     i1Expand [(2, 6), (10, 41), (4, 76), (5, 90), (11, 97)]),
    (i1Expand [(5, 7), (11, 35)],
     i1Expand [(4, 27), (6, 34), (9, 62), (2, 69), (11, 97)]),
    (i1Expand [(7, 21), (9, 35)],
     i1Expand [(4, 6), (2, 7), (3, 41), (8, 62), (3, 90), (11, 97), (1, 98)]),
    (i1Expand [(4, 28), (12, 35)],
     i1Expand [(3, 6), (1, 27), (8, 41), (4, 48), (6, 62), (1, 76), (9, 97)]),
    (i1Expand [(10, 21), (6, 35)],
     i1Expand [(1, 6), (5, 27), (7, 34), (1, 41), (3, 83), (15, 97)])]]

private def i1Monomial (y : Fin 8 → ℝ) (s : List (Fin 8)) : ℝ := (s.map y).prod

private theorem i1U_sum (y : Fin 8 → ℝ) :
    i1U y = (i1UTerms.map fun (c, l) => (c : ℝ) * i1Monomial y l).sum := by
  simp [i1U, i1UTerms, i1Monomial]
  ring

private theorem i1F_sum (y : Fin 8 → ℝ) :
    i1F y = (i1FTerms.map fun (c, l) => (c : ℝ) * i1Monomial y l).sum := by
  simp [i1F, i1FTerms, i1Monomial]
  ring

private theorem i1Q_sum (y : Fin 8 → ℝ) :
    i1Q y = (i1QTerms.map fun (c, l) => (c : ℝ) * i1Monomial y l).sum := by
  simp [i1Q, i1QTerms, i1Monomial]
  ring

private theorem i1Monomial_pos {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i) (l : List (Fin 8)) :
    0 < i1Monomial y l := by
  induction l with
  | nil => simp [i1Monomial]
  | cons a l ih => exact mul_pos (hy a) ih

private theorem i1Monomial_le_sum {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i)
    {l : List (Nat × List (Fin 8))} (hc : ∀ a ∈ l, 1 ≤ a.1)
    {s : List (Fin 8)} (hs : s ∈ l.map Prod.snd) :
    i1Monomial y s ≤ (l.map fun (c, t) => (c : ℝ) * i1Monomial y t).sum := by
  obtain ⟨⟨c, t⟩, ht, rfl⟩ := List.mem_map.mp hs
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc (c, t) ht
  refine (le_mul_of_one_le_left (i1Monomial_pos hy t).le hc').trans ?_
  apply List.single_le_sum
  · intro a ha
    obtain ⟨⟨k, s⟩, -, rfl⟩ := List.mem_map.mp ha
    exact mul_nonneg (Nat.cast_nonneg _) (i1Monomial_pos hy s).le
  · exact List.mem_map.mpr ⟨(c, t), ht, rfl⟩

private theorem i1Monomial_eq_pow_count (y : Fin 8 → ℝ) (l : List (Fin 8)) :
    i1Monomial y l = ∏ i, y i ^ l.count i := by
  rw [i1Monomial, Finset.prod_list_map_count]
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi =>
    by rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hi), pow_zero]

private def i1Chart (k : Fin 11) (j : Fin 8) : List (List (Fin 8)) × List (List (Fin 8)) :=
  let ids := (i1ChartTerms[k.val]?.getD [])[j.val]?.getD ([], [])
  (ids.1.map fun i => (i1UTerms[i]?.getD (0, [])).2,
   ids.2.map fun i => (i1FTerms[i]?.getD (0, [])).2)

private def i1QMonomial (k : Fin 11) : List (Fin 8) :=
  (i1QTerms[k.val]?.getD (0, [])).2

private def i1ChartCap (k : Fin 11) (j i : Fin 8) : ℕ :=
  (i1QMonomial k).count i * 16 + 15 + if i = j then 176 else 0

private def i1CheckChart (k : Fin 11) (j : Fin 8) : Bool :=
  let (us, fs) := i1Chart k j
  decide (us.length = 16 && fs.length = 32) &&
    us.all (fun s => decide (s ∈ i1UTerms.map Prod.snd)) &&
    fs.all (fun s => decide (s ∈ i1FTerms.map Prod.snd)) &&
    (List.ofFn fun i : Fin 8 =>
      decide (((us ++ fs).flatten).count i ≤ i1ChartCap k j i)).all id

private theorem i1CheckChart_true (k : Fin 11) (j : Fin 8) : i1CheckChart k j = true := by
  have step : ∀ k : Fin 11, ∀ j : Fin 8, i1CheckChart k j = true := by decide +kernel
  exact step k j

private theorem i1Chart_spec (k : Fin 11) (j : Fin 8) :
    (i1Chart k j).1.length = 16 ∧ (i1Chart k j).2.length = 32 ∧
    (∀ s ∈ (i1Chart k j).1, s ∈ i1UTerms.map Prod.snd) ∧
    (∀ s ∈ (i1Chart k j).2, s ∈ i1FTerms.map Prod.snd) ∧
    ∀ i : Fin 8, ((i1Chart k j).1 ++ (i1Chart k j).2).flatten.count i ≤ i1ChartCap k j i := by
  have h := i1CheckChart_true k j
  simp only [i1CheckChart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, id_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem i1Chart_denom {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i) (k : Fin 11) (j : Fin 8) :
    i1Monomial y ((i1Chart k j).1 ++ (i1Chart k j).2).flatten ≤ (i1U y * i1F y ^ 2) ^ 16 := by
  obtain ⟨hUL, hFL, hU, hF, -⟩ := i1Chart_spec k j
  have hUC : ∀ a ∈ i1UTerms, 1 ≤ a.1 := by decide +kernel
  have hFC : ∀ a ∈ i1FTerms, 1 ≤ a.1 := by decide +kernel
  have hu : ∀ s ∈ (i1Chart k j).1, i1Monomial y s ≤ i1U y := by
    intro s hs
    rw [i1U_sum]
    exact i1Monomial_le_sum hy hUC (hU s hs)
  have hf : ∀ s ∈ (i1Chart k j).2, i1Monomial y s ≤ i1F y := by
    intro s hs
    rw [i1F_sum]
    exact i1Monomial_le_sum hy hFC (hF s hs)
  have hu' : ((i1Chart k j).1.map (i1Monomial y)).prod ≤ i1U y ^ 16 := by
    simpa [List.prod_eq_pow_length, hUL] using List.prod_map_le_prod_map₀
      (i1Monomial y) (fun _ => i1U y) (fun s _ => (i1Monomial_pos hy s).le) hu
  have hf' : ((i1Chart k j).2.map (i1Monomial y)).prod ≤ i1F y ^ 32 := by
    simpa [List.prod_eq_pow_length, hFL] using List.prod_map_le_prod_map₀
      (i1Monomial y) (fun _ => i1F y) (fun s _ => (i1Monomial_pos hy s).le) hf
  have hnon (s : List (List (Fin 8))) : 0 ≤ (s.map (i1Monomial y)).prod :=
    List.prod_nonneg fun a ha => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.mp ha
      exact (i1Monomial_pos hy l).le
  rw [i1Monomial, List.map_flatten, List.prod_flatten, List.map_map]
  change (((i1Chart k j).1 ++ (i1Chart k j).2).map (i1Monomial y)).prod ≤ _
  rw [List.map_append, List.prod_append, mul_pow, ← pow_mul]
  exact mul_le_mul hu' hf' (hnon _) ((hnon _).trans hu')

/-- Both Symanzik polynomials are strictly positive in the positive orthant. -/
theorem i1UF_pos {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i) : 0 < i1U y ∧ 0 < i1F y := by
  constructor
  · rw [i1U_sum]
    exact (i1Monomial_pos hy [0, 1, 2]).trans_le
      (i1Monomial_le_sum hy (by decide +kernel) (by decide +kernel))
  · rw [i1F_sum]
    exact (i1Monomial_pos hy [0, 1, 2, 2]).trans_le
      (i1Monomial_le_sum hy (by decide +kernel) (by decide +kernel))

private theorem i1Chart_monomial {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i)
    (hy1 : ∀ i, y i ≤ 1) (k : Fin 11) (j : Fin 8) :
    (y j ^ 11 * i1Monomial y (i1QMonomial k) *
      (∏ i, y i) ^ (15 / 16 : ℝ)) ≤ i1U y * i1F y ^ 2 := by
  have hp : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hy i
  have hD := i1Chart_denom hy k j
  have hpos : 0 < i1U y * i1F y ^ 2 := by
    obtain ⟨hu, hf⟩ := i1UF_pos hy
    positivity
  apply le_of_pow_le_pow_left₀ (n := 16) (by decide) hpos.le
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hp.le,
    show (15 / 16 : ℝ) * (16 : ℕ) = (15 : ℕ) by norm_num, Real.rpow_natCast,
    ← pow_mul, i1Monomial_eq_pow_count]
  rw [i1Monomial_eq_pow_count] at hD
  refine le_trans (b := ∏ i, y i ^ i1ChartCap k j i) ?_ (le_trans ?_ hD)
  · apply le_of_eq
    simp only [i1ChartCap, pow_add, pow_mul, Finset.prod_mul_distrib, Finset.prod_pow]
    have hite : (∏ i : Fin 8, y i ^ (if i = j then 176 else 0 : ℕ)) = y j ^ 176 := by
      calc
        _ = ∏ i : Fin 8, if i = j then y i ^ 176 else 1 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases h : i = j <;> simp [h]
        _ = y j ^ 176 := Fintype.prod_ite_eq' j (fun i => y i ^ 176)
    rw [hite, ← pow_mul (y j) 11 16]
    ac_rfl
  · exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hy i).le _) fun i _ =>
      pow_le_pow_of_le_one (hy i).le (hy1 i) ((i1Chart_spec k j).2.2.2.2 i)

private theorem i1Monomial_div_le {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i)
    (hy1 : ∀ i, y i ≤ 1) {j : Fin 8} (hj : 1 / 8 ≤ y j) (k : Fin 11) :
    i1Monomial y (i1QMonomial k) / (i1U y * i1F y ^ 2) ≤
      8 ^ (11 : ℕ) * (∏ i, y i) ^ (-(15 / 16) : ℝ) := by
  have hp : 0 < ∏ i, y i := Finset.prod_pos fun i _ => hy i
  obtain ⟨hu, hf⟩ := i1UF_pos hy
  have hj' : 1 ≤ (8 : ℝ) ^ 11 * y j ^ 11 := by
    rw [← mul_pow, ← one_pow 11]
    exact pow_le_pow_left₀ zero_le_one (by linarith) _
  rw [Real.rpow_neg hp.le, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos hu (pow_pos hf _)) (Real.rpow_pos_of_pos hp _)).2
  calc
    _ ≤ ((8 : ℝ) ^ 11 * y j ^ 11) *
        (i1Monomial y (i1QMonomial k) * (∏ i, y i) ^ (15 / 16 : ℝ)) :=
      le_mul_of_one_le_left (mul_nonneg (i1Monomial_pos hy _).le (by positivity)) hj'
    _ = (8 : ℝ) ^ 11 * (y j ^ 11 * i1Monomial y (i1QMonomial k) *
         (∏ i, y i) ^ (15 / 16 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (i1Chart_monomial hy hy1 k j) (by positivity)

private theorem i1Q_fin_sum (y : Fin 8 → ℝ) :
    i1Q y = ∑ k : Fin 11, (i1QTerms[k.val]?.getD (0, [])).1 * i1Monomial y (i1QMonomial k) := by
  simp [i1Q_sum, Fin.sum_univ_succ, i1QTerms, i1QMonomial]

private theorem i1Q_coeff_abs (k : Fin 11) : |(i1QTerms[k.val]?.getD (0, [])).1| = 1 := by
  have h : ∀ k : Fin 11, |(i1QTerms[k.val]?.getD (0, [])).1| = 1 := by decide +kernel
  exact h k

/-- Uniform power bound for the absolute zero-regulator integrand on the interior simplex. -/
theorem abs_i1Q_div_le {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i) (hs : ∑ i, y i = 1) :
    |i1Q y| / (i1U y * i1F y ^ 2) ≤
      (11 * 8 ^ (11 : ℕ)) * (∏ i, y i) ^ (-(15 / 16) : ℝ) := by
  have hy1 (i : Fin 8) : y i ≤ 1 := hs ▸
    Finset.single_le_sum (f := y) (fun l _ => (hy l).le) (Finset.mem_univ _)
  have he : ∃ j : Fin 8, 1 / 8 ≤ y j := by
    by_contra! h
    have hlt : ∑ i : Fin 8, y i < ∑ _i : Fin 8, (1 / 8 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    norm_num [hs] at hlt
  obtain ⟨j, hj⟩ := he
  have hnum : |i1Q y| ≤ ∑ k : Fin 11, i1Monomial y (i1QMonomial k) := by
    rw [i1Q_fin_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_pos (i1Monomial_pos hy _), ← Int.cast_abs, i1Q_coeff_abs,
      Int.cast_one, one_mul]
  calc
    _ ≤ (∑ k : Fin 11, i1Monomial y (i1QMonomial k)) / (i1U y * i1F y ^ 2) :=
      div_le_div_of_nonneg_right hnum (by
        obtain ⟨hu, hf⟩ := i1UF_pos hy
        positivity)
    _ = ∑ k : Fin 11, i1Monomial y (i1QMonomial k) / (i1U y * i1F y ^ 2) :=
      Finset.sum_div _ _ _
    _ ≤ ∑ _k : Fin 11, (8 : ℝ) ^ 11 * (∏ i, y i) ^ (-(15 / 16) : ℝ) :=
      Finset.sum_le_sum fun k _ => i1Monomial_div_le hy hy1 hj k
    _ = _ := by simp [mul_assoc]

private theorem i1Product_sq_le_monomial {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i)
    (hy1 : ∀ i, y i ≤ 1) {l : List (Fin 8)} (hl : ∀ i, l.count i ≤ 2) :
    (∏ i, y i) ^ 2 ≤ i1Monomial y l := by
  rw [i1Monomial_eq_pow_count, ← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hy i).le _) fun i _ =>
    pow_le_pow_of_le_one (hy i).le (hy1 i) (hl i)

/-- A positive product lower bound for each Symanzik polynomial. -/
theorem i1Product_sq_le_UF {y : Fin 8 → ℝ} (hy : ∀ i, 0 < y i) (hy1 : ∀ i, y i ≤ 1) :
    (∏ i, y i) ^ 2 ≤ i1U y ∧ (∏ i, y i) ^ 2 ≤ i1F y := by
  rw [i1U_sum, i1F_sum]
  exact ⟨(i1Product_sq_le_monomial hy hy1 (l := [0, 1, 2]) (by decide +kernel)).trans
      (i1Monomial_le_sum hy (by decide +kernel) (by decide +kernel)),
    (i1Product_sq_le_monomial hy hy1 (l := [0, 1, 2, 2]) (by decide +kernel)).trans
      (i1Monomial_le_sum hy (by decide +kernel) (by decide +kernel))⟩

end QED.ThreeLoopE

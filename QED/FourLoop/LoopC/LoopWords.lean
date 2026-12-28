/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceList
public import QED.FourLoop.LoopC.Words

/-!
# Group IV(c): the closed loop as a sum of 150 words

The closed loop has no inner photon. So the product of its trace with the trace of the electron
line is a sum of traces of the line alone, in which the photons `0, 1, 2`, the external photon `3`
and the derivative `4` are replaced by letters. The signs are those of `FormalTrace`: the matrices
anticommute to `-2` times the scalar product, the numerator of a propagator is `M - slash v`, and
the trace of the unit matrix is `4`.

* `loopWords`: **the words and their coefficients**. The letters `1`, `3`, `5` are the momenta `l`,
  `l + k₁`, `l + k₃` of the closed loop, the letters `8`, `9` are contracted indices;
* `siteLetter`: the letter in the place of an index;
* `sum_loops`: **the closed loop, contracted with any line, is the sum over the words**, with a
  free factor for each of the four products of the loop;
* `sum_numer`: the same for the numerators of the products of `full`.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

/-- The words that begin with `1`. -/
def words1 : List (List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) := [
  ([1, 3, 5, 3, 5], [(2, 16, 0, [])]),
  ([1, 3, 5, 5, 3], [(2, -16, 0, [])]),
  ([1, 3, 8, 3, 8], [(2, -8, 0, [(5, 5)]), (2, -8, 2, [])]),
  ([1, 3, 8, 5, 8], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([1, 3, 8, 8, 3], [(2, 8, 0, [(5, 5)]), (2, 8, 2, [])]),
  ([1, 3, 8, 8, 5], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([1, 5, 3, 3, 5], [(2, 16, 0, [])]),
  ([1, 5, 3, 5, 3], [(2, -16, 0, [])]),
  ([1, 5, 8, 3, 8], [(1, -8, 0, [(5, 5)]), (1, -8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([1, 5, 8, 5, 8], [(2, 8, 0, [(3, 3)]), (2, 8, 2, [])]),
  ([1, 5, 8, 8, 3], [(1, 8, 0, [(5, 5)]), (1, 8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([1, 5, 8, 8, 5], [(2, -8, 0, [(3, 3)]), (2, -8, 2, [])]),
  ([1, 8, 3, 3, 8], [(2, -8, 0, [(5, 5)]), (2, -8, 2, [])]),
  ([1, 8, 3, 5, 8], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([1, 8, 3, 8, 3], [(2, 8, 0, [(5, 5)]), (2, 8, 2, [])]),
  ([1, 8, 3, 8, 5], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([1, 8, 5, 3, 8], [(1, 8, 0, [(5, 5)]), (1, 8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([1, 8, 5, 5, 8], [(2, 8, 0, [(3, 3)]), (2, 8, 2, [])]),
  ([1, 8, 5, 8, 3], [(1, -8, 0, [(5, 5)]), (1, -8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([1, 8, 5, 8, 5], [(2, -8, 0, [(3, 3)]), (2, -8, 2, [])]),
  ([1, 8, 8, 3, 5], [(2, -16, 0, [(3, 5)]), (2, -16, 2, []), (3, -8, 0, [(1, 1)]),
    (3, -8, 2, [])]),
  ([1, 8, 8, 5, 3], [(2, 16, 0, [(3, 5)]), (2, 16, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([1, 8, 9, 8, 9], [(0, -8, 0, [(3, 3), (3, 5)]), (0, -8, 2, [(3, 3)]), (0, -8, 2, [(3, 5)]),
    (0, -8, 4, []), (1, 8, 0, [(3, 5), (5, 5)]), (1, 8, 2, [(3, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (3, -8, 0, [(1, 1), (3, 5)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(3, 5)]),
    (3, -8, 4, [])]),
  ([1, 8, 9, 9, 8], [(0, 8, 0, [(3, 3), (3, 5)]), (0, 8, 2, [(3, 3)]), (0, 8, 2, [(3, 5)]),
    (0, 8, 4, []), (1, -8, 0, [(3, 5), (5, 5)]), (1, -8, 2, [(3, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (3, 8, 0, [(1, 1), (3, 5)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(3, 5)]),
    (3, 8, 4, [])])]

/-- The words that begin with `3`. -/
def words3 : List (List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) := [
  ([3, 1, 5, 3, 5], [(2, 16, 0, [])]),
  ([3, 1, 5, 5, 3], [(2, -16, 0, [])]),
  ([3, 1, 8, 3, 8], [(2, -8, 0, [(5, 5)]), (2, -8, 2, [])]),
  ([3, 1, 8, 5, 8], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([3, 1, 8, 8, 3], [(2, 8, 0, [(5, 5)]), (2, 8, 2, [])]),
  ([3, 1, 8, 8, 5], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([3, 5, 1, 3, 5], [(2, 16, 0, [])]),
  ([3, 5, 1, 5, 3], [(2, -16, 0, [])]),
  ([3, 5, 8, 1, 8], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (1, -8, 0, [(5, 5)]), (1, -8, 2, [])]),
  ([3, 5, 8, 8, 1], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (1, 8, 0, [(5, 5)]), (1, 8, 2, [])]),
  ([3, 8, 1, 3, 8], [(2, -8, 0, [(5, 5)]), (2, -8, 2, [])]),
  ([3, 8, 1, 5, 8], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([3, 8, 1, 8, 3], [(2, 8, 0, [(5, 5)]), (2, 8, 2, [])]),
  ([3, 8, 1, 8, 5], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([3, 8, 5, 1, 8], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (1, 8, 0, [(5, 5)]), (1, 8, 2, [])]),
  ([3, 8, 5, 8, 1], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (1, -8, 0, [(5, 5)]), (1, -8, 2, [])]),
  ([3, 8, 8, 1, 3], [(2, -8, 0, [(5, 5)]), (2, -8, 2, [])]),
  ([3, 8, 8, 1, 5], [(0, 8, 0, [(3, 3)]), (0, 8, 2, [])]),
  ([3, 8, 8, 3, 1], [(2, 8, 0, [(5, 5)]), (2, 8, 2, [])]),
  ([3, 8, 8, 3, 5], [(2, -16, 0, [(1, 5)]), (2, -16, 2, [])]),
  ([3, 8, 8, 5, 1], [(0, -8, 0, [(3, 3)]), (0, -8, 2, [])]),
  ([3, 8, 8, 5, 3], [(2, 16, 0, [(1, 5)]), (2, 16, 2, [])]),
  ([3, 8, 9, 8, 9], [(0, -8, 0, [(1, 5), (3, 3)]), (0, -8, 2, [(1, 5)]), (0, -8, 2, [(3, 3)]),
    (0, -8, 4, []), (1, 8, 0, [(1, 5), (5, 5)]), (1, 8, 2, [(1, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (3, -8, 0, [(1, 1), (1, 5)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 5)]),
    (3, -8, 4, [])]),
  ([3, 8, 9, 9, 8], [(0, 8, 0, [(1, 5), (3, 3)]), (0, 8, 2, [(1, 5)]), (0, 8, 2, [(3, 3)]),
    (0, 8, 4, []), (1, -8, 0, [(1, 5), (5, 5)]), (1, -8, 2, [(1, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (3, 8, 0, [(1, 1), (1, 5)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 5)]),
    (3, 8, 4, [])])]

/-- The words that begin with `5`. -/
def words5 : List (List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) := [
  ([5, 1, 3, 3, 5], [(2, -16, 0, [])]),
  ([5, 1, 3, 5, 3], [(2, 16, 0, [])]),
  ([5, 1, 8, 3, 8], [(1, 8, 0, [(5, 5)]), (1, 8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([5, 1, 8, 5, 8], [(2, -8, 0, [(3, 3)]), (2, -8, 2, [])]),
  ([5, 1, 8, 8, 3], [(1, -8, 0, [(5, 5)]), (1, -8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([5, 1, 8, 8, 5], [(2, 8, 0, [(3, 3)]), (2, 8, 2, [])]),
  ([5, 3, 1, 3, 5], [(2, 16, 0, [])]),
  ([5, 3, 1, 5, 3], [(2, -16, 0, [])]),
  ([5, 3, 8, 1, 8], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (1, -8, 0, [(5, 5)]), (1, -8, 2, [])]),
  ([5, 3, 8, 8, 1], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (1, 8, 0, [(5, 5)]), (1, 8, 2, [])]),
  ([5, 8, 1, 3, 8], [(1, 8, 0, [(5, 5)]), (1, 8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([5, 8, 1, 5, 8], [(2, 8, 0, [(3, 3)]), (2, 8, 2, [])]),
  ([5, 8, 1, 8, 3], [(1, -8, 0, [(5, 5)]), (1, -8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([5, 8, 1, 8, 5], [(2, -8, 0, [(3, 3)]), (2, -8, 2, [])]),
  ([5, 8, 3, 1, 8], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (1, -8, 0, [(5, 5)]), (1, -8, 2, [])]),
  ([5, 8, 3, 8, 1], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (1, 8, 0, [(5, 5)]), (1, 8, 2, [])]),
  ([5, 8, 8, 1, 3], [(1, 8, 0, [(5, 5)]), (1, 8, 2, [])]),
  ([5, 8, 8, 1, 5], [(2, -8, 0, [(3, 3)]), (2, -8, 2, [])]),
  ([5, 8, 8, 3, 1], [(1, -8, 0, [(5, 5)]), (1, -8, 2, [])]),
  ([5, 8, 8, 3, 5], [(2, 16, 0, [(1, 3)]), (2, 16, 2, [])]),
  ([5, 8, 8, 5, 1], [(2, 8, 0, [(3, 3)]), (2, 8, 2, [])]),
  ([5, 8, 8, 5, 3], [(2, -16, 0, [(1, 3)]), (2, -16, 2, [])]),
  ([5, 8, 9, 8, 9], [(0, 8, 0, [(1, 3), (3, 3)]), (0, 8, 2, [(1, 3)]), (0, 8, 2, [(3, 3)]),
    (0, 8, 4, []), (1, -8, 0, [(1, 3), (5, 5)]), (1, -8, 2, [(1, 3)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (3, 8, 0, [(1, 1), (1, 3)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 3)]),
    (3, 8, 4, [])]),
  ([5, 8, 9, 9, 8], [(0, -8, 0, [(1, 3), (3, 3)]), (0, -8, 2, [(1, 3)]), (0, -8, 2, [(3, 3)]),
    (0, -8, 4, []), (1, 8, 0, [(1, 3), (5, 5)]), (1, 8, 2, [(1, 3)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (3, -8, 0, [(1, 1), (1, 3)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 3)]),
    (3, -8, 4, [])])]

/-- The words that begin with `8, 1`. -/
def words81 : List (List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) := [
  ([8, 1, 3, 3, 8], [(2, 8, 0, [(5, 5)]), (2, 8, 2, [])]),
  ([8, 1, 3, 5, 8], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([8, 1, 3, 8, 3], [(2, -8, 0, [(5, 5)]), (2, -8, 2, [])]),
  ([8, 1, 3, 8, 5], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([8, 1, 5, 3, 8], [(1, -8, 0, [(5, 5)]), (1, -8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([8, 1, 5, 5, 8], [(2, 8, 0, [(3, 3)]), (2, 8, 2, [])]),
  ([8, 1, 5, 8, 3], [(1, 8, 0, [(5, 5)]), (1, 8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([8, 1, 5, 8, 5], [(2, -8, 0, [(3, 3)]), (2, -8, 2, [])]),
  ([8, 1, 8, 3, 5], [(2, 16, 0, [(3, 5)]), (2, 16, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([8, 1, 8, 5, 3], [(2, -16, 0, [(3, 5)]), (2, -16, 2, []), (3, -8, 0, [(1, 1)]),
    (3, -8, 2, [])]),
  ([8, 1, 9, 8, 9], [(0, -8, 0, [(3, 3), (3, 5)]), (0, -8, 2, [(3, 3)]), (0, -8, 2, [(3, 5)]),
    (0, -8, 4, []), (1, -8, 0, [(3, 5), (5, 5)]), (1, -8, 2, [(3, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (2, 8, 0, [(3, 3), (5, 5)]), (2, 8, 2, [(3, 3)]), (2, 8, 2, [(5, 5)]),
    (2, 8, 4, []), (3, 8, 0, [(1, 1), (3, 5)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(3, 5)]),
    (3, 8, 4, [])]),
  ([8, 1, 9, 9, 8], [(0, 8, 0, [(3, 3), (3, 5)]), (0, 8, 2, [(3, 3)]), (0, 8, 2, [(3, 5)]),
    (0, 8, 4, []), (1, 8, 0, [(3, 5), (5, 5)]), (1, 8, 2, [(3, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (2, -8, 0, [(3, 3), (5, 5)]), (2, -8, 2, [(3, 3)]), (2, -8, 2, [(5, 5)]),
    (2, -8, 4, []), (3, -8, 0, [(1, 1), (3, 5)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(3, 5)]),
    (3, -8, 4, [])])]

/-- The words that begin with `8, 3`. -/
def words83 : List (List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) := [
  ([8, 3, 1, 3, 8], [(2, -8, 0, [(5, 5)]), (2, -8, 2, [])]),
  ([8, 3, 1, 5, 8], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([8, 3, 1, 8, 3], [(2, 8, 0, [(5, 5)]), (2, 8, 2, [])]),
  ([8, 3, 1, 8, 5], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([8, 3, 5, 1, 8], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (1, 8, 0, [(5, 5)]), (1, 8, 2, [])]),
  ([8, 3, 5, 8, 1], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (1, -8, 0, [(5, 5)]), (1, -8, 2, [])]),
  ([8, 3, 8, 1, 3], [(2, -8, 0, [(5, 5)]), (2, -8, 2, [])]),
  ([8, 3, 8, 1, 5], [(0, 8, 0, [(3, 3)]), (0, 8, 2, [])]),
  ([8, 3, 8, 3, 1], [(2, 8, 0, [(5, 5)]), (2, 8, 2, [])]),
  ([8, 3, 8, 3, 5], [(2, -16, 0, [(1, 5)]), (2, -16, 2, [])]),
  ([8, 3, 8, 5, 1], [(0, -8, 0, [(3, 3)]), (0, -8, 2, [])]),
  ([8, 3, 8, 5, 3], [(2, 16, 0, [(1, 5)]), (2, 16, 2, [])]),
  ([8, 3, 9, 8, 9], [(0, 8, 0, [(1, 5), (3, 3)]), (0, 8, 2, [(1, 5)]), (0, 8, 2, [(3, 3)]),
    (0, 8, 4, []), (1, 8, 0, [(1, 5), (5, 5)]), (1, 8, 2, [(1, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (3, -8, 0, [(1, 1), (1, 5)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 5)]),
    (3, -8, 4, [])]),
  ([8, 3, 9, 9, 8], [(0, -8, 0, [(1, 5), (3, 3)]), (0, -8, 2, [(1, 5)]), (0, -8, 2, [(3, 3)]),
    (0, -8, 4, []), (1, -8, 0, [(1, 5), (5, 5)]), (1, -8, 2, [(1, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (3, 8, 0, [(1, 1), (1, 5)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 5)]),
    (3, 8, 4, [])])]

/-- The words that begin with `8, 5`. -/
def words85 : List (List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) := [
  ([8, 5, 1, 3, 8], [(1, -8, 0, [(5, 5)]), (1, -8, 2, []), (3, -8, 0, [(1, 1)]), (3, -8, 2, [])]),
  ([8, 5, 1, 5, 8], [(2, 8, 0, [(3, 3)]), (2, 8, 2, [])]),
  ([8, 5, 1, 8, 3], [(1, 8, 0, [(5, 5)]), (1, 8, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([8, 5, 1, 8, 5], [(2, -8, 0, [(3, 3)]), (2, -8, 2, [])]),
  ([8, 5, 3, 1, 8], [(0, 8, 0, [(3, 3)]), (0, 8, 2, []), (1, 8, 0, [(5, 5)]), (1, 8, 2, [])]),
  ([8, 5, 3, 8, 1], [(0, -8, 0, [(3, 3)]), (0, -8, 2, []), (1, -8, 0, [(5, 5)]), (1, -8, 2, [])]),
  ([8, 5, 8, 1, 3], [(1, -8, 0, [(5, 5)]), (1, -8, 2, [])]),
  ([8, 5, 8, 1, 5], [(2, 8, 0, [(3, 3)]), (2, 8, 2, [])]),
  ([8, 5, 8, 3, 1], [(1, 8, 0, [(5, 5)]), (1, 8, 2, [])]),
  ([8, 5, 8, 3, 5], [(2, -16, 0, [(1, 3)]), (2, -16, 2, [])]),
  ([8, 5, 8, 5, 1], [(2, -8, 0, [(3, 3)]), (2, -8, 2, [])]),
  ([8, 5, 8, 5, 3], [(2, 16, 0, [(1, 3)]), (2, 16, 2, [])]),
  ([8, 5, 9, 8, 9], [(0, 8, 0, [(1, 3), (3, 3)]), (0, 8, 2, [(1, 3)]), (0, 8, 2, [(3, 3)]),
    (0, 8, 4, []), (1, 8, 0, [(1, 3), (5, 5)]), (1, 8, 2, [(1, 3)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (3, -8, 0, [(1, 1), (1, 3)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 3)]),
    (3, -8, 4, [])]),
  ([8, 5, 9, 9, 8], [(0, -8, 0, [(1, 3), (3, 3)]), (0, -8, 2, [(1, 3)]), (0, -8, 2, [(3, 3)]),
    (0, -8, 4, []), (1, -8, 0, [(1, 3), (5, 5)]), (1, -8, 2, [(1, 3)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (3, 8, 0, [(1, 1), (1, 3)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 3)]),
    (3, 8, 4, [])])]

/-- The words that begin with `8, 8`. -/
def words88 : List (List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) := [
  ([8, 8, 1, 3, 5], [(2, -16, 0, [(3, 5)]), (2, -16, 2, []), (3, -8, 0, [(1, 1)]),
    (3, -8, 2, [])]),
  ([8, 8, 1, 5, 3], [(2, 16, 0, [(3, 5)]), (2, 16, 2, []), (3, 8, 0, [(1, 1)]), (3, 8, 2, [])]),
  ([8, 8, 3, 1, 3], [(2, 8, 0, [(5, 5)]), (2, 8, 2, [])]),
  ([8, 8, 3, 1, 5], [(0, -8, 0, [(3, 3)]), (0, -8, 2, [])]),
  ([8, 8, 3, 3, 1], [(2, -8, 0, [(5, 5)]), (2, -8, 2, [])]),
  ([8, 8, 3, 3, 5], [(2, 16, 0, [(1, 5)]), (2, 16, 2, [])]),
  ([8, 8, 3, 5, 1], [(0, 8, 0, [(3, 3)]), (0, 8, 2, [])]),
  ([8, 8, 3, 5, 3], [(2, -16, 0, [(1, 5)]), (2, -16, 2, [])]),
  ([8, 8, 5, 1, 3], [(1, -8, 0, [(5, 5)]), (1, -8, 2, [])]),
  ([8, 8, 5, 1, 5], [(2, 8, 0, [(3, 3)]), (2, 8, 2, [])]),
  ([8, 8, 5, 3, 1], [(1, 8, 0, [(5, 5)]), (1, 8, 2, [])]),
  ([8, 8, 5, 3, 5], [(2, -16, 0, [(1, 3)]), (2, -16, 2, [])]),
  ([8, 8, 5, 5, 1], [(2, -8, 0, [(3, 3)]), (2, -8, 2, [])]),
  ([8, 8, 5, 5, 3], [(2, 16, 0, [(1, 3)]), (2, 16, 2, [])]),
  ([8, 8, 9, 1, 9], [(0, 8, 0, [(3, 3), (3, 5)]), (0, 8, 2, [(3, 3)]), (0, 8, 2, [(3, 5)]),
    (0, 8, 4, []), (1, 8, 0, [(3, 5), (5, 5)]), (1, 8, 2, [(3, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (2, -8, 0, [(3, 3), (5, 5)]), (2, -8, 2, [(3, 3)]), (2, -8, 2, [(5, 5)]),
    (2, -8, 4, [])]),
  ([8, 8, 9, 3, 9], [(1, -8, 0, [(1, 5), (5, 5)]), (1, -8, 2, [(1, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (2, 8, 0, [(1, 3), (5, 5)]), (2, 8, 2, [(1, 3)]), (2, 8, 2, [(5, 5)]),
    (2, 8, 4, []), (3, 8, 0, [(1, 1), (1, 5)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 5)]),
    (3, 8, 4, [])]),
  ([8, 8, 9, 5, 9], [(0, -8, 0, [(1, 3), (3, 3)]), (0, -8, 2, [(1, 3)]), (0, -8, 2, [(3, 3)]),
    (0, -8, 4, []), (2, 8, 0, [(1, 5), (3, 3)]), (2, 8, 2, [(1, 5)]), (2, 8, 2, [(3, 3)]),
    (2, 8, 4, []), (3, -8, 0, [(1, 1), (1, 3)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 3)]),
    (3, -8, 4, [])]),
  ([8, 8, 9, 9, 1], [(0, -8, 0, [(3, 3), (3, 5)]), (0, -8, 2, [(3, 3)]), (0, -8, 2, [(3, 5)]),
    (0, -8, 4, []), (1, -8, 0, [(3, 5), (5, 5)]), (1, -8, 2, [(3, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (2, 8, 0, [(3, 3), (5, 5)]), (2, 8, 2, [(3, 3)]), (2, 8, 2, [(5, 5)]),
    (2, 8, 4, [])]),
  ([8, 8, 9, 9, 3], [(1, 8, 0, [(1, 5), (5, 5)]), (1, 8, 2, [(1, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (2, -8, 0, [(1, 3), (5, 5)]), (2, -8, 2, [(1, 3)]), (2, -8, 2, [(5, 5)]),
    (2, -8, 4, []), (3, -8, 0, [(1, 1), (1, 5)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 5)]),
    (3, -8, 4, [])]),
  ([8, 8, 9, 9, 5], [(0, 8, 0, [(1, 3), (3, 3)]), (0, 8, 2, [(1, 3)]), (0, 8, 2, [(3, 3)]),
    (0, 8, 4, []), (2, -8, 0, [(1, 5), (3, 3)]), (2, -8, 2, [(1, 5)]), (2, -8, 2, [(3, 3)]),
    (2, -8, 4, []), (3, 8, 0, [(1, 1), (1, 3)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 3)]),
    (3, 8, 4, [])])]

/-- The words that begin with `8, 9`. -/
def words89 : List (List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) := [
  ([8, 9, 1, 8, 9], [(0, 8, 0, [(3, 3), (3, 5)]), (0, 8, 2, [(3, 3)]), (0, 8, 2, [(3, 5)]),
    (0, 8, 4, []), (1, -8, 0, [(3, 5), (5, 5)]), (1, -8, 2, [(3, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (3, -8, 0, [(1, 1), (3, 5)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(3, 5)]),
    (3, -8, 4, [])]),
  ([8, 9, 1, 9, 8], [(0, -8, 0, [(3, 3), (3, 5)]), (0, -8, 2, [(3, 3)]), (0, -8, 2, [(3, 5)]),
    (0, -8, 4, []), (1, 8, 0, [(3, 5), (5, 5)]), (1, 8, 2, [(3, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (3, 8, 0, [(1, 1), (3, 5)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(3, 5)]),
    (3, 8, 4, [])]),
  ([8, 9, 3, 8, 9], [(0, -8, 0, [(1, 5), (3, 3)]), (0, -8, 2, [(1, 5)]), (0, -8, 2, [(3, 3)]),
    (0, -8, 4, []), (1, 8, 0, [(1, 5), (5, 5)]), (1, 8, 2, [(1, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (3, 8, 0, [(1, 1), (1, 5)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 5)]),
    (3, 8, 4, [])]),
  ([8, 9, 3, 9, 8], [(0, 8, 0, [(1, 5), (3, 3)]), (0, 8, 2, [(1, 5)]), (0, 8, 2, [(3, 3)]),
    (0, 8, 4, []), (1, -8, 0, [(1, 5), (5, 5)]), (1, -8, 2, [(1, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (3, -8, 0, [(1, 1), (1, 5)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 5)]),
    (3, -8, 4, [])]),
  ([8, 9, 5, 8, 9], [(0, 8, 0, [(1, 3), (3, 3)]), (0, 8, 2, [(1, 3)]), (0, 8, 2, [(3, 3)]),
    (0, 8, 4, []), (1, -8, 0, [(1, 3), (5, 5)]), (1, -8, 2, [(1, 3)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (3, -8, 0, [(1, 1), (1, 3)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 3)]),
    (3, -8, 4, [])]),
  ([8, 9, 5, 9, 8], [(0, -8, 0, [(1, 3), (3, 3)]), (0, -8, 2, [(1, 3)]), (0, -8, 2, [(3, 3)]),
    (0, -8, 4, []), (1, 8, 0, [(1, 3), (5, 5)]), (1, 8, 2, [(1, 3)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (3, 8, 0, [(1, 1), (1, 3)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 3)]),
    (3, 8, 4, [])]),
  ([8, 9, 8, 1, 9], [(0, -8, 0, [(3, 3), (3, 5)]), (0, -8, 2, [(3, 3)]), (0, -8, 2, [(3, 5)]),
    (0, -8, 4, []), (1, 8, 0, [(3, 5), (5, 5)]), (1, 8, 2, [(3, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, [])]),
  ([8, 9, 8, 3, 9], [(1, -8, 0, [(1, 5), (5, 5)]), (1, -8, 2, [(1, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (2, 8, 0, [(1, 3), (5, 5)]), (2, 8, 2, [(1, 3)]), (2, 8, 2, [(5, 5)]),
    (2, 8, 4, []), (3, -8, 0, [(1, 1), (1, 5)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 5)]),
    (3, -8, 4, [])]),
  ([8, 9, 8, 5, 9], [(0, 8, 0, [(1, 3), (3, 3)]), (0, 8, 2, [(1, 3)]), (0, 8, 2, [(3, 3)]),
    (0, 8, 4, []), (2, -8, 0, [(1, 5), (3, 3)]), (2, -8, 2, [(1, 5)]), (2, -8, 2, [(3, 3)]),
    (2, -8, 4, []), (3, 8, 0, [(1, 1), (1, 3)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 3)]),
    (3, 8, 4, [])]),
  ([8, 9, 8, 9, 1], [(0, 8, 0, [(3, 3), (3, 5)]), (0, 8, 2, [(3, 3)]), (0, 8, 2, [(3, 5)]),
    (0, 8, 4, []), (1, -8, 0, [(3, 5), (5, 5)]), (1, -8, 2, [(3, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, [])]),
  ([8, 9, 8, 9, 3], [(1, 8, 0, [(1, 5), (5, 5)]), (1, 8, 2, [(1, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (2, -8, 0, [(1, 3), (5, 5)]), (2, -8, 2, [(1, 3)]), (2, -8, 2, [(5, 5)]),
    (2, -8, 4, []), (3, 8, 0, [(1, 1), (1, 5)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 5)]),
    (3, 8, 4, [])]),
  ([8, 9, 8, 9, 5], [(0, -8, 0, [(1, 3), (3, 3)]), (0, -8, 2, [(1, 3)]), (0, -8, 2, [(3, 3)]),
    (0, -8, 4, []), (2, 8, 0, [(1, 5), (3, 3)]), (2, 8, 2, [(1, 5)]), (2, 8, 2, [(3, 3)]),
    (2, 8, 4, []), (3, -8, 0, [(1, 1), (1, 3)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 3)]),
    (3, -8, 4, [])]),
  ([8, 9, 9, 1, 8], [(0, -8, 0, [(3, 3), (3, 5)]), (0, -8, 2, [(3, 3)]), (0, -8, 2, [(3, 5)]),
    (0, -8, 4, []), (1, -8, 0, [(3, 5), (5, 5)]), (1, -8, 2, [(3, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (2, 8, 0, [(3, 3), (5, 5)]), (2, 8, 2, [(3, 3)]), (2, 8, 2, [(5, 5)]),
    (2, 8, 4, [])]),
  ([8, 9, 9, 3, 8], [(1, 8, 0, [(1, 5), (5, 5)]), (1, 8, 2, [(1, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (2, -8, 0, [(1, 3), (5, 5)]), (2, -8, 2, [(1, 3)]), (2, -8, 2, [(5, 5)]),
    (2, -8, 4, []), (3, 8, 0, [(1, 1), (1, 5)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 5)]),
    (3, 8, 4, [])]),
  ([8, 9, 9, 5, 8], [(0, 8, 0, [(1, 3), (3, 3)]), (0, 8, 2, [(1, 3)]), (0, 8, 2, [(3, 3)]),
    (0, 8, 4, []), (2, -8, 0, [(1, 5), (3, 3)]), (2, -8, 2, [(1, 5)]), (2, -8, 2, [(3, 3)]),
    (2, -8, 4, []), (3, -8, 0, [(1, 1), (1, 3)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 3)]),
    (3, -8, 4, [])]),
  ([8, 9, 9, 8, 1], [(0, 8, 0, [(3, 3), (3, 5)]), (0, 8, 2, [(3, 3)]), (0, 8, 2, [(3, 5)]),
    (0, 8, 4, []), (1, 8, 0, [(3, 5), (5, 5)]), (1, 8, 2, [(3, 5)]), (1, 8, 2, [(5, 5)]),
    (1, 8, 4, []), (2, -8, 0, [(3, 3), (5, 5)]), (2, -8, 2, [(3, 3)]), (2, -8, 2, [(5, 5)]),
    (2, -8, 4, [])]),
  ([8, 9, 9, 8, 3], [(1, -8, 0, [(1, 5), (5, 5)]), (1, -8, 2, [(1, 5)]), (1, -8, 2, [(5, 5)]),
    (1, -8, 4, []), (2, 8, 0, [(1, 3), (5, 5)]), (2, 8, 2, [(1, 3)]), (2, 8, 2, [(5, 5)]),
    (2, 8, 4, []), (3, -8, 0, [(1, 1), (1, 5)]), (3, -8, 2, [(1, 1)]), (3, -8, 2, [(1, 5)]),
    (3, -8, 4, [])]),
  ([8, 9, 9, 8, 5], [(0, -8, 0, [(1, 3), (3, 3)]), (0, -8, 2, [(1, 3)]), (0, -8, 2, [(3, 3)]),
    (0, -8, 4, []), (2, 8, 0, [(1, 5), (3, 3)]), (2, 8, 2, [(1, 5)]), (2, 8, 2, [(3, 3)]),
    (2, 8, 4, []), (3, 8, 0, [(1, 1), (1, 3)]), (3, 8, 2, [(1, 1)]), (3, 8, 2, [(1, 3)]),
    (3, 8, 4, [])])]

/-- **The words of the closed loop.** A word is the list of the letters in the places of the indices
`0, …, 4`. A term `(q, c, n, s)` of its coefficient is the product of the integer `c`, the power
`n` of the mass of the loop, and the scalar products `s` of the letters; it belongs to the product
number `q` of the loop. The end of the line is `N γ₄ γ₃ N`; both orders are contained in the
words. -/
def loopWords : List (List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) :=
  words1 ++ words3 ++ words5 ++ words81 ++ words83 ++ words85 ++ words88 ++ words89

/-- The lines of the product number `q` of the loop. -/
def loopDen (q : ℕ) : List ℕ :=
  [[10, 10, 10, 11, 9], [10, 11, 11, 11, 9], [10, 10, 11, 11, 9], [10, 11, 9, 9, 9]].getD q []

/-- The vector with the number `c`. -/
def loopVec (l : Mom) (c : ℕ) : Mom := if c = 1 then l else if c = 3 then l + k₁ else l + k₃

/-- The letter in the place of the index `q`, for the word `w` and the vectors `v`. The other
indices remain. -/
def siteLetter {V : Type*} (v : ℕ → V) (w : List ℕ) (q : ℕ) : Letter V :=
  match w[q]? with
  | some c => if c < 8 then .vec (v c) else .idx c
  | none => .idx q

/-! ### The computation -/

/-- The closed loop with numbers for the vectors: the number of the product, the sign, the word. -/
def loopSym : List (ℕ × ℤ × List (Factor ℕ)) :=
  let i (q : ℕ) : Factor ℕ := .site (.idx q)
  [(0, -1, [i 0, .prop 3, i 4, .prop 3, i 3, .prop 3, i 1, .prop 5, i 2, .prop 1]),
    (1, -1, [i 0, .prop 3, i 1, .prop 5, i 4, .prop 5, i 3, .prop 5, i 2, .prop 1]),
    (2, -1, [i 0, .prop 3, i 4, .prop 3, i 1, .prop 5, i 3, .prop 5, i 2, .prop 1]),
    (3, 1, [i 0, .prop 3, i 1, .prop 5, i 2, .prop 1, i 3, .prop 1, i 4, .prop 1])]

theorem loops_eq (l : Mom) : loops l =
    loopSym.map fun a => ⟨a.2.1, a.2.2.map (Factor.over (loopVec l)), loopDen a.1⟩ := rfl

/-- What a term depends on, except for the integer. -/
structure Key where
  /-- The number of the product of the loop. -/
  num : ℕ
  /-- The power of the mass. -/
  pow : ℕ
  /-- The scalar products. -/
  dots : List (ℕ × ℕ)
  /-- The word. -/
  word : List ℕ
  deriving DecidableEq

/-- The number of a key. The last product makes the search tree flat. -/
def Key.code (k : Key) : ℕ :=
  ((k.word.foldl (fun a c => 16 * a + c)
    (16 * (16 * k.dots.foldl (fun a p => 256 * a + 16 * p.1 + p.2) 1 + k.num) + k.pow)) *
      11400714819323198485) % 18446744073709551616

/-- The key with a number: the inverse of `Key.code` for the keys that occur. -/
def Key.ofCode (n : ℕ) : Key :=
  let n := n * 17428512612931826493 % 18446744073709551616
  let s := n / 268435456
  let p (n : ℕ) : ℕ × ℕ := (n / 16 % 16, n % 16)
  ⟨n / 16777216 % 16, n / 1048576 % 16,
    if s = 1 then [] else if s < 512 then [p s] else [p (s / 256), p s],
    [n / 65536 % 16, n / 4096 % 16, n / 256 % 16, n / 16 % 16, n % 16]⟩

/-- The scalar products in a fixed order. -/
def sortDots (s : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match s.map fun p => if p.1 ≤ p.2 then p else (p.2, p.1) with
  | [p, q] => if 16 * p.1 + p.2 ≤ 16 * q.1 + q.2 then [p, q] else [q, p]
  | s => s

/-- The letters in the places of the first five indices. -/
def sites (t : Entry) : List (Letter ℕ) :=
  [look t.subs 0, look t.subs 1, look t.subs 2, look t.subs 3, look t.subs 4]

/-- The first index in a list of letters that is not `p`, or `e`. -/
def firstIdx (p e : ℕ) : List (Letter ℕ) → ℕ
  | [] => e
  | .vec _ :: s => firstIdx p e s
  | .idx r :: s => if r = p then firstIdx p e s else r

/-- The first index is called `8`, the other one `9`. -/
def letterCode (p : ℕ) : Letter ℕ → ℕ
  | .vec c => c
  | .idx r => if r = p then 8 else 9

/-- The key of a term. -/
def keyOf (n : ℕ) (t : Entry) : Key :=
  let s := sites t
  let p := firstIdx 9 8 s
  ⟨n, t.pow, sortDots t.dots, s.map (letterCode p)⟩

/-- The term replaces only the first five indices, by vectors and at most two indices. -/
def FineTerm (t : Entry) : Bool :=
  let s := sites t
  let p := firstIdx 9 8 s
  let q := firstIdx p 9 s
  t.subs.all (fun a => decide (a.1 < 5)) && (decide (p < 5 ∨ p = 8) && (decide (q < 5 ∨ q = 9) &&
    (decide (p ≠ q) && s.all fun z => match z with
      | .vec c => decide (c < 8)
      | .idx r => decide (r = p ∨ r = q))))

/-- The indices `3` and `4` are exchanged. -/
def swapEnd (t : Entry) : Entry :=
  ⟨-t.coef, t.pow, t.dots, (3, look t.subs 4) :: (4, look t.subs 3) :: t.subs⟩

/-- The terms of the product `a` of the loop for both words of the end. -/
def termsOf (a : ℕ × ℤ × List (Factor ℕ)) : List Entry :=
  entries a.2.2 ++ (entries a.2.2).map swapEnd

/-- All terms before the collection. -/
def loopTerms : List (ℤ × Key) := loopSym.flatMap fun a =>
  (termsOf a).map fun t => (a.2.1 * t.coef, keyOf a.1 t)

/-- The terms of the table. -/
def tableTerms : List (ℤ × Key) := loopWords.flatMap fun w =>
  w.2.map fun t => (t.2.1, ⟨t.1, t.2.2.1, t.2.2.2, w.1⟩)

theorem fine_all : (loopSym.all fun a => (termsOf a).all FineTerm) = true := by decide +kernel

theorem table_check : sameSum Key.code Key.ofCode loopTerms tableTerms = true := by decide +kernel

/-! ### The computation proves the statement -/

section Proof

variable {V R : Type*} [CommRing R] {d M m : R} {B : V → V → R}

theorem dotsVal_sortDots (hB : ∀ v w, B v w = B w v) (v : ℕ → V) (s : List (ℕ × ℕ)) :
    dotsVal B v (sortDots s) = dotsVal B v s := by
  have h : dotsVal B v (s.map fun p => if p.1 ≤ p.2 then p else (p.2, p.1)) = dotsVal B v s := by
    rw [dotsVal, List.map_map, dotsVal]
    refine congrArg _ (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · exact hB _ _
  rw [sortDots, ← h]
  split
  · rename_i p q e
    rw [e]
    split_ifs
    · rfl
    · simp [dotsVal, mul_comm]
  · rfl

theorem look_eq {s : List (ℕ × Letter ℕ)} (h : s.all (fun a => decide (a.1 < 5)) = true) {q : ℕ}
    (hq : 5 ≤ q) : look s q = .idx q := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [look, ite_eq_right (by omega), ih h.2]

/-- The change of names that takes `p` to `8` and `q` to `9`. -/
def names (p q : ℕ) : Equiv.Perm ℕ := Equiv.swap p 8 * Equiv.swap q 9

/-- The names `p` and `q` of the two indices become `8` and `9`. -/
theorem digit_on {p q : ℕ} (hp : p < 5 ∨ p = 8) (hq : q < 5 ∨ q = 9) (hpq : p ≠ q) (v : ℕ → V)
    {z : Letter ℕ} (hz : (match z with
      | .vec c => decide (c < 8)
      | .idx r => decide (r = p ∨ r = q)) = true) :
    (z.on v).sub (rename (names p q)) =
      if letterCode p z < 8 then .vec (v (letterCode p z)) else .idx (letterCode p z) := by
  rcases z with c | r
  · have h : c < 8 := by simpa using hz
    exact (ite_eq_left (c := c < 8) h).symm
  · have h : r = p ∨ r = q := by simpa using hz
    change Letter.idx (names p q r) = _
    rw [names, Equiv.Perm.mul_apply]
    by_cases e : r = p
    · subst e
      rw [Equiv.swap_apply_of_ne_of_ne hpq (by omega), Equiv.swap_apply_left]
      simp [letterCode]
    · obtain rfl := h.resolve_left e
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp [letterCode, e]

theorem ne_of_count {w : List (Factor V)} {q r : ℕ} (h : countF r w = 0)
    (hx : Factor.site (.idx q) ∈ w) : q ≠ r := fun e => by
  have := List.countP_eq_zero.1 h _ hx
  simp [e] at this

/-- The word of the key gives the same trace as the term. -/
theorem wordTrace_key {t : Entry} (h : FineTerm t = true) (n : ℕ) (v : ℕ → V) {w : List (Factor V)}
    (h8 : countF 8 w = 0) (h9 : countF 9 w = 0) :
    wordTrace d B m (w.map (Factor.sub (t.fill v))) =
      wordTrace d B m (w.map (Factor.sub (siteLetter v (keyOf n t).word))) := by
  simp only [FineTerm, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, hp, hq, hpq, hz⟩ := h
  set p := firstIdx 9 8 (sites t) with hp'
  set q := firstIdx p 9 (sites t) with hq'
  have hz' := List.all_eq_true.1 hz
  have hd (z : Letter ℕ) (hm : z ∈ sites t) := digit_on hp hq hpq v (hz' z hm)
  rw [← wordTrace_rename d m B (names p q).injective, List.map_map]
  refine congrArg _ (List.map_congr_left fun x hx => ?_)
  rcases x with (u | r) | u
  · rfl
  · change Factor.site ((t.fill v r).sub _) = Factor.site (siteLetter v _ r)
    refine congrArg _ ?_
    have hw : (keyOf n t).word = (sites t).map (letterCode p) := rfl
    rw [hw]
    by_cases hr : r < 5
    · interval_cases r
      · exact hd (look t.subs 0) (by simp [sites])
      · exact hd (look t.subs 1) (by simp [sites])
      · exact hd (look t.subs 2) (by simp [sites])
      · exact hd (look t.subs 3) (by simp [sites])
      · exact hd (look t.subs 4) (by simp [sites])
    · have h0 : ((sites t).map (letterCode p)).length = 5 := rfl
      have h1 : ((sites t).map (letterCode p))[r]? = none := List.getElem?_eq_none (by omega)
      rw [Entry.fill, look_eq hs (by omega), siteLetter, h1]
      have e8 := ne_of_count h8 hx
      have e9 := ne_of_count h9 hx
      change Letter.idx (names p q r) = _
      rw [names, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega) e9,
        Equiv.swap_apply_of_ne_of_ne (by omega) e8]
  · rfl

end Proof

/-- The end of the open line. -/
def lineEnd : List (Factor Mom) := [.prop ext, ix 4, ix 3, .prop ext]

section Sum

variable {R : Type*} [CommRing R] {d M m : R} {B : Mom → Mom → R}

/-- The other word of `ends` is the first one with the two indices exchanged. -/
theorem map_swapEnd (t : Entry) (v : ℕ → Mom) {L : List (Factor Mom)} (h3 : countF 3 L = 0)
    (h4 : countF 4 L = 0) :
    (L ++ [.prop ext, ix 3, ix 4, .prop ext]).map (Factor.sub (t.fill v)) =
      (L ++ lineEnd).map (Factor.sub ((swapEnd t).fill v)) := by
  rw [List.map_append, List.map_append]
  refine congrArg₂ _ (List.map_congr_left fun x hx => ?_) rfl
  rcases x with (u | r) | u
  · rfl
  · change Factor.site ((look t.subs r).on v) = Factor.site ((look (swapEnd t).subs r).on v)
    rw [swapEnd, look, ite_eq_right (ne_of_count h3 hx), look, ite_eq_right (ne_of_count h4 hx)]
  · rfl

/-- **The closed loop is a sum of words.** The product of its trace with the trace of a line `L`
with the end `ends` is a sum of traces of the line. The factor `x` depends on the lines of the
loop. -/
theorem sum_loops (hB : ∀ v w, B v w = B w v) (l : Mom) {L : List (Factor Mom)}
    (h3 : countF 3 L = 0) (h4 : countF 4 L = 0) (h8 : countF 8 L = 0) (h9 : countF 9 L = 0)
    (x : List ℕ → R) :
    ((loops l).map fun a => x a.den * (ends.map fun e =>
      ((a.coef * e.coef : ℤ) : R) * twoWord d B M m a.word (L ++ e.word)).sum).sum =
    (loopWords.map fun w => (w.2.map fun t => x (loopDen t.1) *
      (t.2.1 * (M ^ t.2.2.1 * dotsVal B (loopVec l) t.2.2.2))).sum *
        wordTrace d B m ((L ++ lineEnd).map (Factor.sub (siteLetter (loopVec l) w.1)))).sum := by
  set v := loopVec l
  let F (k : Key) : R := x (loopDen k.num) * (M ^ k.pow * dotsVal B v k.dots) *
    wordTrace d B m ((L ++ lineEnd).map (Factor.sub (siteLetter v k.word)))
  have h := sum_eq_of_check Key.code Key.ofCode table_check F
  have hr : (tableTerms.map fun a => (a.1 : R) * F a.2).sum =
      (loopWords.map fun w => (w.2.map fun t => x (loopDen t.1) *
        (t.2.1 * (M ^ t.2.2.1 * dotsVal B v t.2.2.2))).sum *
          wordTrace d B m ((L ++ lineEnd).map (Factor.sub (siteLetter v w.1)))).sum := by
    rw [tableTerms, sum_flatMap]
    refine congrArg _ (List.map_congr_left fun w _ => ?_)
    rw [List.map_map, ← List.sum_map_mul_right]
    refine congrArg _ (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, F]
    ring
  have e8 : countF 8 (L ++ lineEnd) = 0 := by rw [countF_append, h8]; rfl
  have e9 : countF 9 (L ++ lineEnd) = 0 := by rw [countF_append, h9]; rfl
  have hf := List.all_eq_true.1 fine_all
  rw [← hr, ← h, loops_eq, List.map_map, loopTerms, sum_flatMap]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  have hk := List.all_eq_true.1 (hf a ha)
  have key (t : Entry) (ht : t ∈ termsOf a) : F (keyOf a.1 t) = x (loopDen a.1) *
      ((M ^ t.pow * dotsVal B v t.dots) *
        wordTrace d B m ((L ++ lineEnd).map (Factor.sub (t.fill v)))) := by
    rw [wordTrace_key (hk t ht) a.1 v e8 e9, ← dotsVal_sortDots hB]
    simp only [F, keyOf]
    ring
  simp only [Function.comp_apply, ends, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  change x (loopDen a.1) * (((a.2.1 * 1 : ℤ) : R) * twoWord d B M m
      (a.2.2.map (Factor.over v)) (L ++ lineEnd) + ((a.2.1 * -1 : ℤ) : R) * twoWord d B M m
        (a.2.2.map (Factor.over v)) (L ++ [.prop ext, ix 3, ix 4, .prop ext])) = _
  rw [twoWord_eq_entries, twoWord_eq_entries, List.map_map, termsOf, List.map_append,
    List.sum_append, List.map_map, mul_add]
  refine congrArg₂ _ ?_ ?_
  · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun t ht => ?_)
    rw [Function.comp_apply, key t (List.mem_append_left _ ht)]
    simp only [Entry.val, Int.cast_mul, Int.cast_one]
    ring
  · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun t ht => ?_)
    rw [Function.comp_apply, Function.comp_apply,
      key _ (List.mem_append_right _ (List.mem_map_of_mem ht)), map_swapEnd t v h3 h4]
    simp only [Entry.val, swapEnd, Int.cast_mul, Int.cast_neg, Int.cast_one]
    ring

end Sum

section Numer

variable {R : Type*} [CommRing R]

theorem dotOf_comm {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a) (v w : Mom) :
    dotOf G v w = dotOf G w v := by
  rw [dotOf, dotOf, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hG]
  ring

/-- **The numerators of the products of an open line**, with a factor `x` for the lines, as a sum
of traces of the line. -/
theorem sum_numer (l : Mom) (b : Term) (hb : ∀ q ∈ [3, 4, 8, 9], countF q b.word = 0) (d M : R)
    {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a) (x : List ℕ → R) :
    ((full l [b]).map fun τ => x τ.2.den * numer d M G τ).sum =
    b.coef * (loopWords.map fun w => (w.2.map fun t => x ([0, 1, 2] ++ loopDen t.1 ++ b.den) *
      (t.2.1 * (M ^ t.2.2.1 * dotsVal (dotOf G) (loopVec l) t.2.2.2))).sum *
        wordTrace d (dotOf G) 1 ((b.word ++ lineEnd).map
          (Factor.sub (siteLetter (loopVec l) w.1)))).sum := by
  rw [← sum_loops (M := M) (dotOf_comm hG) l (hb 3 (by simp)) (hb 4 (by simp)) (hb 8 (by simp))
    (hb 9 (by simp)) fun s => x ([0, 1, 2] ++ s ++ b.den), full, sum_flatMap,
    ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  rw [sum_flatMap]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map,
    ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  simp only [Function.comp_apply, numer, Int.cast_mul]
  ring

end Numer

end QED.FourLoop.LoopC

end

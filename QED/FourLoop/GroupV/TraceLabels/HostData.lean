/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.RunTerm

/-!
# The scalar products and the lines of the 17 hosts

For each host `k` the namespace `Host<k>` has what a run on this host needs.

* `products`: the scalar products of the electron momentum and of the four photon momenta as sums of
  labels; the label `z` has the number `z + 1`, the constant the number `0`;
* `num`: the number of a line, from the momenta in it;
* `matches_num`: these products and numbers are those of the stored host;
* `injective`: different lines of the host have different photons.

Written by a program; the kernel compares each table with the stored host.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.LineTrace (gramOf gramOf_zero dataAt)
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels

/-- The conditions for a run on the host `k`, from finite tests of its tables. -/
theorem matches_of_tables (k : Fin 17) {t : List (List (List (ℕ × ℤ)))} {num : List (ℕ × ℤ) → ℕ}
    (hD : (scal k).D ≠ 0) (h : rowOk (gramOf t) (prob.sec k) (scal k) 14 = true)
    (ht : t.length ≤ 5) (ht' : ∀ r ∈ t, r.length ≤ 5)
    (hn : ∀ j : Fin 7, num ((0, 1) :: ((List.range 4).filter fun i =>
      ∃ h : i < 4, (⟨i, h⟩ : Photon) ∈ hostPhotons k j).map fun i => (i + 1, 1)) = 4 + j.val)
    (d : ℝ) :
    Matches (hostPhotons k) (hostDots k) (dataAt (scalar d) runUnits (gramOf t)) num d := by
  have := matches_of_test (q := 7) (M := 3) (mask := hostPhotons k) (S := prob.sec k)
    (T := scal k) (G := gramOf t) (num := num) hD h (gramOf_zero ht ht') hn d
  exact this

namespace Host0
/-- The scalar products on the host 0. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (9, -1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (9, 1)],
   [(14, -1)]],
  [[(3, 1), (9, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (9, 1)],
   [(3, -2)],
   [(9, 1), (10, -1), (11, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(14, -1)],
   [(9, 1), (10, -1), (11, 1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 0. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (3, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 0. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 0) (hostDots 0) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 0 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 0 have different photons. -/
theorem injective : Function.Injective (hostPhotons 0) := (hostPhotons_spec 0).1
end Host0

namespace Host1
/-- The scalar products on the host 1. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (10, -1), (11, 1), (13, 1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(14, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (10, 1), (11, -1), (13, -1)],
   [(8, 1), (9, -1), (11, 1), (13, 1)]],
  [[(3, 1), (10, -1), (11, 1), (13, 1)],
   [(12, -1)],
   [(7, 1), (8, -1), (10, 1), (11, -1), (13, -1)],
   [(3, -2)],
   [(13, -1)]],
  [[(4, 1), (11, -1)],
   [(14, -1)],
   [(8, 1), (9, -1), (11, 1), (13, 1)],
   [(13, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 1. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 1. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 1) (hostDots 1) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 1 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 1 have different photons. -/
theorem injective : Function.Injective (hostPhotons 1) := (hostPhotons_spec 1).1
end Host1

namespace Host2
/-- The scalar products on the host 2. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (11, -1)],
   [(4, 1), (10, -1), (11, 1), (13, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(14, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(7, 1), (8, -1), (11, 1)],
   [(8, 1), (9, -1), (10, 1), (11, -1)]],
  [[(3, 1), (11, -1)],
   [(12, -1)],
   [(7, 1), (8, -1), (11, 1)],
   [(3, -2)],
   [(13, -1)]],
  [[(4, 1), (10, -1), (11, 1), (13, 1)],
   [(14, -1)],
   [(8, 1), (9, -1), (10, 1), (11, -1)],
   [(13, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 2. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 2. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 2) (hostDots 2) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 2 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 2 have different photons. -/
theorem injective : Function.Injective (hostPhotons 2) := (hostPhotons_spec 2).1
end Host2

namespace Host3
/-- The scalar products on the host 3. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (7, -1)],
   [(3, 1), (7, 1), (8, -1), (14, 1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (7, 1)],
   [(12, -1)],
   [(13, -1)]],
  [[(2, 1), (7, -1)],
   [(5, 1), (6, -1), (7, 1)],
   [(2, -2)],
   [(14, -1)],
   [(7, 1), (10, -1), (11, 1)]],
  [[(3, 1), (7, 1), (8, -1), (14, 1)],
   [(12, -1)],
   [(14, -1)],
   [(3, -2)],
   [(7, -1), (8, 1), (9, -1), (10, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(7, 1), (10, -1), (11, 1)],
   [(7, -1), (8, 1), (9, -1), (10, 1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 3. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (2, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (2, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 3. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 3) (hostDots 3) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 3 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 3 have different photons. -/
theorem injective : Function.Injective (hostPhotons 3) := (hostPhotons_spec 3).1
end Host3

namespace Host4
/-- The scalar products on the host 4. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (5, 1), (6, -1), (12, 1)],
   [(3, 1), (10, -1), (11, 1), (13, 1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(12, -1)],
   [(5, 1), (7, -1), (8, 1), (12, 1)],
   [(14, -1)]],
  [[(2, 1), (5, 1), (6, -1), (12, 1)],
   [(12, -1)],
   [(2, -2)],
   [(5, -1), (6, 1), (8, -1), (10, 1), (11, -1), (12, -1), (13, -1)],
   [(8, 1), (9, -1), (11, 1), (13, 1)]],
  [[(3, 1), (10, -1), (11, 1), (13, 1)],
   [(5, 1), (7, -1), (8, 1), (12, 1)],
   [(5, -1), (6, 1), (8, -1), (10, 1), (11, -1), (12, -1), (13, -1)],
   [(3, -2)],
   [(13, -1)]],
  [[(4, 1), (11, -1)],
   [(14, -1)],
   [(8, 1), (9, -1), (11, 1), (13, 1)],
   [(13, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 4. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 4. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 4) (hostDots 4) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 4 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 4 have different photons. -/
theorem injective : Function.Injective (hostPhotons 4) := (hostPhotons_spec 4).1
end Host4

namespace Host5
/-- The scalar products on the host 5. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (5, 1), (6, -1), (12, 1)],
   [(3, 1), (11, -1)],
   [(4, 1), (10, -1), (11, 1), (13, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(12, -1)],
   [(5, 1), (7, -1), (8, 1), (12, 1)],
   [(14, -1)]],
  [[(2, 1), (5, 1), (6, -1), (12, 1)],
   [(12, -1)],
   [(2, -2)],
   [(5, -1), (6, 1), (8, -1), (11, 1), (12, -1)],
   [(8, 1), (9, -1), (10, 1), (11, -1)]],
  [[(3, 1), (11, -1)],
   [(5, 1), (7, -1), (8, 1), (12, 1)],
   [(5, -1), (6, 1), (8, -1), (11, 1), (12, -1)],
   [(3, -2)],
   [(13, -1)]],
  [[(4, 1), (10, -1), (11, 1), (13, 1)],
   [(14, -1)],
   [(8, 1), (9, -1), (10, 1), (11, -1)],
   [(13, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 5. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 5. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 5) (hostDots 5) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 5 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 5 have different photons. -/
theorem injective : Function.Injective (hostPhotons 5) := (hostPhotons_spec 5).1
end Host5

namespace Host6
/-- The scalar products on the host 6. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (5, 1), (6, -1), (12, 1)],
   [(3, 1), (5, -1), (6, 1), (8, -1), (12, -1), (14, 1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(12, -1)],
   [(5, 1), (7, -1), (8, 1), (12, 1)],
   [(13, -1)]],
  [[(2, 1), (5, 1), (6, -1), (12, 1)],
   [(12, -1)],
   [(2, -2)],
   [(14, -1)],
   [(5, -1), (6, 1), (10, -1), (11, 1), (12, -1)]],
  [[(3, 1), (5, -1), (6, 1), (8, -1), (12, -1), (14, 1)],
   [(5, 1), (7, -1), (8, 1), (12, 1)],
   [(14, -1)],
   [(3, -2)],
   [(5, 1), (6, -1), (8, 1), (9, -1), (10, 1), (12, 1)]],
  [[(4, 1), (11, -1)],
   [(13, -1)],
   [(5, -1), (6, 1), (10, -1), (11, 1), (12, -1)],
   [(5, 1), (6, -1), (8, 1), (9, -1), (10, 1), (12, 1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 6. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (2, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 6. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 6) (hostDots 6) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 6 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 6 have different photons. -/
theorem injective : Function.Injective (hostPhotons 6) := (hostPhotons_spec 6).1
end Host6

namespace Host7
/-- The scalar products on the host 7. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (11, -1)],
   [(3, 1), (8, -1), (11, 1), (13, 1)],
   [(4, 1), (10, -1), (11, 1), (14, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (11, 1)],
   [(6, 1), (7, -1), (8, 1), (11, -1)],
   [(12, -1)]],
  [[(2, 1), (11, -1)],
   [(5, 1), (6, -1), (11, 1)],
   [(2, -2)],
   [(13, -1)],
   [(14, -1)]],
  [[(3, 1), (8, -1), (11, 1), (13, 1)],
   [(6, 1), (7, -1), (8, 1), (11, -1)],
   [(13, -1)],
   [(3, -2)],
   [(8, 1), (9, -1), (10, 1), (11, -1)]],
  [[(4, 1), (10, -1), (11, 1), (14, 1)],
   [(12, -1)],
   [(14, -1)],
   [(8, 1), (9, -1), (10, 1), (11, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 7. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (2, 1), (3, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (2, 1), (4, 1)], 9),
  ([(0, 1), (2, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 7. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 7) (hostDots 7) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 7 have different photons. -/
theorem injective : Function.Injective (hostPhotons 7) := (hostPhotons_spec 7).1
end Host7

namespace Host8
/-- The scalar products on the host 8. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (5, 1), (6, -1), (12, 1)],
   [(3, 1), (10, -1), (11, 1), (14, 1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(12, -1)],
   [(13, -1)],
   [(5, 1), (8, -1), (9, 1), (12, 1), (13, 1)]],
  [[(2, 1), (5, 1), (6, -1), (12, 1)],
   [(12, -1)],
   [(2, -2)],
   [(6, 1), (7, -1), (10, 1), (11, -1), (13, 1), (14, -1)],
   [(5, -1), (7, 1), (9, -1), (11, 1), (12, -1), (13, -1), (14, 1)]],
  [[(3, 1), (10, -1), (11, 1), (14, 1)],
   [(13, -1)],
   [(6, 1), (7, -1), (10, 1), (11, -1), (13, 1), (14, -1)],
   [(3, -2)],
   [(14, -1)]],
  [[(4, 1), (11, -1)],
   [(5, 1), (8, -1), (9, 1), (12, 1), (13, 1)],
   [(5, -1), (7, 1), (9, -1), (11, 1), (12, -1), (13, -1), (14, 1)],
   [(14, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 8. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 8. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 8) (hostDots 8) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 8 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 8 have different photons. -/
theorem injective : Function.Injective (hostPhotons 8) := (hostPhotons_spec 8).1
end Host8

namespace Host9
/-- The scalar products on the host 9. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (5, 1), (6, -1), (12, 1)],
   [(3, 1), (11, -1)],
   [(4, 1), (10, -1), (11, 1), (14, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(12, -1)],
   [(13, -1)],
   [(5, 1), (8, -1), (9, 1), (12, 1), (13, 1)]],
  [[(2, 1), (5, 1), (6, -1), (12, 1)],
   [(12, -1)],
   [(2, -2)],
   [(6, 1), (7, -1), (11, 1), (13, 1)],
   [(5, -1), (7, 1), (9, -1), (10, 1), (11, -1), (12, -1), (13, -1)]],
  [[(3, 1), (11, -1)],
   [(13, -1)],
   [(6, 1), (7, -1), (11, 1), (13, 1)],
   [(3, -2)],
   [(14, -1)]],
  [[(4, 1), (10, -1), (11, 1), (14, 1)],
   [(5, 1), (8, -1), (9, 1), (12, 1), (13, 1)],
   [(5, -1), (7, 1), (9, -1), (10, 1), (11, -1), (12, -1), (13, -1)],
   [(14, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 9. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 9. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 9) (hostDots 9) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 9 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 9 have different photons. -/
theorem injective : Function.Injective (hostPhotons 9) := (hostPhotons_spec 9).1
end Host9

namespace Host10
/-- The scalar products on the host 10. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (5, 1), (6, -1), (12, 1)],
   [(3, 1), (6, 1), (7, -1), (13, 1), (14, 1)],
   [(4, 1), (11, -1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(12, -1)],
   [(13, -1)],
   [(5, 1), (8, -1), (9, 1), (12, 1), (13, 1)]],
  [[(2, 1), (5, 1), (6, -1), (12, 1)],
   [(12, -1)],
   [(2, -2)],
   [(14, -1)],
   [(5, -1), (6, 1), (10, -1), (11, 1), (12, -1)]],
  [[(3, 1), (6, 1), (7, -1), (13, 1), (14, 1)],
   [(13, -1)],
   [(14, -1)],
   [(3, -2)],
   [(6, -1), (7, 1), (9, -1), (10, 1), (13, -1)]],
  [[(4, 1), (11, -1)],
   [(5, 1), (8, -1), (9, 1), (12, 1), (13, 1)],
   [(5, -1), (6, 1), (10, -1), (11, 1), (12, -1)],
   [(6, -1), (7, 1), (9, -1), (10, 1), (13, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 10. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (2, 1), (4, 1)], 9),
  ([(0, 1), (4, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 10. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 10) (hostDots 10) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 10 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 10 have different photons. -/
theorem injective : Function.Injective (hostPhotons 10) := (hostPhotons_spec 10).1
end Host10

namespace Host11
/-- The scalar products on the host 11. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (5, 1), (6, -1), (12, 1)],
   [(3, 1), (11, -1)],
   [(4, 1), (9, -1), (10, 1), (13, 1), (14, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(12, -1)],
   [(5, 1), (7, -1), (10, 1), (12, 1)],
   [(7, 1), (8, -1), (9, 1), (10, -1)]],
  [[(2, 1), (5, 1), (6, -1), (12, 1)],
   [(12, -1)],
   [(2, -2)],
   [(5, -1), (6, 1), (10, -1), (11, 1), (12, -1)],
   [(14, -1)]],
  [[(3, 1), (11, -1)],
   [(5, 1), (7, -1), (10, 1), (12, 1)],
   [(5, -1), (6, 1), (10, -1), (11, 1), (12, -1)],
   [(3, -2)],
   [(13, -1)]],
  [[(4, 1), (9, -1), (10, 1), (13, 1), (14, 1)],
   [(7, 1), (8, -1), (9, 1), (10, -1)],
   [(14, -1)],
   [(13, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 11. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (2, 1), (3, 1)], 9),
  ([(0, 1), (3, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 11. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 11) (hostDots 11) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 11 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 11 have different photons. -/
theorem injective : Function.Injective (hostPhotons 11) := (hostPhotons_spec 11).1
end Host11

namespace Host12
/-- The scalar products on the host 12. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (11, -1)],
   [(3, 1), (6, 1), (7, -1), (12, 1), (13, 1)],
   [(4, 1), (10, -1), (11, 1), (14, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (11, 1)],
   [(12, -1)],
   [(6, 1), (8, -1), (9, 1), (11, -1), (12, 1)]],
  [[(2, 1), (11, -1)],
   [(5, 1), (6, -1), (11, 1)],
   [(2, -2)],
   [(13, -1)],
   [(14, -1)]],
  [[(3, 1), (6, 1), (7, -1), (12, 1), (13, 1)],
   [(12, -1)],
   [(13, -1)],
   [(3, -2)],
   [(6, -1), (7, 1), (9, -1), (10, 1), (12, -1)]],
  [[(4, 1), (10, -1), (11, 1), (14, 1)],
   [(6, 1), (8, -1), (9, 1), (11, -1), (12, 1)],
   [(14, -1)],
   [(6, -1), (7, 1), (9, -1), (10, 1), (12, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 12. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (2, 1), (4, 1)], 9),
  ([(0, 1), (2, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 12. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 12) (hostDots 12) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 12 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 12 have different photons. -/
theorem injective : Function.Injective (hostPhotons 12) := (hostPhotons_spec 12).1
end Host12

namespace Host13
/-- The scalar products on the host 13. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (11, -1)],
   [(3, 1), (10, -1), (11, 1), (13, 1)],
   [(4, 1), (9, -1), (10, 1), (12, 1), (14, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (11, 1)],
   [(6, 1), (7, -1), (10, 1), (11, -1)],
   [(7, 1), (8, -1), (9, 1), (10, -1)]],
  [[(2, 1), (11, -1)],
   [(5, 1), (6, -1), (11, 1)],
   [(2, -2)],
   [(13, -1)],
   [(14, -1)]],
  [[(3, 1), (10, -1), (11, 1), (13, 1)],
   [(6, 1), (7, -1), (10, 1), (11, -1)],
   [(13, -1)],
   [(3, -2)],
   [(12, -1)]],
  [[(4, 1), (9, -1), (10, 1), (12, 1), (14, 1)],
   [(7, 1), (8, -1), (9, 1), (10, -1)],
   [(14, -1)],
   [(12, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 13. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], 7),
  ([(0, 1), (2, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (2, 1), (3, 1)], 9),
  ([(0, 1), (2, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 13. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 13) (hostDots 13) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 13 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 13 have different photons. -/
theorem injective : Function.Injective (hostPhotons 13) := (hostPhotons_spec 13).1
end Host13

namespace Host14
/-- The scalar products on the host 14. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (5, 1), (6, -1), (12, 1)],
   [(3, 1), (11, -1)],
   [(4, 1), (10, -1), (11, 1), (13, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(12, -1)],
   [(5, 1), (8, -1), (11, 1)],
   [(8, 1), (9, -1), (10, 1), (11, -1)]],
  [[(2, 1), (5, 1), (6, -1), (12, 1)],
   [(12, -1)],
   [(2, -2)],
   [(5, -1), (6, 1), (7, -1), (8, 1)],
   [(14, -1)]],
  [[(3, 1), (11, -1)],
   [(5, 1), (8, -1), (11, 1)],
   [(5, -1), (6, 1), (7, -1), (8, 1)],
   [(3, -2)],
   [(13, -1)]],
  [[(4, 1), (10, -1), (11, 1), (13, 1)],
   [(8, 1), (9, -1), (10, 1), (11, -1)],
   [(14, -1)],
   [(13, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 14. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (1, 1), (3, 1)], 7),
  ([(0, 1), (1, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 14. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 14) (hostDots 14) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 14 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 14 have different photons. -/
theorem injective : Function.Injective (hostPhotons 14) := (hostPhotons_spec 14).1
end Host14

namespace Host15
/-- The scalar products on the host 15. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (5, 1), (6, -1), (12, 1)],
   [(3, 1), (11, -1)],
   [(4, 1), (10, -1), (11, 1), (14, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(12, -1)],
   [(13, -1)],
   [(5, 1), (9, -1), (10, 1), (13, 1)]],
  [[(2, 1), (5, 1), (6, -1), (12, 1)],
   [(12, -1)],
   [(2, -2)],
   [(6, 1), (7, -1), (11, 1), (13, 1)],
   [(5, -1), (7, 1), (8, -1), (9, 1), (11, -1), (13, -1)]],
  [[(3, 1), (11, -1)],
   [(13, -1)],
   [(6, 1), (7, -1), (11, 1), (13, 1)],
   [(3, -2)],
   [(14, -1)]],
  [[(4, 1), (10, -1), (11, 1), (14, 1)],
   [(5, 1), (9, -1), (10, 1), (13, 1)],
   [(5, -1), (7, 1), (8, -1), (9, 1), (11, -1), (13, -1)],
   [(14, -1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 15. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], 7),
  ([(0, 1), (1, 1), (3, 1), (4, 1)], 8),
  ([(0, 1), (3, 1), (4, 1)], 9),
  ([(0, 1), (3, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 15. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 15) (hostDots 15) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 15 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 15 have different photons. -/
theorem injective : Function.Injective (hostPhotons 15) := (hostPhotons_spec 15).1
end Host15

namespace Host16
/-- The scalar products on the host 16. -/
def products : List (List (List (ℕ × ℤ))) := [
  [[(0, 1)],
   [(1, 1), (5, -1)],
   [(2, 1), (11, -1)],
   [(3, 1), (6, 1), (7, -1), (12, 1), (13, 1)],
   [(4, 1), (10, -1), (11, 1), (14, 1)]],
  [[(1, 1), (5, -1)],
   [(1, -2)],
   [(5, 1), (6, -1), (11, 1)],
   [(12, -1)],
   [(6, 1), (9, -1), (10, 1), (11, -1)]],
  [[(2, 1), (11, -1)],
   [(5, 1), (6, -1), (11, 1)],
   [(2, -2)],
   [(13, -1)],
   [(14, -1)]],
  [[(3, 1), (6, 1), (7, -1), (12, 1), (13, 1)],
   [(12, -1)],
   [(13, -1)],
   [(3, -2)],
   [(6, -1), (7, 1), (8, -1), (9, 1)]],
  [[(4, 1), (10, -1), (11, 1), (14, 1)],
   [(6, 1), (9, -1), (10, 1), (11, -1)],
   [(14, -1)],
   [(6, -1), (7, 1), (8, -1), (9, 1)],
   [(4, -2)]]]
/-- The numbers of the lines of the host 16. -/
def num (v : List (ℕ × ℤ)) : ℕ := ([
  ([(0, 1), (1, 1)], 4),
  ([(0, 1), (1, 1), (2, 1)], 5),
  ([(0, 1), (1, 1), (2, 1), (3, 1)], 6),
  ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], 7),
  ([(0, 1), (1, 1), (2, 1), (4, 1)], 8),
  ([(0, 1), (2, 1), (4, 1)], 9),
  ([(0, 1), (2, 1)], 10)].lookup v).getD 0
/-- The products and the numbers are those of the stored host 16. -/
theorem matches_num (d : ℝ) :
    Matches (hostPhotons 16) (hostDots 16) (dataAt (scalar d) runUnits (gramOf products)) num d :=
  matches_of_tables 16 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) d
/-- Different lines of the host 16 have different photons. -/
theorem injective : Function.Injective (hostPhotons 16) := (hostPhotons_spec 16).1
end Host16

end QED.FourLoop.GroupV.TraceLabels

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.ElimRel
public import Mathlib.Analysis.Complex.Basic

/-!
# The values of labels by a table

A label has, for each group of columns, one number that packs a polynomial for each column.
`tableValue` is the value of the label when each column has a value, and `checkRelation_tableValue`
says that these values satisfy every relation that passes the test.
-/

@[expose] public section

open QED.Algebra.RowCert (Pol2 Poly ev px py)

namespace QED.Algebra.RatCert

/-- The value of the sum of two polynomials. -/
theorem eval_append {K : Type*} [CommRing K] (x y : K) (p q : Poly) :
    Poly.eval x y (p ++ q) = Poly.eval x y p + Poly.eval x y q := by
  simp [Poly.eval]

namespace Replay

/-- The value that a label has by the table: `I g t` is the value of the column `t` of the group
`g`, divided by the common denominator of this column, and `G` is the number of groups. -/
noncomputable def tableValue (P : ℕ → PackParams) (G : ℕ) (I : ℕ → ℕ → ℂ) (x y : ℂ) (L : Label) :
    ℂ :=
  ∑ g ∈ Finset.range G, ∑ t ∈ Finset.range (P g).ts, ev x y (labelPoly (P g) L g t) * I g t

/-- The values of the table satisfy an accepted relation, at each point. -/
theorem checkRelation_tableValue {dz de : ℕ} {P : ℕ → PackParams} {r : Relation} (h : checkRelation
    dz de P r = true) (G : ℕ) (I : ℕ → ℕ → ℂ) (x y : ℂ) :
    (r.list.map fun u => (u.1 * ev x y u.2.1.pol) * tableValue P G I x y u.2.2).sum = 0 := by
  have h1 (g t : ℕ) (ht : t < (P g).ts) :
      (r.list.map fun u => (u.1 * ev x y u.2.1.pol) * ev x y (labelPoly (P g) u.2.2 g t)).sum = 0 :=
          by
    have h2 := congrArg (ev x y) (checkRelation_sound h g ht)
    rw [map_list_sum, List.map_map, map_zero] at h2
    rw [← h2]
    exact congrArg _ (List.map_congr_left fun u _ => by simp)
  have h3 (l : List (ℤ × ShortPoly × Label)) :
      (l.map fun u => (u.1 * ev x y u.2.1.pol) * tableValue P G I x y u.2.2).sum =
      ∑ g ∈ Finset.range G, ∑ t ∈ Finset.range (P g).ts,
        (l.map fun u => (u.1 * ev x y u.2.1.pol) * ev x y (labelPoly (P g) u.2.2 g t)).sum * I g
            t := by
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [tableValue, Finset.mul_sum]
      simp only [Finset.mul_sum, mul_assoc]
  rw [h3, Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun t ht => ?_]
  rw [h1 g t (Finset.mem_range.1 ht), zero_mul]

end Replay

end QED.Algebra.RatCert

end

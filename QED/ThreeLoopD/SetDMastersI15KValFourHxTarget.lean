/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxReplay
public import QED.ThreeLoopD.SetDMastersI15KValFourH

/-!
# Coefficient rows of the harmonic expression for the I15 signed slice

The rational table is tied to the repository's HPL expression by its
entrywise real evaluation. Multiplying by the slice denominator yields a
polynomial that can be compared with the endpoint transport calculation.
-/

public section

open Real Set QED.Polylog QED.Polylog.HPL

namespace QED.ThreeLoopD

private abbrev I15Hx4Row :=
  (I15Hx4ConstantPolynomial × I15Hx4ConstantPolynomial × I15Hx4ConstantPolynomial) × List Letter

private def i15Hx4Rows : List I15Hx4Row :=
  [
   (([],
     [(1/20, [.piSq, .piSq]), (4/3, [.piSq]), (-24, [.zetaThree]), (-32, [])],
     [(-1/40, [.piSq, .piSq]), (-2/3, [.piSq]), (28, [.zetaThree]), (16, [])]), []),
   (([],
     [(-2/3, [.piSq]), (-4, [.zetaThree]), (16, [])],
     [(1, [.piSq]), (6, [.zetaThree]), (-24, [])]), [.zero]),
   (([(-16, [.zetaThree])],
     [],
     [(16, [.zetaThree])]), [.one]),
   (([(32, [.zetaThree])],
     [],
     [(-32, [.zetaThree])]), [.negOne]),
   (([],
     [(-1/3, [.piSq]), (8, [])],
     [(1/2, [.piSq]), (-12, [])]), [.zero, .zero]),
   (([(-2/3, [.piSq]), (16, [])],
     [],
     [(2/3, [.piSq]), (-16, [])]), [.one, .zero]),
   (([(4/3, [.piSq]), (-32, [])],
     [],
     [(-4/3, [.piSq]), (32, [])]), [.negOne, .zero]),
   (([],
     [(4, [])],
     [(-6, [])]), [.zero, .zero, .zero]),
   (([(8, [])],
     [(16, [])],
     [(-24, [])]), [.zero, .one, .zero]),
   (([(-16, [])],
     [(-32, [])],
     [(48, [])]), [.zero, .negOne, .zero]),
   (([(8, [])],
     [],
     [(-8, [])]), [.one, .zero, .zero]),
   (([(16, [])],
     [],
     [(-16, [])]), [.one, .one, .zero]),
   (([(-32, [])],
     [],
     [(32, [])]), [.one, .negOne, .zero]),
   (([(-16, [])],
     [],
     [(16, [])]), [.negOne, .zero, .zero]),
   (([(-32, [])],
     [],
     [(32, [])]), [.negOne, .one, .zero]),
   (([(64, [])],
     [],
     [(-64, [])]), [.negOne, .negOne, .zero]),
   (([],
     [(2, [])],
     [(-3, [])]), [.zero, .zero, .zero, .zero]),
   (([(4, [])],
     [(8, [])],
     [(-12, [])]), [.zero, .zero, .one, .zero]),
   (([(-8, [])],
     [(-16, [])],
     [(24, [])]), [.zero, .zero, .negOne, .zero]),
   (([(4, [])],
     [(8, [])],
     [(-12, [])]), [.zero, .one, .zero, .zero]),
   (([(8, [])],
     [(16, [])],
     [(-24, [])]), [.zero, .one, .one, .zero]),
   (([(-16, [])],
     [(-32, [])],
     [(48, [])]), [.zero, .one, .negOne, .zero]),
   (([(-8, [])],
     [(-16, [])],
     [(24, [])]), [.zero, .negOne, .zero, .zero]),
   (([(-16, [])],
     [(-32, [])],
     [(48, [])]), [.zero, .negOne, .one, .zero]),
   (([(32, [])],
     [(64, [])],
     [(-96, [])]), [.zero, .negOne, .negOne, .zero]),
   (([(4, [])],
     [],
     [(-4, [])]), [.one, .zero, .zero, .zero]),
   (([(16, [])],
     [],
     [(-16, [])]), [.one, .zero, .one, .zero]),
   (([(-32, [])],
     [],
     [(32, [])]), [.one, .zero, .negOne, .zero]),
   (([(8, [])],
     [],
     [(-8, [])]), [.one, .one, .zero, .zero]),
   (([(16, [])],
     [],
     [(-16, [])]), [.one, .one, .one, .zero]),
   (([(-32, [])],
     [],
     [(32, [])]), [.one, .one, .negOne, .zero]),
   (([(-16, [])],
     [],
     [(16, [])]), [.one, .negOne, .zero, .zero]),
   (([(-32, [])],
     [],
     [(32, [])]), [.one, .negOne, .one, .zero]),
   (([(64, [])],
     [],
     [(-64, [])]), [.one, .negOne, .negOne, .zero]),
   (([(-8, [])],
     [],
     [(8, [])]), [.negOne, .zero, .zero, .zero]),
   (([(-32, [])],
     [],
     [(32, [])]), [.negOne, .zero, .one, .zero]),
   (([(64, [])],
     [],
     [(-64, [])]), [.negOne, .zero, .negOne, .zero]),
   (([(-16, [])],
     [],
     [(16, [])]), [.negOne, .one, .zero, .zero]),
   (([(-32, [])],
     [],
     [(32, [])]), [.negOne, .one, .one, .zero]),
   (([(64, [])],
     [],
     [(-64, [])]), [.negOne, .one, .negOne, .zero]),
   (([(32, [])],
     [],
     [(-32, [])]), [.negOne, .negOne, .zero, .zero]),
   (([(64, [])],
     [],
     [(-64, [])]), [.negOne, .negOne, .one, .zero]),
   (([(-128, [])],
     [],
     [(128, [])]), [.negOne, .negOne, .negOne, .zero])
  ]

private noncomputable def i15Hx4RowToTerm (r : I15Hx4Row) :
    (ℝ × ℝ × ℝ × ℝ) × List Letter :=
  ((i15Hx4ConstantValue r.1.1, i15Hx4ConstantValue r.1.2.1, i15Hx4ConstantValue r.1.2.2, 0), r.2)

private theorem i15Hx4_rows_eq : i15Hx4Rows.map i15Hx4RowToTerm = i15H4D := by
  norm_num [i15Hx4Rows, i15Hx4RowToTerm, i15H4D, i15Hx4ConstantValue, I15Hx4Constant.value]
  ring_nf
  simp

private def i15Hx4RowPoly (d : ℕ) (w : List Letter)
    (P : I15Hx4ConstantPolynomial) : I15Hx4Polynomial :=
  P.map (fun p => (p.1, ⟨p.2, d, w⟩))

private theorem i15Hx4RowPoly_value (u : ℝ) (d : ℕ) (w : List Letter)
    (P : I15Hx4ConstantPolynomial) :
    i15Hx4PolyValue u (i15Hx4RowPoly d w P) = (u ^ d * hpl w u) * i15Hx4ConstantValue P := by
  simp only [i15Hx4RowPoly, i15Hx4PolyValue, i15Hx4ConstantValue, List.map_map,
    Function.comp_def, I15Hx4Monomial.value]
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

private def i15Hx4RowSum (L : List I15Hx4Row) : I15Hx4Polynomial :=
  L.foldr (fun r P => i15Hx4PolyAdd (i15Hx4RowPoly 0 r.2 r.1.1)
    (i15Hx4PolyAdd (i15Hx4RowPoly 1 r.2 r.1.2.1)
      (i15Hx4PolyAdd (i15Hx4RowPoly 2 r.2 r.1.2.2) P))) []

private theorem i15Hx4RowSum_value {u : ℝ} (hu : u ≠ 0) (L : List I15Hx4Row) :
    i15Hx4PolyValue u (i15Hx4RowSum L) = u * i15T3Sum (L.map i15Hx4RowToTerm) u := by
  induction L with
  | nil => simp [i15Hx4RowSum, i15Hx4PolyValue, i15T3Sum]
  | cons r L ih =>
    change i15Hx4PolyValue u (i15Hx4PolyAdd (i15Hx4RowPoly 0 r.2 r.1.1)
      (i15Hx4PolyAdd (i15Hx4RowPoly 1 r.2 r.1.2.1)
        (i15Hx4PolyAdd (i15Hx4RowPoly 2 r.2 r.1.2.2) (i15Hx4RowSum L)))) = _
    simp only [i15Hx4PolyValue_add, i15Hx4RowPoly_value, ih, List.map_cons]
    change _ = u * (i15T3q (i15Hx4RowToTerm r).1 u * hpl r.2 u +
      i15T3Sum (L.map i15Hx4RowToTerm) u)
    simp only [i15T3q, i15Hx4RowToTerm, pow_zero, pow_one, one_mul, zero_mul, add_zero]
    field_simp [hu]
    ring

/-- Rational polynomial for the published HPL expression, with the denominator cleared. -/
def i15Hx4H4Poly : I15Hx4Polynomial :=
  i15Hx4PolyScale 24 (i15Hx4PolyMul i15Hx4OneSubPoly (i15Hx4RowSum i15Hx4Rows))

/-- The rational polynomial evaluates to the cleared HPL expression. -/
theorem i15Hx4H4Poly_value {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    i15Hx4PolyValue u i15Hx4H4Poly = 24 * u * (1 - u) * i15H4 u := by
  simp only [i15Hx4H4Poly, i15Hx4PolyValue_scale, i15Hx4PolyValue_mul hu,
    i15Hx4OneSubPoly_value, i15Hx4RowSum_value hu.1.ne', i15Hx4_rows_eq, i15H4]
  norm_num
  ring

end QED.ThreeLoopD

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDCertFullFace8SymData

/-!
# Integral affine bases of the symmetry faces

The rows give a polynomial term index and the signed weights for
coordinate perturbations. The exact checks verify support, positivity,
the zero sum of each perturbation, and its effect on the exponent vector.
-/

@[expose] public section

namespace QED.ThreeLoopD.SetDCertFull

open QED.Algebra.IBPCert QED.DimReg.Sector QED.DimReg.ThreeLoop

/-- Each basis gives the active index list followed by the rows of the basis. -/
def face8Bases : List (List ℕ × List (ℕ × List ℤ)) :=
  [
    ([0, 1, 3, 4, 5, 7], [
      (26, [(-2), (-2), 0, (-1), (-2), (-1), 0, (-1), 0]),
      (27, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (29, [0, 0, 0, 0, 1, 1, 0, 0, 0]),
      (31, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
      (48, [1, 1, 0, 1, 0, 0, 0, 0, 0]),
      (82, [0, 1, 0, 0, 0, 0, 0, 0, 0]),
      (140, [1, 0, 0, 0, 0, 0, 0, 0, 0])]),
    ([0, 1, 4, 5], [
      (97, [(-2), (-1), 0, 0, (-1), (-1), 0, 0, 0]),
      (100, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
      (104, [1, 1, 0, 0, 1, 0, 0, 0, 0]),
      (151, [0, (-1), 0, 0, 0, 0, 0, 0, 0]),
      (175, [1, 1, 0, 0, 0, 0, 0, 0, 0])]),
    ([0, 1, 4, 5, 6, 7], [
      (3, [(-2), (-2), 0, 0, (-2), (-1), (-1), (-1), 0]),
      (4, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (5, [0, 1, 0, 0, 0, 0, 1, 0, 0]),
      (6, [1, 0, 0, 0, 1, 1, 0, 0, 0]),
      (8, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
      (82, [0, 1, 0, 0, 0, 0, 0, 0, 0]),
      (137, [1, 0, 0, 0, 0, 0, 0, 0, 0])]),
    ([0, 1, 4, 5, 7], [
      (82, [(-2), (-1), 0, 0, (-2), (-1), 0, (-1), 0]),
      (83, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (87, [1, 1, 0, 0, 1, 1, 0, 0, 0]),
      (90, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
      (140, [0, (-1), 0, 0, 0, 0, 0, 0, 0]),
      (170, [1, 1, 0, 0, 0, 0, 0, 0, 0])]),
    ([0, 1, 4, 6], [
      (93, [(-2), (-1), 0, 0, (-1), 0, (-1), 0, 0]),
      (96, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (103, [1, 1, 0, 0, 1, 0, 0, 0, 0]),
      (148, [0, (-1), 0, 0, 0, 0, 0, 0, 0]),
      (172, [1, 1, 0, 0, 0, 0, 0, 0, 0])]),
    ([0, 1, 4, 7], [
      (90, [(-2), (-1), 0, 0, (-1), 0, 0, (-1), 0]),
      (92, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (102, [1, 1, 0, 0, 1, 0, 0, 0, 0]),
      (145, [0, (-1), 0, 0, 0, 0, 0, 0, 0]),
      (170, [1, 1, 0, 0, 0, 0, 0, 0, 0])]),
    ([0, 4, 6, 7], [
      (8, [(-2), 0, 0, 0, (-1), 0, (-1), (-1), 0]),
      (10, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (12, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (18, [1, 0, 0, 0, 1, 0, 0, 0, 0]),
      (137, [1, 0, 0, 0, 0, 0, 0, 0, 0])]),
    ([1, 2, 3, 4, 5, 6], [
      (13, [0, (-2), (-2), (-2), (-1), (-1), (-1), 0, 0]),
      (15, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (16, [0, 0, 0, 1, 0, 1, 0, 0, 0]),
      (19, [0, 1, 1, 0, 1, 0, 0, 0, 0]),
      (34, [0, 0, 0, 1, 0, 0, 0, 0, 0]),
      (58, [0, 0, 1, 0, 0, 0, 0, 0, 0]),
      (84, [0, 1, 0, 0, 0, 0, 0, 0, 0])]),
    ([1, 2, 3, 5], [
      (69, [0, (-2), (-1), (-1), 0, (-1), 0, 0, 0]),
      (72, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
      (76, [0, 1, 1, 1, 0, 0, 0, 0, 0]),
      (113, [0, 0, (-1), 0, 0, 0, 0, 0, 0]),
      (131, [0, 1, 1, 0, 0, 0, 0, 0, 0])]),
    ([1, 2, 3, 5, 6], [
      (58, [0, (-2), (-1), (-2), 0, (-1), (-1), 0, 0]),
      (60, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (61, [0, 1, 1, 1, 0, 1, 0, 0, 0]),
      (65, [0, 0, 0, 1, 0, 0, 0, 0, 0]),
      (84, [0, 0, (-1), 0, 0, 0, 0, 0, 0]),
      (128, [0, 1, 1, 0, 0, 0, 0, 0, 0])]),
    ([1, 2, 3, 5, 6, 7], [
      (3, [0, (-2), (-2), (-2), 0, (-1), (-1), (-1), 0]),
      (4, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (5, [0, 1, 0, 0, 0, 0, 1, 0, 0]),
      (6, [0, 0, 1, 1, 0, 1, 0, 0, 0]),
      (22, [0, 0, 0, 1, 0, 0, 0, 0, 0]),
      (54, [0, 0, 1, 0, 0, 0, 0, 0, 0]),
      (82, [0, 1, 0, 0, 0, 0, 0, 0, 0])]),
    ([1, 2, 3, 6], [
      (65, [0, (-2), (-1), (-1), 0, 0, (-1), 0, 0]),
      (68, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (75, [0, 1, 1, 1, 0, 0, 0, 0, 0]),
      (109, [0, 0, (-1), 0, 0, 0, 0, 0, 0]),
      (128, [0, 1, 1, 0, 0, 0, 0, 0, 0])]),
    ([1, 3, 5, 7], [
      (26, [0, (-2), 0, (-1), 0, (-1), 0, (-1), 0]),
      (27, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (29, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
      (48, [0, 1, 0, 1, 0, 0, 0, 0, 0]),
      (82, [0, 1, 0, 0, 0, 0, 0, 0, 0])]),
    ([1, 4, 5, 6], [
      (13, [0, (-2), 0, 0, (-1), (-1), (-1), 0, 0]),
      (15, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (16, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
      (19, [0, 1, 0, 0, 1, 0, 0, 0, 0]),
      (84, [0, 1, 0, 0, 0, 0, 0, 0, 0])]),
    ([2, 3, 6, 7], [
      (22, [0, 0, (-2), (-1), 0, 0, (-1), (-1), 0]),
      (24, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (25, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (47, [0, 0, 1, 1, 0, 0, 0, 0, 0]),
      (54, [0, 0, 1, 0, 0, 0, 0, 0, 0])]),
    ([3, 4, 5], [
      (38, [0, 0, 0, (-1), (-1), (-1), 0, 0, 0]),
      (41, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
      (45, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
      (52, [0, 0, 0, 1, 0, 0, 0, 0, 0])]),
    ([3, 4, 5, 6], [
      (13, [0, 0, 0, (-2), (-1), (-1), (-1), 0, 0]),
      (15, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (16, [0, 0, 0, 1, 0, 1, 0, 0, 0]),
      (19, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
      (34, [0, 0, 0, 1, 0, 0, 0, 0, 0])]),
    ([3, 4, 5, 7], [
      (26, [0, 0, 0, (-1), (-2), (-1), 0, (-1), 0]),
      (27, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (29, [0, 0, 0, 0, 1, 1, 0, 0, 0]),
      (31, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
      (48, [0, 0, 0, 1, 0, 0, 0, 0, 0])]),
    ([3, 4, 6], [
      (34, [0, 0, 0, (-1), (-1), 0, (-1), 0, 0]),
      (37, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (44, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
      (51, [0, 0, 0, 1, 0, 0, 0, 0, 0])]),
    ([3, 4, 7], [
      (31, [0, 0, 0, (-1), (-1), 0, 0, (-1), 0]),
      (33, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (43, [0, 0, 0, 0, 1, 0, 0, 0, 0]),
      (50, [0, 0, 0, 1, 0, 0, 0, 0, 0])]),
    ([3, 5, 6, 7], [
      (3, [0, 0, 0, (-2), 0, (-1), (-1), (-1), 0]),
      (4, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (5, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (6, [0, 0, 0, 1, 0, 1, 0, 0, 0]),
      (22, [0, 0, 0, 1, 0, 0, 0, 0, 0])]),
    ([3, 5, 7], [
      (26, [0, 0, 0, (-1), 0, (-1), 0, (-1), 0]),
      (27, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (29, [0, 0, 0, 0, 0, 1, 0, 0, 0]),
      (48, [0, 0, 0, 1, 0, 0, 0, 0, 0])]),
    ([4, 5, 6, 7], [
      (3, [0, 0, 0, 0, (-2), (-1), (-1), (-1), 0]),
      (4, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (5, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (6, [0, 0, 0, 0, 1, 1, 0, 0, 0]),
      (8, [0, 0, 0, 0, 1, 0, 0, 0, 0])]),
    ([5, 6, 7], [
      (3, [0, 0, 0, 0, 0, (-1), (-1), (-1), 0]),
      (4, [0, 0, 0, 0, 0, 0, 0, 1, 0]),
      (5, [0, 0, 0, 0, 0, 0, 1, 0, 0]),
      (6, [0, 0, 0, 0, 0, 1, 0, 0, 0])])
  ]

/-- The active indices of a label, in order. -/
def face8Active (n : List ℤ) : List ℕ :=
  (List.range 9).filter fun i => decide (0 < n.getD i 0)

/-- Exponent in a selected polynomial term. -/
def face8BasisExp (r : ℕ × List ℤ) (i : Fin 9) : ℕ :=
  (lpPolyLit.getD r.1 ([], 0)).1.getD i 0

/-- Perturbation coefficient for one row at a coordinate. -/
def face8BasisCoeff (r : ℕ × List ℤ) (i : Fin 9) : ℤ := r.2.getD i 0

/-- Each selected row belongs to the active face and has bounded perturbation size. -/
def face8BasisRowOk (a : List ℕ) (r : ℕ × List ℤ) : Bool :=
  decide (r.1 < lpPolyLit.length) &&
  decide (0 < (lpPolyLit.getD r.1 ([], 0)).2) &&
  decide (∀ i : Fin 9, i.val ∉ a → face8BasisExp r i = 0 ∧ face8BasisCoeff r i = 0) &&
  decide (∑ i : Fin 9, (face8BasisCoeff r i).natAbs ≤ 20)

/-- The integral perturbation columns preserve the weight and change a
single coordinate by one, for each active index. -/
def face8BasisOk (a : List ℕ) (b : List (ℕ × List ℤ)) : Bool :=
  !b.isEmpty && b.all (face8BasisRowOk a) &&
  decide (∀ i : Fin 9, ((b.map fun r => face8BasisCoeff r i).sum = 0) ∧
    ∀ j : Fin 9, (b.map fun r => face8BasisCoeff r i * face8BasisExp r j).sum =
      if i.val ∈ a ∧ i = j then 1 else 0)

private theorem face8Bases_checked :
    face8Bases.all (fun e => face8BasisOk e.1 e.2) = true := by
  decide +kernel

private theorem face8Bases_cover :
    sdSyms.all (fun e =>
      let a := face8Active e.2.1
      let b := face8Active (permLabel e.1 e.2.1)
      face8Bases.any (fun w => w.1 == a) && face8Bases.any (fun w => w.1 == b)) = true := by
  decide +kernel

/-- Both sides of a certificate symmetry have a checked active-face basis. -/
theorem sdSyms_exists_face8Bases {e : List ℕ × List ℤ × List ℤ}
    (he : e ∈ sdSyms) :
    (∃ b, face8BasisOk (face8Active e.2.1) b = true) ∧
    (∃ b, face8BasisOk (face8Active (permLabel e.1 e.2.1)) b = true) := by
  have hc := List.all_eq_true.mp face8Bases_cover e he
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hc
  constructor
  · obtain ⟨⟨a, b⟩, hm, ha⟩ := hc.1
    exact ⟨b, ha ▸ List.all_eq_true.mp face8Bases_checked _ hm⟩
  · obtain ⟨⟨a, b⟩, hm, ha⟩ := hc.2
    exact ⟨b, ha ▸ List.all_eq_true.mp face8Bases_checked _ hm⟩

end QED.ThreeLoopD.SetDCertFull

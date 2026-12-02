/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDCertFullFace8SymData

/-!
# Boundary evaluation of the polynomials in the symmetry data

The coefficient check discards terms that vanish on the face of the label.
The same discarded terms vanish after a single partial derivative in a
coordinate whose label is minus one.
-/

@[expose] public section

namespace QED.ThreeLoopD.SetDCertFull

open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop

/-- Set to zero the coordinates at which the Mellin exponent is nonpositive. -/
def facePointForLabel8 (n : List ℤ) (x : Fin 9 → ℝ) : Fin 9 → ℝ :=
  fun i => if 0 < n.getD i 0 then x i else 0

private theorem droppedFace8Term {n : List ℤ} {α : List ℕ}
    (h : ¬ (List.range 9).all (fun k => decide (0 < n.getD k 0 ∨
      (α.getD k 0 : ℤ) ≤ -(n.getD k 0))) = true) :
    ∃ k : Fin 9, n.getD k 0 ≤ 0 ∧ -(n.getD k 0) < (α.getD k 0 : ℤ) := by
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  push Not at h
  obtain ⟨k, hk, h1, h2⟩ := h
  exact ⟨⟨k, hk⟩, h1, h2⟩

private theorem mono_zero_at_facePoint8 (n : List ℤ) (x : Fin 9 → ℝ) (α : List ℕ)
    (k : Fin 9) (hk : n.getD k 0 ≤ 0) (hα : 0 < α.getD k 0) :
    mono α (facePointForLabel8 n x) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp only [facePointForLabel8, not_lt.mpr hk, ↓reduceIte, zero_pow hα.ne']

/-- Restricting the polynomial terms preserves evaluation on the label's zero face. -/
theorem eval_retainFace8Terms (n : List ℤ) (P : NPoly) (x : Fin 9 → ℝ) :
    (retainFace8Terms n P).eval (facePointForLabel8 n x) = P.eval (facePointForLabel8 n x) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases h : (List.range 9).all (fun k => decide (0 < n.getD k 0 ∨
        (t.1.getD k 0 : ℤ) ≤ -(n.getD k 0))) = true
    · simp only [retainFace8Terms, List.filter_cons, h, ite_true, NPoly.eval, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
    · obtain ⟨k, hk, hdeg⟩ := droppedFace8Term h
      have hpos : 0 < t.1.getD k 0 := by omega
      simp only [retainFace8Terms, List.filter_cons, h, NPoly.eval, List.map_cons,
        List.sum_cons, mono_zero_at_facePoint8 n x t.1 k hk hpos, mul_zero, zero_add] at ih ⊢
      exact ih

/-- The first derivative on the face is also preserved at a label of minus one. -/
theorem eval_diff_retainFace8Terms (n : List ℤ) (P : NPoly) (x : Fin 9 → ℝ)
    (b : Fin 9) (hb : n.getD b 0 = -1) :
    ZPoly.eval (ZPoly.diff b (ZPoly.ofN (retainFace8Terms n P))) (facePointForLabel8 n x) =
      ZPoly.eval (ZPoly.diff b (ZPoly.ofN P)) (facePointForLabel8 n x) := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    by_cases h : (List.range 9).all (fun k => decide (0 < n.getD k 0 ∨
        (t.1.getD k 0 : ℤ) ≤ -(n.getD k 0))) = true
    · simp only [retainFace8Terms, List.filter_cons, h, ite_true, ZPoly.ofN, ZPoly.diff,
        List.map_cons, ZPoly.eval_cons] at ih ⊢
      rw [ih]
    · obtain ⟨k, hk, hdeg⟩ := droppedFace8Term h
      have hpos : 0 < (subExp t.1 (unitExp b)).getD k 0 := by
        rw [getD_subExp, ZPoly.getD_unitExp]
        split_ifs with hkb
        · have e : k = b := Fin.ext hkb
          subst k
          omega
        · omega
      simp only [retainFace8Terms, List.filter_cons, h, ZPoly.ofN, ZPoly.diff,
        List.map_cons, ZPoly.eval_cons, mono_zero_at_facePoint8 n x _ k hk hpos, mul_zero,
        zero_add] at ih ⊢
      exact ih

open QED.Algebra.IBPCert

private theorem sdSyms_face8_retained_perm {e : List ℕ × List ℤ × List ℤ}
    (he : e ∈ sdSyms) :
    (retainFace8Terms (permLabel e.1 e.2.1) (lpPolyLit.map fun t =>
      (e.1.map fun k => t.1.getD k 0, t.2))).Perm
      (retainFace8Terms (permLabel e.1 e.2.1) lpPolyLit) := by
  have h := List.all_eq_true.1 sdSyms_face8_check e he
  simp only [sdSymFace8Ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Each certificate permutation preserves the polynomial on its label's zero face. -/
theorem sdSyms_face8_boundary_eval {e : List ℕ × List ℤ × List ℤ}
    (he : e ∈ sdSyms) (x : Fin 9 → ℝ) :
    let m := permLabel e.1 e.2.1
    let P : NPoly := lpPolyLit.map fun t => (e.1.map fun k => t.1.getD k 0, t.2)
    P.eval (facePointForLabel8 m x) = lpPolyLit.eval (facePointForLabel8 m x) := by
  dsimp only
  rw [← eval_retainFace8Terms _ _ x, ← eval_retainFace8Terms _ lpPolyLit x]
  exact ((sdSyms_face8_retained_perm he).map _).sum_eq

/-- Each entry also preserves the first derivative for a label of minus one. -/
theorem sdSyms_face8_boundary_diff {e : List ℕ × List ℤ × List ℤ}
    (he : e ∈ sdSyms) (x : Fin 9 → ℝ) (b : Fin 9)
    (hb : (permLabel e.1 e.2.1).getD b 0 = -1) :
    let m := permLabel e.1 e.2.1
    let P : NPoly := lpPolyLit.map fun t => (e.1.map fun k => t.1.getD k 0, t.2)
    ZPoly.eval (ZPoly.diff b (ZPoly.ofN P)) (facePointForLabel8 m x) =
      ZPoly.eval (ZPoly.diff b (ZPoly.ofN lpPolyLit)) (facePointForLabel8 m x) := by
  dsimp only
  rw [← eval_diff_retainFace8Terms _ _ x b hb, ← eval_diff_retainFace8Terms _ lpPolyLit x b hb]
  exact ((((sdSyms_face8_retained_perm he).map _).map _).map _).sum_eq

end QED.ThreeLoopD.SetDCertFull

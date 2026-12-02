/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopPerm
public import QED.ThreeLoopD.SetDCertFullTarget1

/-!
# Polynomial restrictions for the full set (d) relabellings

Each symmetry entry identifies the two polynomials after restriction to the
nonpositive indices of the label. An index zero keeps degree zero. An index
minus one also keeps degree one, since its normalized integral involves a
first derivative. Some entries move index 8, so the data check compares
restrictions indexed by the entire label.
-/

@[expose] public section

namespace QED.ThreeLoopD.SetDCertFull

open QED.Algebra.IBPCert QED.DimReg.Sector QED.DimReg.ThreeLoop

/-- Keep the terms that contribute to the derivatives prescribed by the integer label. -/
def retainFace8Terms (n : List ℤ) (P : NPoly) : NPoly :=
  P.filter fun t => (List.range 9).all fun k =>
    decide (0 < n.getD k 0 ∨ (t.1.getD k 0 : ℤ) ≤ -(n.getD k 0))

/-- The finite data for one relabelling on the domain of the last-face values. -/
def sdSymFace8Ok (σ : List ℕ) (n : List ℤ) : Bool :=
  let m := permLabel σ n
  let permuted := lpPolyLit.map fun t => (σ.map fun k => t.1.getD k 0, t.2)
  decide (σ.Perm (List.range 9)) && decide (n.length = 9) &&
    decide (n.getD 8 0 ≤ 0 ∧ m.getD 8 0 ≤ 0) &&
    decide ((retainFace8Terms m permuted).Perm (retainFace8Terms m lpPolyLit))

/-- All full-certificate entries pass the polynomial and label checks. -/
theorem sdSyms_face8_check : sdSyms.all (fun e => sdSymFace8Ok e.1 e.2.1) = true := by
  decide +kernel

/-- The two last-coordinate labels are nonpositive for each symmetry entry. -/
theorem sdSyms_face8_nonpos {e : List ℕ × List ℤ × List ℤ} (he : e ∈ sdSyms) :
    e.2.1.getD 8 0 ≤ 0 ∧ (permLabel e.1 e.2.1).getD 8 0 ≤ 0 := by
  have h := List.all_eq_true.1 sdSyms_face8_check e he
  simp only [sdSymFace8Ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- Four entries move the last coordinate. -/
theorem sdSyms_face8_moves_last :
    (sdSyms.filter fun e => e.1.getD 8 8 != 8).length = 4 := by
  decide +kernel

/-- Only the two reflection entries are permutations of the full polynomial. -/
theorem sdSyms_face8_global_count :
    (sdSyms.filter fun e => decide ((lpPolyLit.map fun t =>
      (e.1.map fun k => t.1.getD k 0, t.2)).Perm lpPolyLit)).length = 2 := by
  decide +kernel

/-- For each nonpositive index, look for a term linear in that index and independent of
the other nonpositive coordinates. Such terms give beta-prime majorants at the face. -/
def face8HasLinearTerms (n : List ℤ) : Bool :=
  (List.range 9).all fun i => decide (0 < n.getD i 0) ||
    lpPolyLit.any fun t => t.1.getD i 0 == 1 && (List.range 9).all fun j =>
      decide (j = i ∨ 0 < n.getD j 0 ∨ t.1.getD j 0 = 0)

/-- Both labels of every certificate symmetry have the linear terms for the majorants. -/
theorem sdSyms_face8_linear_terms :
    sdSyms.all (fun e => face8HasLinearTerms e.2.1 &&
      face8HasLinearTerms (permLabel e.1 e.2.1)) = true := by
  decide +kernel

end QED.ThreeLoopD.SetDCertFull

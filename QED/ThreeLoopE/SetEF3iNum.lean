/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetNumTransfer
public import QED.ThreeLoopE.SetEBridgeF3i
public import QED.ThreeLoopE.SetEF3cJNum
public import QED.ThreeLoopE.SetEF3iVal

/-!
# The numerator master of `f3i` as a value of `f3c`

The numerator master of `f3i` is `∫ k₂² / (D₁ D₅ D₆ D₇)`. The change of the loop momenta
`k₁ ↦ k₃`, `k₂ ↦ k₂`, `k₃ ↦ k₁ - k₃` (`f3iNumMap`) carries the lines 1, 5, 6, 7 of `f3i` to the lines
3, 7, 5, 4 of `f3c` and `k₂² = D₂` to `k₂² = D₂`, so the master is `∫ k₂² / (D₃ D₄ D₅ D₇)` of `f3c`.
For the values this is `f3iVal_numMaster`: no momenta occur in the proof, only the polynomials of
the two families and their first derivatives on the face.
-/

public section

open QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.F3cJet QED.DimReg.LineCont
open QED.DimReg.ThreeLoop QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The lines 1, 5, 6, 7 of `f3i`. -/
private def emb : Fin 4 ↪ Fin 7 := ⟨![0, 4, 5, 6], by decide⟩

/-- Their images, the lines 3, 7, 5, 4 of `f3c`. -/
private def emb' : Fin 4 ↪ Fin 8 := ⟨![2, 6, 4, 3], by decide⟩

private theorem face (x : Fin 4 → ℝ) :
    f3iFacetG.eval (mellinZeroExtend emb x) = f3cFacetG.eval (mellinZeroExtend emb' x) := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

private theorem basis : lineFaceBasisOk 7 f3iFacetG (lineFaceActive 7 [1, 0, 0, 0, 1, 1, 1])
    [(0, [-1, 0, 0, 0, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 1, 0]),
      (3, [0, 0, 0, 0, 1, 0, 0]), (69, [1, 0, 0, 0, 0, 0, 0])] = true := by
  decide +kernel

private theorem trans_ok : numTransOk 9 9 4 (f3iU9 ++ f3iΦ9) (f3cU9 ++ f3cΦ9) [0, 1, 2, 3, 4, 5, 6]
    [0, 1, 2, 3, 4, 5, 6, 7] [1, 0, 0, 0, 1, 1, 1, 0, 0] [0, 0, 1, 1, 1, 0, 1, 0, 0]
    [7, 7, 0, 6, 5, 7, 4, 7] (some 1) (some 1) = true := by
  decide +kernel

/-- The labels that occur are positive on the face, zero off it, and relabelled by `emb`, `emb'`. -/
private theorem labels_ok : ∀ v ∈ numTerms 9 4 (f3iU9 ++ f3iΦ9) [0, 1, 2, 3, 4, 5, 6]
      [1, 0, 0, 0, 1, 1, 1, 0, 0] (some 1),
    (∀ i, 1 ≤ toVec 7 v.1.tail (emb i)) ∧ (∀ i, toVec 7 v.1.tail (emb i) =
      toVec 8 (permLabel [7, 7, 0, 6, 5, 7, 4, 7] v.1.tail) (emb' i)) ∧
    (∀ j, (∃ i, emb i = j) ∨ toVec 7 v.1.tail j = 0) ∧
    ∀ j, (∃ i, emb' i = j) ∨ toVec 8 (permLabel [7, 7, 0, 6, 5, 7, 4, 7] v.1.tail) j = 0 := by
  decide +kernel

private theorem linear : ∀ j, (∃ i, emb i = j) ∨ ∃ t ∈ f3iFacetG, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
    ∀ i, (∃ k, emb k = i) ∨ (i ≠ j → t.1.getD i 0 = 0) := by
  decide +kernel

private theorem linear' : ∀ j, (∃ i, emb' i = j) ∨ ∃ t ∈ f3cFacetG, 0 < t.2 ∧ t.1.getD j 0 = 1 ∧
    ∀ i, (∃ k, emb' k = i) ∨ (i ≠ j → t.1.getD i 0 = 0) := by
  decide +kernel

/-- **The numerator master of `f3i` is the value of `f3c`** at the numerator `D₂` over
`D₃ D₄ D₅ D₇`, at every irrational `d`. -/
theorem f3iVal_numMaster {d : ℂ} (hd : Irr d) : f3iNumHold f3iVal f3cJ d := by
  have h := f3iSplit9.jet.certVal_eq_of_numTrans f3cSplit9.jet (L := 4) rfl rfl
    (P := f3iU9 ++ f3iΦ9) (P' := f3cU9 ++ f3cΦ9) rfl rfl (by decide +kernel) (by decide +kernel)
    trans_ok hd fun v hv => by
      obtain ⟨h1, h2, h3, h4⟩ := labels_ok v hv
      exact LineFamily.val_eq_of_faces f3iFacet.toLineFamily f3cFacet.toLineFamily rfl emb emb'
        (G := f3iFacetG) (G' := f3cFacetG) rfl rfl face (by decide +kernel) basis
        (fun j hj => let ⟨t, ht, h5, h6, h7⟩ := (linear j).resolve_left hj
          ⟨t, ht, h5, h6, fun i hi => (h7 i).resolve_left hi⟩)
        (fun j hj => let ⟨t, ht, h5, h6, h7⟩ := (linear' j).resolve_left hj
          ⟨t, ht, h5, h6, fun i hi => (h7 i).resolve_left hi⟩)
        h1 h2 (fun j hj => (h3 j).resolve_left hj) (fun j hj => (h4 j).resolve_left hj)
        (by simpa using irr_add_two_mul hd 1)
  exact h.trans (f3cJ_of_ninth (n := toVec f3c.nProp f3cN2) (by decide) d).symm

end QED.ThreeLoopE

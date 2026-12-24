/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECtNumCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The lines of the counterterm pieces

`ctLines2 s n` and `ctLines1 n` hold the lines with `n` unit insertions, over all positions of the
external photon and of the insertions. `ctTwoU_sum` and `ctOneU_sum` give the sums of the
traces `seCtTwoU` and `seCtOneU` as sums over items. The denominators of `f2a` and `f1a` are taken
from the first three-loop family, and those of `f2b` from the eighth one, at `k₃ = 0`.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetETrace

open QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace Check QED.Algebra.IBPCert

/-- The kinematics of the first three-loop family (generated). -/
def ctKinA : Kin where
  mom := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [-1, 0, 0, 1],
    [-1, -1, 0, 1], [0, -1, 0, 1], [0, -1, -1, 1], [0, 0, -1, 1],
    [1, 0, 1, 0], [0, 0, 0, 1]]
  gram := [
    [[0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, -1, 1, -1, 0, 0, 0],
     [0, -1, 0, -1, 0, 0, 0, 0, 0, 1],
     [0, 1, 0, 0, -1, 0, 0, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, -1, 1, -1, 0],
     [0, 0, 1, 0, 0, 0, -1, 0, 0, 0]],
    [[0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 1, 0, 0, 0, 0, -1, 0]],
    [[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]

/-- The kinematics of the eighth three-loop family (generated). -/
def ctKinH : Kin where
  mom := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [-1, 0, 0, 1],
    [-1, -1, 0, 1], [-1, 0, -1, 1], [1, 1, 0, 0], [1, 0, 1, 0],
    [0, 1, 1, 0], [0, 0, 0, 1]]
  gram := [
    [[0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, -1, -1, 0, 0, 0, 0, 1, 0, 0],
     [0, -1, 0, -1, 0, 0, 0, 0, 1, 0],
     [0, 1, 0, 0, -1, 0, 0, 0, 0, 0]],
    [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, -1, -1, 0, 0, 0, 0, 0, 1],
     [0, -1, 0, 0, 1, -1, 0, 1, 0, 0]],
    [[0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
     [0, -1, 0, 0, 1, 0, -1, 0, 1, 0]],
    [[-1, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]

theorem ctKinA_ok : ctKinA.ok 0 = true := by decide +kernel

theorem ctKinH_ok : ctKinH.ok 7 = true := by decide +kernel

/-! ### Lines -/

/-- The three-loop family used for the two-loop skeleton `s`. -/
def ctFam (s : Fin 2) : Fin 10 := ![0, 7] s

/-- The momentum numbers of the segments of the two-loop skeletons. -/
def ctNum2 (s : Fin 2) : Fin 3 → ℕ := ![![3, 4, 5], ![3, 4, 3]] s

/-- The numbers of unit insertions on the four lines, `n = 0, 1` in total. -/
def ctIns2 (n : ℕ) : List (Fin 4 → ℕ) :=
  if n = 0 then [0] else (List.finRange 4).map fun l => Pi.single l 1

/-- The numbers of unit insertions on the two lines, `n = 0, 1, 2` in total. -/
def ctIns1 (n : ℕ) : List (Fin 2 → ℕ) :=
  if n = 0 then [0] else if n = 1 then [![1, 0], ![0, 1]] else [![2, 0], ![1, 1], ![0, 2]]

/-- The lines of the two-loop skeleton `s` with `n` unit insertions. -/
def ctLines2 (s : Fin 2) (n : ℕ) : List (List (ℕ × ℤ)) :=
  (List.finRange 3).flatMap fun j => (ctIns2 n).map fun m => ctWord (seCtOrd2 s) j (ctNum2 s) m

/-- The lines of the one-loop vertex with `n` unit insertions. -/
def ctLines1 (n : ℕ) : List (List (ℕ × ℤ)) :=
  (ctIns1 n).map fun m => ctWord seCtOrd1 0 ![3] m

variable (k₁ k₂ : Fin 4 → ℂ)

theorem ctV_nine (fam : Fin 10) : letterV fam k₁ k₂ 0 9 = sdUnitRestMomentum := by simp [letterV]

private theorem ctV_two (s : Fin 2) (i : Fin 3) :
    letterV (ctFam s) k₁ k₂ 0 (ctNum2 s i) = seCtMom2 s k₁ k₂ (seCtSeg2 s i) := by
  funext x
  fin_cases s <;> fin_cases i <;>
    simp [letterV, ctFam, ctNum2, seCtMom2, seCtSeg2, seTraceMomentum, seTraceMomentumCoeffs,
      Fin.sum_univ_four] <;> ring

private theorem ctD_two (s : Fin 2) (i : Fin 3) :
    ctD (seTraceDen (ctFam s) k₁ k₂ 0) (ctNum2 s i) =
      dotV (letterV (ctFam s) k₁ k₂ 0 (ctNum2 s i)) (letterV (ctFam s) k₁ k₂ 0 (ctNum2 s i)) +
        1 := by
  fin_cases s <;> fin_cases i <;>
    simp [letterV, ctFam, ctNum2, ctD, seTraceDen, seTraceMassSq]

private theorem ctD_photon (fam : Fin 10) (hf : fam = 0 ∨ fam = 7) :
    ctD (seTraceDen fam k₁ k₂ 0) 0 = dotV k₁ k₁ ∧
      ctD (seTraceDen fam k₁ k₂ 0) 1 = dotV k₂ k₂ := by
  rcases hf with rfl | rfl <;> constructor <;>
    simp [ctD, seTraceDen, seTraceMassSq, seTraceMomentum, seTraceMomentumCoeffs,
      Fin.sum_univ_four]

private theorem ctSum_lines {ι : Type*} (v : ℕ → Fin 4 → ℂ) (D : ℕ → ℂ) (ph : List ℕ)
    (F : ι → List (ℕ × ℤ)) (G : ι → ℂ) (y : ℂ)
    (h : ∀ i, 96 * G i = ctKap D (F i) * ((ctItems ph (F i)).map (ctVal v D)).sum) :
    ∀ l : List ι, 96 * (l.map fun i => y * G i).sum = y * ((l.map F).map fun w =>
      ctKap D w * ((ctItems ph w).map (ctVal v D)).sum).sum
  | [] => by simp
  | i :: l => by
    simp only [List.map_cons, List.sum_cons, mul_add, ctSum_lines v D ph F G y h l, ← h]
    ring

theorem ctTwoU_sum (s : Fin 2) (n : ℕ) :
    96 * ∑ j, ((ctIns2 n).map fun m => seCtTwoU s j m k₁ k₂).sum =
      ((ctPiece [20, 21] [0, 1] (ctLines2 s n)).map (ctVal (letterV (ctFam s) k₁ k₂ 0)
        (ctD (seTraceDen (ctFam s) k₁ k₂ 0)))).sum := by
  set v := letterV (ctFam s) k₁ k₂ 0 with hv
  set D := ctD (seTraceDen (ctFam s) k₁ k₂ 0) with hD
  have hf : ctFam s = 0 ∨ ctFam s = 7 := by fin_cases s <;> simp [ctFam]
  have h := fun (j : Fin 3) (m : Fin 4 → ℕ) => ctTrace_eq_items v D (seCtOrd2 s) j (ctNum2 s) m
    (ctV_nine k₁ k₂ _) (by decide) ctPh_two (by fin_cases s <;> decide) (ctD_two k₁ k₂ s)
  have h1 : ∀ j : Fin 3, 96 * ((ctIns2 n).map fun m => seCtTwoU s j m k₁ k₂).sum =
      (dotV k₁ k₁ * dotV k₂ k₂)⁻¹ * (((ctIns2 n).map fun m =>
        ctWord (seCtOrd2 s) j (ctNum2 s) m).map fun w =>
          ctKap D w * ((ctItems [20, 21] w).map (ctVal v D)).sum).sum := by
    intro j
    refine ctSum_lines v D [20, 21] _ _ _ (fun m => ?_) _
    rw [← h j m]
    simp only [hv, ctV_two]
    rfl
  rw [ctPiece_sum, Finset.mul_sum]
  simp only [h1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [hD, (ctD_photon k₁ k₂ _ hf).1, (ctD_photon k₁ k₂ _ hf).2, ← hD, ← Finset.mul_sum, mul_inv]
  congr 1
  simp [ctLines2, Fin.sum_univ_three, List.finRange_succ, add_assoc]

theorem ctOneU_sum (n : ℕ) :
    96 * ((ctIns1 n).map fun m => seCtOneU m k₁).sum =
      ((ctPiece [20] [0] (ctLines1 n)).map (ctVal (letterV 0 k₁ k₂ 0)
        (ctD (seTraceDen 0 k₁ k₂ 0)))).sum := by
  set v := letterV 0 k₁ k₂ 0 with hv
  set D := ctD (seTraceDen 0 k₁ k₂ 0) with hD
  have hm : ∀ i : Fin 1, v (![3] i) = sdUnitRestMomentum - k₁ := by
    intro i
    funext x
    fin_cases i
    simp [hv, letterV, seTraceMomentum, seTraceMomentumCoeffs, Fin.sum_univ_four]
    ring
  have hd : ∀ i : Fin 1, D (![3] i) = dotV (v (![3] i)) (v (![3] i)) + 1 := by
    intro i
    fin_cases i
    simp [hv, hD, letterV, ctD, seTraceDen, seTraceMassSq]
  have h := fun m : Fin 2 → ℕ => ctTrace_eq_items v D seCtOrd1 0 ![3] m
    (ctV_nine k₁ k₂ _) (by decide) ctPh_one (by decide) hd
  rw [ctPiece_sum]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [hD, (ctD_photon k₁ k₂ 0 (Or.inl rfl)).1, ← hD]
  refine ctSum_lines v D [20] _ _ _ (fun m => ?_) _
  rw [← h m]
  simp only [hm]

/-! ### Labels -/

/-- The labels of `f1a` in the first three-loop family, with the sign of the change of metric. -/
def ctEmbF1a (l : List ℤ) : ℤ × List ℤ :=
  (ctSgn (l.getD 0 0) * ctSgn (l.getD 1 0), [l.getD 0 0, 0, 0, l.getD 1 0, 0, 0, 0, 0, 0])

/-- The labels of `f2a` in the first three-loop family, with the sign of the change of metric. -/
def ctEmbF2a (l : List ℤ) : ℤ × List ℤ :=
  (ctSgn (l.getD 0 0) * ctSgn (l.getD 1 0) * ctSgn (l.getD 2 0) * ctSgn (l.getD 3 0) *
    ctSgn (l.getD 4 0),
    [l.getD 0 0, l.getD 1 0, 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, 0, 0, 0])

/-- The labels of `f2b` in the eighth three-loop family, with the sign of the change of metric. -/
def ctEmbF2b (l : List ℤ) : ℤ × List ℤ :=
  (ctSgn (l.getD 0 0) * ctSgn (l.getD 1 0) * ctSgn (l.getD 2 0) * ctSgn (l.getD 3 0) *
    ctSgn (l.getD 4 0),
    [l.getD 0 0, l.getD 1 0, 0, l.getD 2 0, l.getD 3 0, 0, l.getD 4 0, 0, 0])

theorem ctDen1_eq (i : Fin 2) :
    seCtDen1 k₁ i = seTraceDen 0 k₁ k₂ 0 (![0, 3] i) := by
  have e : sdUnitRestMomentum - k₁ = -k₁ + sdUnitRestMomentum := by abel
  fin_cases i <;> simp [seCtDen1, seTraceDen, seTraceMassSq, seTraceMomentum,
    seTraceMomentumCoeffs, Fin.sum_univ_four, e]

theorem ctDen2_eq (s : Fin 2) (i : Fin 5) :
    seCtDen2 s k₁ k₂ i = seTraceDen (ctFam s) k₁ k₂ 0 (![0, 1, 3, 4, ![5, 6] s] i) := by
  have e1 : ∀ k, sdUnitRestMomentum - k = -k + sdUnitRestMomentum := fun k => by abel
  have e2 : -k₁ + sdUnitRestMomentum - k₂ = -k₁ + -k₂ + sdUnitRestMomentum := by abel
  fin_cases s <;> fin_cases i <;> simp [seCtDen2, seCtMom2, ctFam, seTraceDen, seTraceMassSq,
    seTraceMomentum, seTraceMomentumCoeffs, Fin.sum_univ_four, e1, e2]

theorem ctEmbF1a_eq (l : List ℤ) : seCtEvalKira (seCtDen1 k₁) l =
    (ctEmbF1a l).1 * seTraceEvalLabel (seTraceDen 0 k₁ k₂ 0) (ctEmbF1a l).2 := by
  simp only [seCtEvalKira, ctSgn_eq, ctDen1_eq k₁ k₂, seTraceEvalLabel, sdTraceEvalLabel, ctEmbF1a,
    Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp
  ring

theorem ctEmbF2a_eq (l : List ℤ) : seCtEvalKira (seCtDen2 0 k₁ k₂) l =
    (ctEmbF2a l).1 * seTraceEvalLabel (seTraceDen 0 k₁ k₂ 0) (ctEmbF2a l).2 := by
  simp only [seCtEvalKira, ctSgn_eq, ctDen2_eq, seTraceEvalLabel, sdTraceEvalLabel, ctEmbF2a,
    Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp [ctFam]
  ring

theorem ctEmbF2b_eq (l : List ℤ) : seCtEvalKira (seCtDen2 1 k₁ k₂) l =
    (ctEmbF2b l).1 * seTraceEvalLabel (seTraceDen 7 k₁ k₂ 0) (ctEmbF2b l).2 := by
  simp only [seCtEvalKira, ctSgn_eq, ctDen2_eq, seTraceEvalLabel, sdTraceEvalLabel, ctEmbF2b,
    Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp [ctFam]
  ring

end QED.ThreeLoopE.SetETrace

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDeduce
public import QED.ChainProof.SetELetF3ad
public import QED.ChainProof.SetELetF3aPQ
public import QED.ChainProof.SetELetF3dPQ
public import QED.ThreeLoopE.SetEF3aDom
public import QED.ThreeLoopE.SetEF3dDom

/-!
# The families f3a and f3d from their letters

* `famA_of_open`, `famD_of_open`: the families for any values `LP`, `LQ` of the letters `P`, `Q`.
* `famA`, `famD`: **the hypotheses `FamA` and `FamD` of the deduction**, with all letters proved and
  the values `aVals`, `dVals`.

The proofs show that these letters are all terms of `aSharp` and `dSharp` besides the unsubtracted
densities. The electron integrals of the subtracted densities converge by `aSharp_dominated` and
`dSharp_dominated`.
-/

public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE

namespace QED.ChainProof.SetECrossMaj

private theorem pos_eq_orth : {α : Fin 8 → ℝ | ∀ i, 0 < α i} = orth (Fin (3 + 5)) := by
  ext α; exact mem_orth.symm

/-- **The family f3a** from its two letters with a two-loop vertex block. -/
theorem famA_of_open {W : LetterVals} {LP LQ : List LVal}
    (hP : LetterEq (q := 5) (fun d α => -SetEF3a.aTerm .p d α) LP)
    (hQ : LetterEq (q := 5) (fun d α => -SetEF3a.aTerm .q d α) LQ)
    (hW : W.a = [valCross, valCross] ++ LP ++ LQ ++ [valNest, valNest, valNest]) : FamA W := by
  rw [FamA, hW]
  have hd := SetEF3a.aSharp_dominated
  rw [pos_eq_orth] at hd
  have h := FamEq.of_letters (q := 5) (c := 1) (f := SetEF3a.aSharp) (B := SetEF3a.aTerm .one)
    one_ne_zero [(fun d α => -SetEF3a.aTerm .a d α, [valCross]),
      (fun d α => -SetEF3a.aTerm .b d α, [valCross]), (fun d α => -SetEF3a.aTerm .p d α, LP),
      (fun d α => -SetEF3a.aTerm .q d α, LQ), (fun d α => SetEF3a.aTerm .ab d α, [valNest]),
      (fun d α => SetEF3a.aTerm .pa d α, [valNest]), (fun d α => SetEF3a.aTerm .qb d α, [valNest])]
    (PhAll.of_sepDom (Metric.closedBall_mem_nhds _ (by norm_num)) hd SetEF3a.measurable_aSharp)
    (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [f3a_A, f3a_B, hP, hQ, f3a_AB, f3a_PA, f3a_QB])
    fun d α _ => by simp [SetEF3a.aSharp]; ring
  simpa using h

/-- **The family f3d** (and f3f) from its two letters with a two-loop vertex block. -/
theorem famD_of_open {W : LetterVals} {LP LQ : List LVal}
    (hP : LetterEq (q := 5) (fun d α => -SetEF3d.dTerm .p d α) LP)
    (hQ : LetterEq (q := 5) (fun d α => -SetEF3d.dTerm .q d α) LQ)
    (hW : W.d = [valCross] ++ LP ++ LQ ++ [valNest, valNest]) : FamD W := by
  rw [FamD, hW]
  have hd := SetEF3d.dSharp_dominated
  rw [pos_eq_orth] at hd
  have h := FamEq.of_letters (q := 5) (c := fun _ => 2) (f := SetEF3d.dSharp)
    (B := SetEF3d.dTerm .one) two_ne_zero [(fun d α => -SetEF3d.dTerm .a d α, [valCross]),
      (fun d α => -SetEF3d.dTerm .p d α, LP), (fun d α => -SetEF3d.dTerm .q d α, LQ),
      (fun d α => SetEF3d.dTerm .pa d α, [valNest]), (fun d α => SetEF3d.dTerm .qa d α, [valNest])]
    (PhAll.of_sepDom (Metric.closedBall_mem_nhds _ (by norm_num)) hd SetEF3d.measurable_dSharp)
    (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      exacts [f3d_A, hP, hQ, f3d_PA, f3d_QA])
    fun d α _ => by simp [SetEF3d.dSharp]; ring
  simpa using h

/-- The values of the letters of f3a: `A`, `B`, `P`, `Q`, `AB`, `PA`, `QB`. -/
@[expose] noncomputable def aVals : List LVal :=
  [valCross, valCross] ++ [.two F3a.aCo (cx OneBlock.fFix) (vtxDamp Engine.aPq Engine.aPV)] ++
    [.two F3a.aCo (cx OneBlock.fFix) (vtxDamp Engine.aQq Engine.aQV)] ++ [valNest, valNest, valNest]

/-- The values of the letters of f3d: `A`, `P`, `Q`, `PA`, `QA`. -/
@[expose] noncomputable def dVals : List LVal :=
  [valCross] ++ [.two F3a.aCo (cx OneBlock.fFix) (vtxDamp Engine.dPq Engine.dPV)] ++
    [.two F3a.aCo (cx OneBlock.fFix) (vtxDamp Engine.dQq Engine.dQV)] ++ [valNest, valNest]

/-- **The family f3a.** -/
theorem famA {W : LetterVals} (hW : W.a = aVals) : FamA W :=
  famA_of_open F3a.letter_P F3a.letter_Q hW

/-- **The family f3d**, also for f3f. -/
theorem famD {W : LetterVals} (hW : W.d = dVals) : FamD W :=
  famD_of_open F3d.letter_P F3d.letter_Q hW

end QED.ChainProof.SetECrossMaj

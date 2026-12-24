/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDeduce
public import QED.ChainProof.SetELetF3jA
public import QED.ChainProof.SetELetF3jC
public import QED.ChainProof.SetELetF3jD
public import QED.ChainProof.SetELetF3jOne
public import QED.ChainProof.SetELetF3jP
public import QED.ThreeLoopE.SetEF3jSharpDom

/-!
# The family f3j from its letters

* `famJ_of_letters`: **conditional** `FamJ` from the eleven letters of `jSharp`, with any values.
* `famJ_of_open`: **conditional** `FamJ` with the proved letters. Open are `P`, `A`.
* `famJ_of_A`: **conditional** `FamJ`; only the letter `A` is open.
* `famJ`: `FamJ` for `W.j = jVals`; all eleven letters are proved.

The proof shows that the eleven letters are all terms of `jSharp` besides the unsubtracted density.
A letter carries its sign in `jSharp` and not the weight `1 / 4` of the family.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.SetEF3j

namespace QED.ChainProof.SetECrossMaj

/-- **The family f3j** from its eleven letters. -/
theorem famJ_of_letters {W : LetterVals} {P A PA C PC AC PAC D AD CD ACD : List LVal}
    (hP : LetterEq (q := 3) (fun d α => -jsTerm .P d α) P)
    (hA : LetterEq (q := 3) (fun d α => -jsTerm .A d α) A)
    (hPA : LetterEq (q := 3) (fun d α => jsTerm .PA d α) PA)
    (hC : LetterEq (q := 3) (fun d α => -jsTerm .C d α) C)
    (hPC : LetterEq (q := 3) (fun d α => jsTerm .PC d α) PC)
    (hAC : LetterEq (q := 3) (fun d α => jsTerm .AC d α) AC)
    (hPAC : LetterEq (q := 3) (fun d α => -jsTerm .PAC d α) PAC)
    (hD : LetterEq (q := 3) (fun d α => -jsTerm .D d α) D)
    (hAD : LetterEq (q := 3) (fun d α => jsTerm .AD d α) AD)
    (hCD : LetterEq (q := 3) (fun d α => jsTerm .CD d α) CD)
    (hACD : LetterEq (q := 3) (fun d α => -jsTerm .ACD d α) ACD)
    (hW : W.j = P ++ A ++ PA ++ C ++ PC ++ AC ++ PAC ++ D ++ AD ++ CD ++ ACD) : FamJ W := by
  rw [FamJ, hW]
  obtain ⟨δ, hδ, g, hg, b⟩ := jSharp_dominated
  have ho : {α : Fin 6 → ℝ | ∀ i, 0 < α i} = orth (Fin (3 + 3)) := by
    ext α; exact mem_orth.symm
  rw [ho] at hg
  have hd : SetESep.SepDom volume (orth (Fin (3 + 3))) (Metric.ball 4 δ) jSharp :=
    ⟨g, hg, fun d hd α hα => b d (mem_ball_iff_norm.1 hd) α (mem_orth.1 hα)⟩
  have h := FamEq.of_letters (q := 3) (c := fun _ => 1 / 4) (f := jSharp) (B := jBare)
    (w := 1 / 4) (by norm_num) [(fun d α => -jsTerm .P d α, P), (fun d α => -jsTerm .A d α, A),
      (fun d α => jsTerm .PA d α, PA), (fun d α => -jsTerm .C d α, C),
      (fun d α => jsTerm .PC d α, PC), (fun d α => jsTerm .AC d α, AC),
      (fun d α => -jsTerm .PAC d α, PAC), (fun d α => -jsTerm .D d α, D),
      (fun d α => jsTerm .AD d α, AD), (fun d α => jsTerm .CD d α, CD),
      (fun d α => -jsTerm .ACD d α, ACD)]
    (PhAll.of_sepDom (Metric.ball_mem_nhds _ hδ) hd measurable_jSharp)
    (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hP, hA, hPA, hC, hPC, hAC, hPAC, hD, hAD, hCD, hACD])
    fun d α hα => by
      rw [← jsTerm_one d hα]
      simp [jSharp, JForest.all, JForest.card, JForest.hasP, JForest.hasA, JForest.hasC,
        JForest.hasD]
      ring
  simpa using h

/-- The value of the letter `C`. -/
noncomputable def F3j.jValC : List LVal :=
  [.two (fun d => 32 * (d - 1) * (d - 2)) (cx J2aFix.eikFix) F3j.a2bBare]

/-- The value of the letter `D`. -/
noncomputable def F3j.jValD : List LVal :=
  [.two (fun d => -512 * (d - 1) * (d - 2)) (cx OneBlock.fFix) F3j.scalC]

/-- **The family f3j** from the letters `P`, `A`. -/
theorem famJ_of_open {W : LetterVals} {P A : List LVal}
    (hP : LetterEq (q := 3) (fun d α => -jsTerm .P d α) P)
    (hA : LetterEq (q := 3) (fun d α => -jsTerm .A d α) A)
    (hW : W.j = P ++ A ++ F3j.jValPA ++ F3j.jValC ++ F3j.jValAC ++ F3j.jValD ++ F3j.jValCD) :
    FamJ W :=
  famJ_of_letters hP hA F3j.term_PA F3j.letter_C F3j.letter_PC F3j.term_AC F3j.term_PAC
    F3j.letter_D F3j.letter_AD F3j.term_CD F3j.term_ACD
    (by simp only [hW, F3j.jValC, F3j.jValD, List.append_nil])

/-- **The family f3j** from the letter `A`. -/
theorem famJ_of_A {W : LetterVals} {A : List LVal}
    (hA : LetterEq (q := 3) (fun d α => -jsTerm .A d α) A)
    (hW : W.j = F3j.jValP ++ A ++ F3j.jValPA ++ F3j.jValC ++ F3j.jValAC ++ F3j.jValD ++
      F3j.jValCD) : FamJ W :=
  famJ_of_open F3j.letter_P hA hW

/-- The values of the letters of f3j; the second list is the value of the letter `A`. -/
noncomputable def jVals : List LVal :=
  F3j.jValP ++ [.two (fun _ => 1) (cx OneFix.m1Fix) (massC [(1, 0), (1, 1)] LetA.jMN),
    .two (fun d => 16 * (d - 1) * (d - 2) ^ 2 / d) (cx expSh) F3j.a2bBare] ++
    F3j.jValPA ++ F3j.jValC ++ F3j.jValAC ++ F3j.jValD ++ F3j.jValCD

/-- **The family f3j.** -/
theorem famJ {W : LetterVals} (hW : W.j = jVals) : FamJ W :=
  famJ_of_A F3j.letter_A hW

end QED.ChainProof.SetECrossMaj

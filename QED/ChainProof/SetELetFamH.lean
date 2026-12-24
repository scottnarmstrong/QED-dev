/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDeduce
public import QED.ChainProof.SetELetF3hT3
public import QED.ChainProof.SetELetF3hT4
public import QED.ChainProof.SetELetF3hT5
public import QED.ChainProof.SetELetF3hT6
public import QED.ChainProof.SetELetF3hT7
public import QED.ChainProof.SetELetF3hT8

/-!
# The family f3h from its terms

The data of f3h have eight terms besides the unsubtracted one. The terms `5`, `6`, `7`, `8` have
only one-loop blocks. The terms `1`, `2` have a two-loop block; `3`, `4` are their mirror images.

* `famH_of_open`: the family for any values of the terms `1`, `2`, `3`, `4`.
* `hVals`: the values of the eight terms.
* `famH`: **the hypothesis `FamH` of the deduction**, with all terms proved and the values `hVals`.
-/

@[expose] public section

open QED.ThreeLoopE OneFix OneBlock J2aFix SetECert

namespace QED.ChainProof.SetECrossMaj

/-- The value of the term `5` of f3h. -/
noncomputable def F3h.val5 : List LVal :=
    [(.three (fun d => -1536 * (d - 3) * (d - 2) * (d - 1) / (d ^ 2 - 11 * d + 12)) (cx eik2Fix)
    (cx eikFix) (cx fFix)), (.three (fun d => -48 * (d - 2) * (d - 1)) (cx eik2Fix) (cx m1Fix) (cx
    m1Fix)), (.three (fun d => 96 * (d - 2) * (d - 1) * (d ^ 2 - 8 * d + 6) / (d ^ 2 - 11 * d +
    12)) (cx eik2Fix) (cx m1Fix) (cx fFix)), (.three (fun d => 384 * (d - 3) * (d - 2) * (d - 1) /
    (d ^ 2 - 11 * d + 12)) (cx eik2Fix) (cx zFix) (cx fFix)), (.three (fun d => -1536 * (d - 3) *
    (d - 2) * (d - 1) / (d ^ 2 - 11 * d + 12)) (cx eik2Fix) (cx fFix) (cx eikFix)), (.three (fun d
    => 96 * (d - 2) * (d - 1) * (d ^ 2 - 8 * d + 6) / (d ^ 2 - 11 * d + 12)) (cx eik2Fix) (cx
    fFix) (cx m1Fix)), (.three (fun d => 384 * (d - 3) * (d - 2) * (d - 1) / (d ^ 2 - 11 * d +
    12)) (cx eik2Fix) (cx fFix) (cx zFix)), (.three (fun d => -384 * (d - 2) * (d - 1) * d / (d ^
    2 - 11 * d + 12)) (cx eik2Fix) (cx fFix) (cx fFix)), (.three (fun d => -768 * (d - 2) * (d -
    1) * (d ^ 2 - 7 * d + 8) / (d ^ 2 - 11 * d + 12)) (cx eikFix) (cx eikFix) (cx fFix)), (.three
    (fun d => 48 * (d - 1) * (d - 2) ^ 2 * (d ^ 2 - 6 * d + 6) / (d ^ 2 - 11 * d + 12)) (cx
    eikFix) (cx m1Fix) (cx m1Fix)), (.three (fun d => 96 * (d - 1) * (d - 2) ^ 3 / (d ^ 2 - 11 * d
    + 12)) (cx eikFix) (cx m1Fix) (cx fFix)), (.three (fun d => 192 * (d - 2) * (d - 1) * (d ^ 2 -
    7 * d + 8) / (d ^ 2 - 11 * d + 12)) (cx eikFix) (cx zFix) (cx fFix)), (.three (fun d => -768 *
    (d - 2) * (d - 1) * (d ^ 2 - 7 * d + 8) / (d ^ 2 - 11 * d + 12)) (cx eikFix) (cx fFix) (cx
    eikFix)), (.three (fun d => 96 * (d - 1) * (d - 2) ^ 3 / (d ^ 2 - 11 * d + 12)) (cx eikFix)
    (cx fFix) (cx m1Fix)), (.three (fun d => 192 * (d - 2) * (d - 1) * (d ^ 2 - 7 * d + 8) / (d ^
    2 - 11 * d + 12)) (cx eikFix) (cx fFix) (cx zFix)), (.three (fun d => -384 * (d - 2) * (d - 1)
    * (3 * d - 4) / (d ^ 2 - 11 * d + 12)) (cx eikFix) (cx fFix) (cx fFix)), (.three (fun d => -3
    * (d - 1) * d * (d - 2) ^ 4 / (4 * (d ^ 2 - 11 * d + 12))) (cx m1Fix) (cx m1Fix) (cx m1Fix)),
    (.three (fun d => -6 * d * (d - 2) ^ 2 * (d - 1) ^ 2 / (d ^ 2 - 11 * d + 12)) (cx zFix) (cx
    m1Fix) (cx m1Fix)), (.three (fun d => 3 * (d - 1) * d * (3 * d - 4) * (d - 2) ^ 2 / (2 * (d ^
    2 - 11 * d + 12))) (cx fFix) (cx m1Fix) (cx m1Fix)), (.three (fun d => 36 * (d - 1) * (d - 2)
    ^ 2) (cx fmFix) (cx m1Fix) (cx m1Fix)), (.three (fun d => -48 * (d - 3) * (d - 2) * (d - 1))
    (cx fmmFix) (cx m1Fix) (cx m1Fix))]

/-- The value of the term `6` of f3h. -/
noncomputable def F3h.val6 : List LVal :=
    [(.three (fun d => 384 * (d - 1) * (d - 2) ^ 2 / d) (cx eikFix) (cx fFix) (cx expSh)), (.three
    (fun d => -192 * (d - 3) * (d - 1) * (d - 2) ^ 2 / d) (cx fmFix) (cx m1Fix) (cx expSh))]

/-- The value of the term `7` of f3h. -/
noncomputable def F3h.val7 : List LVal :=
    [(.three (fun d => 384 * (d - 1) * (d - 2) ^ 2 / d) (cx eikFix) (cx expSh) (cx fFix)), (.three
    (fun d => -192 * (d - 3) * (d - 1) * (d - 2) ^ 2 / d) (cx fmFix) (cx expSh) (cx m1Fix))]

/-- The value of the term `8` of f3h. -/
noncomputable def F3h.val8 : List LVal :=
    [(.three (fun d => 192 * (d - 1) * (d - 2) ^ 3 / d ^ 2) (cx fFix) (cx expSh) (cx expSh))]

/-- The weight of the terms of f3h in `famH_of_letters` is that of `dataLetter`. -/
theorem F3h.dataLetter_eq (k : ℕ) (d : ℂ) (α : Fin (3 + 3) → ℝ) :
    dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data k d α =
      (d - 2) / 12 / (1 / 6) * ([k].map fun k => dterm SetEF3h.R.data k d α).sum := by
  simp only [dataLetter, ThmR.Data.letter, ThmR.Data.tm, dterm, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  ring

/-- **The family f3h** from its four terms with a two-loop block. -/
theorem famH_of_open {W : LetterVals} {L₁ L₂ L₃ L₄ : List LVal}
    (h₁ : LetterEq (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 1) L₁)
    (h₂ : LetterEq (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 2) L₂)
    (h₃ : LetterEq (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 3) L₃)
    (h₄ : LetterEq (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data 4) L₄)
    (hW : W.h = L₁ ++ L₂ ++ L₃ ++ L₄ ++ F3h.val5 ++ F3h.val6 ++ F3h.val7 ++ F3h.val8) :
    FamH W := by
  have c {k : ℕ} {L : List LVal}
      (h : LetterEq (q := 3) (dataLetter (fun d => (d - 2) / 2) SetEF3h.R.data k) L) :
      LetterEq (q := 3) (fun d α => (d - 2) / 12 / (1 / 6) *
        ([k].map fun k => dterm SetEF3h.R.data k d α).sum) L :=
    (funext₂ (F3h.dataLetter_eq k) : dataLetter _ _ _ = _) ▸ h
  have n : SetEF3h.R.data.terms.length = 9 := by decide +kernel
  refine famH_of_letters [([1], L₁), ([2], L₂), ([3], L₃), ([4], L₄), ([5], F3h.val5),
    ([6], F3h.val6), ([7], F3h.val7), ([8], F3h.val8)] (by simp [hW])
    (n ▸ .refl (List.range 9)) fun l hl => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [c h₁, c h₂, c h₃, c h₄, c F3h.letter_5, c F3h.letter_6, c F3h.letter_7, c F3h.letter_8]

/-- The value of the terms `1` and `3` of f3h. -/
noncomputable def F3h.val1 : List LVal :=
  [.two (fun _ => 1) (cx m1Fix) (F3h.cx₂ F3h.hM), .two (fun _ => 1) (cx fFix) (F3h.cx₂ F3h.hD)]

/-- The value of the terms `2` and `4` of f3h. -/
noncomputable def F3h.val2 : List LVal :=
  [.two (fun d => 12 * (d - 2) / d) (cx expSh) (ctTwoB 3 2 (f2bV0pTarget ++ ctF2bV0pRem))]

/-- The values of the terms `1`, …, `8` of f3h. -/
noncomputable def hVals : List LVal := F3h.val1 ++ F3h.val2 ++ F3h.val1 ++ F3h.val2 ++
  F3h.val5 ++ F3h.val6 ++ F3h.val7 ++ F3h.val8

/-- **The family f3h.** -/
theorem famH {W : LetterVals} (hW : W.h = hVals) : FamH W :=
  famH_of_open F3h.letter_1 F3h.letter_2 F3h.letter_3 F3h.letter_4 hW

end QED.ChainProof.SetECrossMaj

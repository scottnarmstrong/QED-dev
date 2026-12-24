/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDeduce
public import QED.ChainProof.SetELetF3iOne
public import QED.ChainProof.SetELetF3iAB
public import QED.ChainProof.SetELetF3iC
public import QED.ChainProof.SetELetF3iP
public import QED.ChainProof.SetELetF3iPC
public import QED.ChainProof.SetELetF3iT8
public import QED.ChainProof.SetELetF3iT9
import all QED.ChainProof.SetECrossDeduce
import QED.ThreeLoopE.SetEF3iDatEq
import Mathlib.Tactic.LinearCombination

/-!
# The family f3i from its letters

The data of f3i have twelve terms: the unsubtracted term `0` and the letters `P`, `A`, `B`, `PA`,
`PB`, `C`, `PC`, `AC`, `BC`, `PAC`, `PBC`, in this order. `famI_of_open` proves `FamI` from the
letters `P`, `A`, `B`, `C`, `PC`, `AC`, `BC`; the other four are proved (`f3i_oneLetters`). That the
list of letters is complete is part of the proof (`FamEq.of_data`).

`famI` is `FamI` for `W.i = iVals`; all eleven letters are proved.
-/

@[expose] public section

open QED.ThreeLoopE J2aFix OneFix OneBlock

namespace QED.ChainProof.SetECrossMaj

/-- The letter with the number `k` of f3i has the value `L`. -/
def F3i.IsLetter (k : ℕ) (L : List LVal) : Prop :=
  LetterEq (q := 4) (dataLetter (fun _ => 1 / 2) SetEF3i.R.data k) L

/-- **f3i from its open letters.** The hypotheses are the letters `P`, `A`, `B`, `C`, `PC`, `AC`
and `BC`, with any values. -/
theorem famI_of_open {W : LetterVals} {P A B C PC AC BC : List LVal}
    (hP : F3i.IsLetter 1 P) (hA : F3i.IsLetter 2 A) (hB : F3i.IsLetter 3 B)
    (hC : F3i.IsLetter 6 C) (hPC : F3i.IsLetter 7 PC) (hAC : F3i.IsLetter 8 AC)
    (hBC : F3i.IsLetter 9 BC)
    (hW : W.i = P ++ A ++ B ++ F3i.valPA ++ F3i.valPA ++ C ++ PC ++ AC ++ BC) : FamI W := by
  obtain ⟨h4, h5, h10, h11⟩ := F3i.f3i_oneLetters
  have e (k : ℕ) : (fun (d : ℂ) (α : Fin (3 + 4) → ℝ) => (1 / 4 : ℂ) / (1 / 2) *
      (([k] : List ℕ).map fun k => dterm SetEF3i.R.data k d α).sum) =
      dataLetter (fun _ => 1 / 2) SetEF3i.R.data k := by
    funext d α
    simp only [List.map_cons, List.map_nil, List.sum_singleton, dataLetter, dterm,
      ThmR.Data.letter, ThmR.Data.tm]
    norm_num
  have h := FamEq.of_data (S := SetEF3i.R.data) (q := 4) (c := fun _ => 1 / 4) (w := 1 / 2)
    (B := SetEF3i.iTerm .one false) (by norm_num)
    [([1], P), ([2], A), ([3], B), ([4], F3i.valPA), ([5], F3i.valPA), ([6], C), ([7], PC),
      ([8], AC), ([9], BC), ([10], []), ([11], [])]
    (PhAll.of_pMaj (by norm_num) (by norm_num) SetEF3i.R.data_le)
    (fun d α _ => by
      have := SetEF3i.R.bare_eq d α
      rw [dterm]
      linear_combination 1 / 4 * this)
    (by
      rw [show SetEF3i.R.data.terms.length = 12 from rfl]
      exact .refl _)
    (by
      simp only [List.forall_mem_cons, e]
      exact ⟨hP, hA, hB, h4, h5, hC, hPC, hAC, hBC, h10, h11, by simp⟩)
  rw [FamI, hW]
  simpa using h

/-- The value of the letter `A`. -/
noncomputable def F3i.valA : List LVal :=
  [.two (fun d => 128 * (d - 2) ^ 2 * (d - 1) / d) (cx expSh) (massC [(1, 0), (1, 1)] F3i.AG0)]

/-- The value of the letter `B`. -/
noncomputable def F3i.valB : List LVal :=
  [.two (fun d => 128 * (d - 2) ^ 2 * (d - 1) / d) (cx expSh) (massC [(1, 0), (1, 1)] F3i.BG0)]

/-- The value of the letter `C`. -/
noncomputable def F3i.valC : List LVal :=
  [.two (fun d => 128 * (d - 1) * (d - 2)) (cx eikFix) (cx₂ GaussLetter.crossFix)]

/-- The value of the letter `AC`. -/
noncomputable def F3i.valAC : List LVal :=
  [.three (fun d => -128 * (d - 1) * (d - 2) ^ 2 / d) (cx eikFix) (cx fFix) (cx expSh)]

/-- The value of the letter `BC`. -/
noncomputable def F3i.valBC : List LVal :=
  [.three (fun d => -128 * (d - 1) * (d - 2) ^ 2 / d) (cx eikFix) (cx expSh) (cx fFix)]

/-- The values of the letters of f3i. -/
noncomputable def iVals : List LVal :=
  F3i.valP ++ F3i.valA ++ F3i.valB ++ F3i.valPA ++ F3i.valPA ++ F3i.valC ++ F3i.valAC ++ F3i.valBC

/-- **The family f3i.** -/
theorem famI {W : LetterVals} (hW : W.i = iVals) : FamI W := by
  have w : (fun _ : ℂ => ((1 / 2 : ℝ) : ℂ)) = fun _ => 1 / 2 := by
    funext _
    norm_num
  have hA := F3i.letter_A
  have hB := F3i.letter_B
  rw [w] at hA hB
  exact famI_of_open F3i.letter_P hA hB F3i.letter_C F3i.letter_PC F3i.letter_AC F3i.letter_BC
    (by simp only [hW, iVals, F3i.valA, F3i.valB, F3i.valC, F3i.valAC, F3i.valBC,
      List.append_nil])

end QED.ChainProof.SetECrossMaj

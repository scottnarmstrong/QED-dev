/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossBG
public import QED.ChainProof.SetECrossDeduce
public import QED.ChainProof.SetELetF3bA
public import QED.ChainProof.SetELetF3bAfw
public import QED.ChainProof.SetELetF3bAos
public import QED.ChainProof.SetELetF3bB
public import QED.ChainProof.SetELetF3bD
public import QED.ChainProof.SetELetF3bP
public import QED.ChainProof.SetELetF3gA
public import QED.ChainProof.SetELetF3gAfw
public import QED.ChainProof.SetELetF3gAos
public import QED.ChainProof.SetELetF3gD
public import QED.ChainProof.SetELetF3gPQ
public import QED.ChainProof.SetELetF3bT12
public import QED.ChainProof.SetELetF3bT13
public import QED.ChainProof.SetELetF3bT14
public import QED.ChainProof.SetELetF3bT15
public import QED.ChainProof.SetELetF3bT16
public import QED.ChainProof.SetELetF3bT17
public import QED.ChainProof.SetELetF3bT18
public import QED.ChainProof.SetELetF3bT19
public import QED.ChainProof.SetELetF3bT6
public import QED.ChainProof.SetELetF3bT7
public import QED.ChainProof.SetELetF3bT8
public import QED.ChainProof.SetELetF3bT9
public import QED.ChainProof.SetELetF3gT6
public import QED.ChainProof.SetELetF3gT7
import QED.ThreeLoopE.SetEF3bDataBare
import QED.ThreeLoopE.SetEF3gDatEq

/-!
# The families f3b and f3g from their letters

* `FamEq.of_dataLetters`: one family from its data, with every term a letter of its own.
* `famB_of_open`: **conditional** `FamB termB` with any values of the terms 3, 4, 5.
* `famB`: `FamB termB` for `W.b = bVals`; all nineteen letters are proved.
* `famG_of_open`: **conditional** `FamG termG` with any values of the terms 3 and 4.
* `famG`: `FamG termG` for `W.g = gVals`; all nine letters are proved.

The kernel checks that the numbers of the letters, with the term `0`, are all terms of the data.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.J2aFix QED.ThreeLoopE.OneFix
open QED.ThreeLoopE.OneBlock QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj

/-- **One family from the letters of its data**: the term `0` is the unsubtracted density up to a
factor, and every other term is a letter. -/
theorem FamEq.of_dataLetters {S : ThmR.Data} {q : ℕ} {c v : ℂ → ℂ}
    {B : ℂ → (Fin (3 + q) → ℝ) → ℂ} {w : ℂ} (hw : w ≠ 0) (hv : ∀ d, c d / w = v d)
    (G : List (ℕ × List LVal))
    (hf : PhAll (p := 3) fun d a => IntegrableOn (fun y => S.dens d (Fin.append a y))
      (orth (Fin q)))
    (h0 : ∀ (d : ℂ) (α : Fin (3 + q) → ℝ), (∀ i, 0 < α i) → c d * dterm S 0 d α = w * B d α)
    (hG : (0 :: G.map Prod.fst).Perm (List.range S.terms.length))
    (hL : ∀ l ∈ G, LetterEq (q := q) (dataLetter v S l.1) l.2) :
    FamEq ⟨q, c, S.dens⟩ w B (G.flatMap Prod.snd) := by
  have h := FamEq.of_data (B := B) hw (G.map fun l => ([l.1], l.2)) hf h0
    (by rw [List.flatMap_map]; exact List.map_eq_flatMap (l := G) ▸ hG) fun l hl => ?_
  · simpa only [List.flatMap_map] using h
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    have e : (fun (d : ℂ) (α : Fin (3 + q) → ℝ) => c d / w * (([m.1] : List ℕ).map fun k =>
        dterm S k d α).sum) = dataLetter v S m.1 := by
      funext d α
      simp only [hv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    simp only [e]
    exact hL m hm

/-- The weight `1 / 4` as a complex number. -/
theorem const_letter {S : ThmR.Data} {j q : ℕ} {L : List LVal}
    (h : LetterEq (q := q) (dataLetter (fun _ => ((1 / 4 : ℝ) : ℂ)) S j) L) :
    LetterEq (q := q) (dataLetter (fun _ => 1 / 4) S j) L := by
  convert h using 3
  push_cast
  ring

/-! ### f3b -/

/-- The value of the letter `P` of f3b. -/
noncomputable def bValP : List LVal :=
  [.two (fun d => -4 * (d - 1) * (d - 2) / d) (cx fFix) (vtxDamp bPq bPV)]

/-- The value of the letter `B` of f3b. -/
noncomputable def bValB : List LVal :=
  [.two (fun d => 128 * (d - 2) ^ 2 * (d - 1) / d) (cx expSh) (massC [(1, 0), (1, 1)] F3b.BG0)]

/-- The value of the letter `D` of f3b. -/
noncomputable def bValD : List LVal :=
  [.two (fun d => -128 * (d - 2) * (d - 1)) (cx fFix) (massC [(1, 0), (1, 1), (0, 1)] F3b.DG0)]

/-- The value of the letter `AD` of f3b. -/
noncomputable def bValAD : List LVal :=
  []

/-- The value of the letter `PA` of f3b. -/
noncomputable def bValPA : List LVal :=
  [(.three (fun d => -64 * (d - 1) * (d - 2) ^ 3 / d ^ 2) (cx fFix) (cx expSh) (cx expSh))]

/-- The value of the letter `BA` of f3b. -/
noncomputable def bValBA : List LVal :=
  [(.three (fun d => -64 * (d - 1) * (d - 2) ^ 3 / d ^ 2) (cx expSh) (cx fFix) (cx expSh)),
    (.three (fun d => 1024 * (d - 3) * (d - 2) * (d - 1) ^ 2 / d ^ 2) (cx expSh) (cx fmFix) (cx
    expSh))]

/-- The value of the letter `BA_os` of f3b. -/
noncomputable def bValBAos : List LVal :=
  [(.three (fun d => 64 * (d - 3) * (d - 1) * (d - 2) ^ 2 / d) (cx expSh) (cx fmFix) (cx m1Fix))]

/-- The value of the letter `BA_fw` of f3b. -/
noncomputable def bValBAfw : List LVal :=
  [(.three (fun d => -1024 * (d - 3) * (d - 2) * (d - 1) ^ 2 / d ^ 2) (cx expSh) (cx fmFix) (cx
    expSh))]

/-- The value of the letter `E` of f3b. -/
noncomputable def bValE : List LVal :=
  [(.three (fun d => -1024 * (d - 4) * (d - 2) * (d - 1) ^ 2 / (d ^ 2 - 11 * d + 12)) (cx eikFix)
    (cx eikFix) (cx m1Fix)), (.three (fun d => 32 * (d - 4) * (d - 1) * (d - 2) ^ 3 / (d ^ 2 - 11
    * d + 12)) (cx m1Fix) (cx eikFix) (cx m1Fix)), (.three (fun d => 256 * (d - 4) * (d - 2) * (d
    - 1) ^ 2 / (d ^ 2 - 11 * d + 12)) (cx zFix) (cx eikFix) (cx m1Fix)), (.three (fun d => -64 *
    (d - 2) * (d - 1)) (cx zFix) (cx eikFix) (cx fFix)), (.three (fun d => 32 * (d - 2) * (d - 1)
    * (d ^ 3 - 16 * d ^ 2 + 33 * d - 20) / (d ^ 2 - 11 * d + 12)) (cx fFix) (cx eikFix) (cx
    m1Fix)), (.three (fun d => -128 * (d - 3) * (d - 2) * (d - 1)) (cx fmFix) (cx eikFix) (cx
    m1Fix))]

/-- The value of the letter `AE` of f3b. -/
noncomputable def bValAE : List LVal :=
  [(.three (fun d => 16384 * (d - 4) * (d - 1) ^ 3 / (d * (d ^ 2 - 11 * d + 12))) (cx eikFix) (cx
    eikFix) (cx expSh)), (.three (fun d => -512 * (d - 4) * (d - 2) ^ 2 * (d - 1) ^ 2 / (d * (d ^
    2 - 11 * d + 12))) (cx m1Fix) (cx eikFix) (cx expSh)), (.three (fun d => -4096 * (d - 4) * (d
    - 1) ^ 3 / (d * (d ^ 2 - 11 * d + 12))) (cx zFix) (cx eikFix) (cx expSh)), (.three (fun d =>
    -512 * (d - 1) ^ 2 * (d ^ 3 - 16 * d ^ 2 + 33 * d - 20) / (d * (d ^ 2 - 11 * d + 12))) (cx
    fFix) (cx eikFix) (cx expSh)), (.three (fun d => 2048 * (d - 3) * (d - 1) ^ 2 / d) (cx fmFix)
    (cx eikFix) (cx expSh))]

/-- The value of the letter `AE_os` of f3b. -/
noncomputable def bValAEos : List LVal :=
  [(.three (fun d => 1024 * (d - 4) * (d - 2) * (d - 1) ^ 2 / (d ^ 2 - 11 * d + 12)) (cx eikFix)
    (cx eikFix) (cx m1Fix)), (.three (fun d => -32 * (d - 4) * (d - 1) * (d - 2) ^ 3 / (d ^ 2 - 11
    * d + 12)) (cx m1Fix) (cx eikFix) (cx m1Fix)), (.three (fun d => -256 * (d - 4) * (d - 2) * (d
    - 1) ^ 2 / (d ^ 2 - 11 * d + 12)) (cx zFix) (cx eikFix) (cx m1Fix)), (.three (fun d => -32 *
    (d - 2) * (d - 1) * (d ^ 3 - 16 * d ^ 2 + 33 * d - 20) / (d ^ 2 - 11 * d + 12)) (cx fFix) (cx
    eikFix) (cx m1Fix)), (.three (fun d => 128 * (d - 3) * (d - 2) * (d - 1)) (cx fmFix) (cx
    eikFix) (cx m1Fix))]

/-- The value of the letter `AE_fw` of f3b. -/
noncomputable def bValAEfw : List LVal :=
  [(.three (fun d => -16384 * (d - 4) * (d - 1) ^ 3 / (d * (d ^ 2 - 11 * d + 12))) (cx eikFix) (cx
    eikFix) (cx expSh)), (.three (fun d => 512 * (d - 4) * (d - 2) ^ 2 * (d - 1) ^ 2 / (d * (d ^ 2
    - 11 * d + 12))) (cx m1Fix) (cx eikFix) (cx expSh)), (.three (fun d => 4096 * (d - 4) * (d -
    1) ^ 3 / (d * (d ^ 2 - 11 * d + 12))) (cx zFix) (cx eikFix) (cx expSh)), (.three (fun d => 512
    * (d - 1) ^ 2 * (d ^ 3 - 16 * d ^ 2 + 33 * d - 20) / (d * (d ^ 2 - 11 * d + 12))) (cx fFix)
    (cx eikFix) (cx expSh)), (.three (fun d => -2048 * (d - 3) * (d - 1) ^ 2 / d) (cx fmFix) (cx
    eikFix) (cx expSh))]

/-- The value of the letter `BE` of f3b. -/
noncomputable def bValBE : List LVal :=
  [(.three (fun d => -128 * (d - 1) * (d - 2) ^ 2 / d) (cx expSh) (cx eikFix) (cx fFix))]

/-- The value of the letter `ABE` of f3b. -/
noncomputable def bValABE : List LVal :=
  []

/-- The value of the letter `DE` of f3b. -/
noncomputable def bValDE : List LVal :=
  [(.three (fun d => 256 * (d - 2) * (d - 1)) (cx eikFix) (cx eikFix) (cx fFix))]

/-- The value of the letter `ADE` of f3b. -/
noncomputable def bValADE : List LVal :=
  []

/-- The letters of f3b with their values; the arguments are the values of the open letters. -/
noncomputable def bLetters (LA LAos LAfw : List LVal) : List (ℕ × List LVal) :=
  [(1, bValP), (2, bValB), (3, LA), (4, LAos), (5, LAfw), (6, bValPA), (7, bValBA), (8, bValBAos),
    (9, bValBAfw), (10, bValD), (11, bValAD), (12, bValE), (13, bValAE), (14, bValAEos), (15,
    bValAEfw), (16, bValBE), (17, bValABE), (18, bValDE), (19, bValADE)]

/-- **The list is complete**: with the term `0` it has every term of the data once. -/
theorem b_perm (LA LAos LAfw : List LVal) :
    (0 :: (bLetters LA LAos LAfw).map Prod.fst).Perm
      (List.range SetEF3b.R.data.terms.length) := by
  have h : SetEF3b.R.data.terms.length = 20 := by decide +kernel
  rw [h]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].Perm _
  decide

/-- **f3b from its open letters**: `FamB` for every `W` with these values. -/
theorem famB_of_open {W : LetterVals} {LA LAos LAfw : List LVal}
    (hW : W.b = (bLetters LA LAos LAfw).flatMap Prod.snd)
    (hA : LetterEq (q := 4) (dataLetter (fun _ => 1 / 4) SetEF3b.R.data 3) LA)
    (hAos : LetterEq (q := 4) (dataLetter (fun _ => 1 / 4) SetEF3b.R.data 4) LAos)
    (hAfw : LetterEq (q := 4) (dataLetter (fun _ => 1 / 4) SetEF3b.R.data 5) LAfw) :
    FamB termB W := by
  rw [FamB, hW]
  refine FamEq.of_dataLetters (c := fun _ => 1 / 4) (v := fun _ => 1 / 4)
    (by norm_num : (1 : ℂ) ≠ 0) (fun _ => by norm_num) _
    (PhAll.of_pMaj (by norm_num) (by norm_num) SetEF3b.R.data_le) (fun d α h => ?_) (b_perm ..) ?_
  · have := SetEF3b.R.bare_eq d h
    rw [dterm]
    linear_combination 1 / 4 * this
  · simp only [bLetters, List.forall_mem_cons]
    exact ⟨const_letter F3b.letter_P, const_letter F3b.letter_B, hA, hAos, hAfw, F3b.letter_PA,
      F3b.letter_BA, F3b.letter_BA_os, F3b.letter_BA_fw, const_letter F3b.letter_D,
      const_letter F3b.letter_AD, F3b.letter_E, F3b.letter_AE, F3b.letter_AE_os,
      F3b.letter_AE_fw, F3b.letter_BE, F3b.letter_ABE, F3b.letter_DE, F3b.letter_ADE,
      List.forall_mem_nil _⟩

/-- The value of the letter `A` of f3b. -/
noncomputable def bValA : List LVal :=
  [.two (fun d => 256 * (d - 1) / d) (cx expSh) (massC [(1, 0), (1, 1), (0, 1)] F3b.AN)]

/-- The value of the letter `A_os` of f3b. -/
noncomputable def bValAos : List LVal :=
  [.two (fun d => 16 * (d - 2) * (d - 1)) (cx m1Fix)
    (massC [(1, 0), (1, 1), (0, 1)] F3b.AosG0)]

/-- The value of the letter `A_fw` of f3b. -/
noncomputable def bValAfw : List LVal :=
  [.two (fun d => -256 * (d - 1) ^ 2 / d) (cx expSh)
    (massC [(1, 0), (1, 1), (0, 1)] F3b.AfwG0)]

/-- The values of the letters of f3b. -/
noncomputable def bVals : List LVal := (bLetters bValA bValAos bValAfw).flatMap Prod.snd

/-- **The family f3b.** -/
theorem famB {W : LetterVals} (hW : W.b = bVals) : FamB termB W :=
  famB_of_open hW (const_letter F3b.letter_A) (const_letter F3b.letter_Aos)
    (const_letter F3b.letter_Afw)

/-! ### f3g -/

/-- The value of the letter `P` of f3g. -/
noncomputable def gValP : List LVal :=
  [.two (fun d => -4 * (d - 1) * (d - 2) / d) (cx fFix) (vtxDamp gPq gPV)]

/-- The value of the letter `Q` of f3g. -/
noncomputable def gValQ : List LVal :=
  [.two (fun d => -4 * (d - 1) * (d - 2) / d) (cx fFix) (vtxDamp gQq gQV)]

/-- The value of the letter `D` of f3g. -/
noncomputable def gValD : List LVal :=
  [.two (fun d => -128 * (d - 2) * (d - 1)) (cx fFix) (massC [(1, 0), (1, 1), (0, 1)] F3g.DG0)]

/-- The value of the letter `AD` of f3g. -/
noncomputable def gValAD : List LVal :=
  []

/-- The value of the letter `PA` of f3g. -/
noncomputable def gValPA : List LVal :=
  [(.three (fun d => -64 * (d - 1) * (d - 2) ^ 3 / d ^ 2) (cx fFix) (cx expSh) (cx expSh))]

/-- The value of the letter `QA` of f3g. -/
noncomputable def gValQA : List LVal :=
  [(.three (fun d => -64 * (d - 1) * (d - 2) ^ 3 / d ^ 2) (cx expSh) (cx fFix) (cx expSh))]

/-- The value of the letter `A_fw` of f3g. -/
noncomputable def gValAfw : List LVal :=
  [.two (fun d => -256 * (d - 1) ^ 2 / d) (cx expSh)
    (massC [(1, 0), (1, 1), (0, 1)] F3g.AfwG0)]

/-- The letters of f3g with their values; the arguments are the values of the open letters. -/
noncomputable def gLetters (LA LAos : List LVal) : List (ℕ × List LVal) :=
  [(1, gValP), (2, gValQ), (3, LA), (4, LAos), (5, gValAfw), (6, gValPA), (7, gValQA), (8, gValD),
    (9, gValAD)]

/-- **The list is complete**: with the term `0` it has every term of the data once. -/
theorem g_perm (LA LAos : List LVal) :
    (0 :: (gLetters LA LAos).map Prod.fst).Perm
      (List.range SetEF3g.R.data.terms.length) := by
  have h : SetEF3g.R.data.terms.length = 10 := by decide +kernel
  rw [h]
  change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].Perm _
  decide

/-- **f3g from its open letters**: `FamG` for every `W` with these values. -/
theorem famG_of_open {W : LetterVals} {LA LAos : List LVal}
    (hW : W.g = (gLetters LA LAos).flatMap Prod.snd)
    (hA : LetterEq (q := 4) (dataLetter (fun _ => 1 / 4) SetEF3g.R.data 3) LA)
    (hAos : LetterEq (q := 4) (dataLetter (fun _ => 1 / 4) SetEF3g.R.data 4) LAos) :
    FamG termG W := by
  rw [FamG, hW]
  refine FamEq.of_dataLetters (c := fun _ => 1 / 8) (v := fun _ => 1 / 4)
    (by norm_num : (1 / 2 : ℂ) ≠ 0) (fun _ => by norm_num) _
    (PhAll.of_pMaj (by norm_num) (by norm_num) SetEF3g.R.data_le) (fun d α h => ?_) (g_perm ..) ?_
  · have := SetEF3g.R.bare_eq d h
    rw [dterm]
    linear_combination 1 / 8 * this
  · simp only [gLetters, List.forall_mem_cons]
    exact ⟨const_letter F3g.letter_P, const_letter F3g.letter_Q, hA, hAos,
      const_letter F3g.letter_Afw, F3g.letter_PA,
      F3g.letter_QA, const_letter F3g.letter_D, const_letter F3g.letter_AD,
      List.forall_mem_nil _⟩

/-- The value of the letter `A` of f3g. -/
noncomputable def gValA : List LVal :=
  [.two (fun d => 256 * (d - 1) / d) (cx expSh) (massC [(1, 0), (1, 1), (0, 1)] F3g.AN)]

/-- The value of the letter `A_os` of f3g. -/
noncomputable def gValAos : List LVal :=
  [.two (fun d => 16 * (d - 2) * (d - 1)) (cx m1Fix)
    (massC [(1, 0), (1, 1), (0, 1)] F3g.AosG0)]

/-- The values of the letters of f3g. -/
noncomputable def gVals : List LVal := (gLetters gValA gValAos).flatMap Prod.snd

/-- **The family f3g.** -/
theorem famG {W : LetterVals} (hW : W.g = gVals) : FamG termG W :=
  famG_of_open hW (const_letter F3g.letter_A) (const_letter F3g.letter_Aos)

end QED.ChainProof.SetECrossMaj

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossFam
public import QED.ChainProof.SetEFamBG
public import QED.ChainProof.SetELetF3hT5
public import QED.ChainProof.SetELetF3hT6
public import QED.ChainProof.SetELetF3hT7
public import QED.ChainProof.SetELetF3hT8
public import QED.ChainProof.SetELetF3iAB
public import QED.ChainProof.SetELetF3jC
public import QED.ChainProof.SetELetFamI
public import QED.ChainProof.SetELetFamJ
public import QED.ChainProof.SetEOpen
public import QED.ThreeLoopE.SetEF3gDatEq

/-!
# The values of the letters

`letterW` is the explicit choice of the values. Each letter that is evaluated stands with its
value, a sum of products of named functions; every other letter stands as
its electron integral (`rawVal`), and for these only the convergence is left (`letterEq_raw`).

The letters that still stand as integrals:

* f3b and f3g: `A`, `A:os`, `A:fw`;
* f3h: `term 1`, `term 2`, `term 3`, `term 4`;
* f3i: `P`, `C`, `PC`, `AC`, `BC`;
* f3j: `P`, `A`, `PC`, `D`, `AD`.

A value has the sign of the letter in the subtracted density, without the weight of the family.
-/

public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE J2aFix OneFix Engine OneBlock OneLetter

namespace QED.ChainProof.SetECrossMaj

/-! ### Letters as integrals -/

/-- The value of a letter as its electron integral. -/
@[expose] noncomputable def rawVal {q : ℕ} (T : ℂ → (Fin (3 + q) → ℝ) → ℂ) : List LVal :=
  [.raw fun d a => SetECrossDom.eInt (T d) a]

/-- The electron integral of the letter `T` converges. -/
@[expose] def LetterConv {q : ℕ} (T : ℂ → (Fin (3 + q) → ℝ) → ℂ) : Prop :=
  PhAll fun d a => IntegrableOn (fun y => T d (Fin.append a y)) (orth (Fin q))

/-- For a letter that stands as its integral only the convergence is left. -/
theorem letterEq_raw {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ} (h : LetterConv T) :
    LetterEq T (rawVal T) := by
  refine ⟨h, h.mono fun d a _ _ => ?_⟩
  have e : lsum (rawVal T) d = SetECrossDom.eInt (T d) := by
    funext x
    simp [lsum, rawVal, LVal.val]
  rw [e]

/-- A term of the data as a group of one term. -/
theorem letterEq_group {q : ℕ} {u v : ℂ → ℂ} {D : ThmR.Data} {k : ℕ} {L : List LVal}
    (h : LetterEq (q := q) (dataLetter u D k) L) (e : ∀ d, v d = u d) :
    LetterEq (q := q) (fun d α => v d * ([k].map fun k => dterm D k d α).sum) L := by
  have : (fun (d : ℂ) (α : Fin (3 + q) → ℝ) => v d * ([k].map fun k => dterm D k d α).sum) =
      dataLetter u D k := by
    funext d α
    rw [e, List.map_singleton, List.sum_singleton]
    rfl
  rwa [this]

namespace F3h

/-! ### The letters of f3h -/

/-- The value of the letter `term 5` of f3h. -/
@[expose] noncomputable def val5 : List LVal :=
  [(.three (fun d => -1536 * (d - 3) * (d - 2) * (d - 1) / (d ^ 2 - 11 * d + 12)) (cx eik2Fix) (cx
    eikFix) (cx fFix)), (.three (fun d => -48 * (d - 2) * (d - 1)) (cx eik2Fix) (cx m1Fix) (cx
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

/-- The value of the letter `term 6` of f3h. -/
@[expose] noncomputable def val6 : List LVal :=
  [(.three (fun d => 384 * (d - 1) * (d - 2) ^ 2 / d) (cx eikFix) (cx fFix) (cx expSh)), (.three
    (fun d => -192 * (d - 3) * (d - 1) * (d - 2) ^ 2 / d) (cx fmFix) (cx m1Fix) (cx expSh))]

/-- The value of the letter `term 7` of f3h. -/
@[expose] noncomputable def val7 : List LVal :=
  [(.three (fun d => 384 * (d - 1) * (d - 2) ^ 2 / d) (cx eikFix) (cx expSh) (cx fFix)), (.three
    (fun d => -192 * (d - 3) * (d - 1) * (d - 2) ^ 2 / d) (cx fmFix) (cx expSh) (cx m1Fix))]

/-- The value of the letter `term 8` of f3h. -/
@[expose] noncomputable def val8 : List LVal :=
  [(.three (fun d => 192 * (d - 1) * (d - 2) ^ 3 / d ^ 2) (cx fFix) (cx expSh) (cx expSh))]

/-- The weight of the data in the letters of f3h. -/
@[expose] noncomputable def u : ℂ → ℂ := fun d => (d - 2) / 2

/-- The terms of the data of f3h with their values. -/
@[expose] noncomputable def groups : List (List ℕ × List LVal) :=
  [([1], rawVal (q := 3) (dataLetter u SetEF3h.R.data 1)), ([2], rawVal (q := 3) (dataLetter u
    SetEF3h.R.data 2)), ([3], rawVal (q := 3) (dataLetter u SetEF3h.R.data 3)), ([4], rawVal (q :=
    3) (dataLetter u SetEF3h.R.data 4)), ([5], val5), ([6], val6), ([7], val7), ([8], val8)]

/-- The letters that stand as integrals converge. -/
@[expose] def Conv : Prop :=
  ∀ k ∈ ([1, 2, 3, 4] : List ℕ), LetterConv (q := 3) (dataLetter u SetEF3h.R.data k)

end F3h

/-! ### All values -/

/-- A letter of f3b as its integral. -/
@[expose] noncomputable def rawB (k : ℕ) : List LVal :=
  rawVal (q := 4) (dataLetter (fun _ => 1 / 4) SetEF3b.R.data k)

/-- A letter of f3g as its integral. -/
@[expose] noncomputable def rawG (k : ℕ) : List LVal :=
  rawVal (q := 4) (dataLetter (fun _ => 1 / 4) SetEF3g.R.data k)

/-- A letter of f3i as its integral. -/
@[expose] noncomputable def rawI (k : ℕ) : List LVal :=
  rawVal (q := 4) (dataLetter (fun _ => 1 / 2) SetEF3i.R.data k)

/-- The value of the letter `A` of f3i. -/
@[expose] noncomputable def iValA : List LVal :=
  [.two (fun d => 128 * (d - 2) ^ 2 * (d - 1) / d) (cx expSh) (massC [(1, 0), (1, 1)] F3i.AG0)]

/-- The value of the letter `B` of f3i. -/
@[expose] noncomputable def iValB : List LVal :=
  [.two (fun d => 128 * (d - 2) ^ 2 * (d - 1) / d) (cx expSh) (massC [(1, 0), (1, 1)] F3i.BG0)]

/-- The values of the letters of f3i; those of `PAC` and `PBC` are zero. -/
@[expose] noncomputable def iValues : List LVal :=
  rawI 1 ++ iValA ++ iValB ++ F3i.valPA ++ F3i.valPA ++ rawI 6 ++ rawI 7 ++ rawI 8 ++ rawI 9

/-- A letter of f3j as its integral, with the sign `s`. -/
@[expose] noncomputable def rawJ (s : ℂ) (S : SetEF3j.JForest) : List LVal :=
  rawVal (q := 3) fun d α => s * SetEF3j.jsTerm S d α

/-- The values of the letters of f3j; those of `PAC` and `ACD` are zero. -/
@[expose] noncomputable def jValues : List LVal :=
  rawJ (-1) .P ++ rawJ (-1) .A ++ F3j.jValPA ++ F3j.jValC ++ rawJ 1 .PC ++ F3j.jValAC ++
    rawJ (-1) .D ++ rawJ 1 .AD ++ F3j.jValCD

/-- **The values of the letters.** -/
@[expose] noncomputable def letterW : LetterVals :=
  openW ((bLetters (rawB 3) (rawB 4) (rawB 5)).flatMap Prod.snd)
    ((gLetters (rawG 3) (rawG 4) (rawG 5)).flatMap Prod.snd) (F3h.groups.flatMap Prod.snd)
    iValues jValues

/-! ### The families -/

/-- **f3b**, from the convergence of the letters that stand as integrals. -/
theorem famB_letterW
    (h : ∀ k ∈ ([3, 4, 5] : List ℕ),
      LetterConv (q := 4) (dataLetter (fun _ => 1 / 4) SetEF3b.R.data k)) :
    FamB termB letterW :=
  famB_of_open rfl (letterEq_raw (h 3 (by decide))) (letterEq_raw (h 4 (by decide)))
    (letterEq_raw (h 5 (by decide)))

/-- **f3g**, from the convergence of the letters that stand as integrals. -/
theorem famG_letterW
    (h : ∀ k ∈ ([3, 4, 5] : List ℕ),
      LetterConv (q := 4) (dataLetter (fun _ => 1 / 4) SetEF3g.R.data k)) :
    FamG termG letterW :=
  famG_of_open rfl (fun d _ hα => SetEF3g.R.bare_eq d hα) (letterEq_raw (h 3 (by decide)))
    (letterEq_raw (h 4 (by decide))) (letterEq_raw (h 5 (by decide)))

/-- **f3i**, from the convergence of the letters that stand as integrals. -/
theorem famI_letterW
    (h : ∀ k ∈ ([1, 6, 7, 8, 9] : List ℕ),
      LetterConv (q := 4) (dataLetter (fun _ => 1 / 2) SetEF3i.R.data k)) :
    FamI letterW := by
  have w (k : ℕ) {L : List LVal}
      (h : LetterEq (q := 4) (dataLetter (fun _ => ((1 / 2 : ℝ) : ℂ)) SetEF3i.R.data k) L) :
      F3i.IsLetter k L := by
    have e : (((1 / 2 : ℝ) : ℂ)) = 1 / 2 := by push_cast; ring
    rwa [e] at h
  exact famI_of_open (letterEq_raw (h 1 (by decide))) (w 2 F3i.letter_A) (w 3 F3i.letter_B)
    (letterEq_raw (h 6 (by decide))) (letterEq_raw (h 7 (by decide)))
    (letterEq_raw (h 8 (by decide))) (letterEq_raw (h 9 (by decide))) rfl

private theorem rawJ_eq (s : ℂ) (S : SetEF3j.JForest)
    (h : LetterConv (q := 3) (SetEF3j.jsTerm S)) :
    LetterEq (q := 3) (fun d α => s * SetEF3j.jsTerm S d α) (rawJ s S) :=
  letterEq_raw (h.mono fun _ _ _ h => h.const_mul s)

/-- **f3j**, from the convergence of the letters that stand as integrals. -/
theorem famJ_letterW
    (h : ∀ S ∈ ([.P, .A, .PC, .D, .AD] : List SetEF3j.JForest),
      LetterConv (q := 3) (SetEF3j.jsTerm S)) :
    FamJ letterW := by
  have p (S : SetEF3j.JForest) (r : LetterConv (q := 3) (SetEF3j.jsTerm S)) :
      LetterEq (q := 3) (fun d α => SetEF3j.jsTerm S d α) (rawJ 1 S) := by
    simpa only [one_mul] using rawJ_eq 1 S r
  have m (S : SetEF3j.JForest) (r : LetterConv (q := 3) (SetEF3j.jsTerm S)) :
      LetterEq (q := 3) (fun d α => -SetEF3j.jsTerm S d α) (rawJ (-1) S) := by
    simpa only [neg_one_mul] using rawJ_eq (-1) S r
  exact famJ_of_open (m .P (h _ (by simp))) (m .A (h _ (by simp))) (p .PC (h _ (by simp)))
    (m .D (h _ (by simp))) (p .AD (h _ (by simp))) rfl

/-- **f3h**, from the convergence of the letters that stand as integrals. -/
theorem famH_letterW (h : F3h.Conv) : FamH letterW := by
  refine famH_of_letters F3h.groups rfl (by decide) fun l hl => ?_
  simp only [F3h.groups, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact letterEq_group (letterEq_raw (h 1 (by decide))) fun d => by simp only [F3h.u]; ring
  · exact letterEq_group (letterEq_raw (h 2 (by decide))) fun d => by simp only [F3h.u]; ring
  · exact letterEq_group (letterEq_raw (h 3 (by decide))) fun d => by simp only [F3h.u]; ring
  · exact letterEq_group (letterEq_raw (h 4 (by decide))) fun d => by simp only [F3h.u]; ring
  · exact letterEq_group F3h.letter_5 fun d => by ring
  · exact letterEq_group F3h.letter_6 fun d => by ring
  · exact letterEq_group F3h.letter_7 fun d => by ring
  · exact letterEq_group F3h.letter_8 fun d => by ring

end QED.ChainProof.SetECrossMaj

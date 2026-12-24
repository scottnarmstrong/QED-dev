/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDeduce
public import QED.ChainProof.SetELetterSplit
public import QED.ChainProof.SetELetF3jT0
public import QED.ChainProof.SetELetF3jT1
public import QED.ChainProof.SetELetF3jT2
public import QED.ChainProof.SetELetF3jT3
public import QED.ChainProof.SetELetF3jT4
public import QED.ChainProof.SetELetF3jT6
public import QED.ChainProof.SetELetF3jT8
import Mathlib.Tactic.Ring

/-!
# The letters `C D`, `P A`, `A C`, `P A C`, `A C D` of f3j

All blocks of these letters are one-loop blocks. `P A` and `A C` have two parts, since the
subtraction of `A` has two exponents: the on-shell part and the part with `exp (-α₂)`. For `P A C`
and `A C D` the first part is zero, and the values are `0`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.SetEF3j QED.ChainProof.SetECrossDom
open QED.Algebra.IBPCert (LinComb)
open J2aFix OneFix OneBlock

namespace QED.ChainProof.SetECrossMaj

/-- The sum of two letters. -/
theorem LetterEq.add {q : ℕ} {T T' : ℂ → (Fin (3 + q) → ℝ) → ℂ} {L L' : List LVal}
    (h : LetterEq T L) (h' : LetterEq T' L') :
    LetterEq (fun d α => T d α + T' d α) (L ++ L') := by
  refine ⟨h.1.mono₂ h'.1 fun d a _ i i' => i.add i',
    ((h.1.and h'.1).perm.and h.2).mono₂ h'.2 fun d a _ i e' => ?_⟩
  obtain ⟨i, e⟩ := i
  have e1 : photonSym (eInt fun α => T d α + T' d α) a =
      photonSym (fun x => eInt (T d) x + eInt (T' d) x) a :=
    photonSym_congr fun s => integral_add (i s).1 (i s).2
  have e2 : lsum (L ++ L') d = fun x => lsum L d x + lsum L' d x := by
    funext x; simp [lsum]
  rw [e1, e2, photonSym_add, photonSym_add, e, e']

namespace F3j

variable {d : ℂ} {α : Fin 6 → ℝ}

/-- A term with `A` and with one-loop blocks only. -/
theorem jsTerm_A {S : JForest} (hA : S.hasA = true) (h : (S.hasP || S.hasC) = true)
    (h1 : oOk (jsOs S) = true) (h2 : oOk (jsPh S) = true) :
    jsTerm S d α = -(d - 1) * (d - 2) * ((bif S.hasC then 1 / 4 else 1) * (1 / 2)) *
      (f3jO.letter (oTerm true (!S.hasP) (jsOs S)) d α +
        f3jO.letter (oTerm false (!S.hasP) (jsPh S)) d α) := by
  rw [oTerm_letter d _ _ h1, oTerm_letter d _ _ h2, jsTerm,
    jForU_both (by rw [hA, Bool.true_or]) h, jsNum]
  simp only [jParS, jParT, hA, h, Bool.true_or, Bool.cond_true]
  ring

/-- The term of `C D`. -/
theorem jsTerm_CD : jsTerm .CD d α =
    -(d - 1) * (d - 2) / 4 * f3jO.letter (oTerm true true (jsBase .CD)) d α := by
  rw [oTerm_letter d _ _ (by decide +kernel), jsTerm, jForU_both rfl rfl, jsNum]
  simp only [jParS, jParT, JForest.hasA, JForest.hasC, JForest.hasD, JForest.hasP, Bool.or_true,
    Bool.cond_true, Bool.cond_false, Bool.not_false]
  ring

/-- An empty numerator gives zero. -/
theorem letter_nil (a b : Bool) : f3jO.letter (oTerm a b []) d α = 0 := by
  rw [oTerm_letter d a b rfl]; simp [jpEv]

/-- The value of `C D`. -/
noncomputable def jValCD : List LVal :=
  [.three (fun d => 512 * (d - 2) * (d - 1)) (cx eikFix) (cx eikFix) (cx fFix)]

/-- The value of `P A`. -/
noncomputable def jValPA : List LVal :=
  [.three (fun d => 128 * (d - 3) * (d - 1) * d) (cx fmFix) (cx expSh) (cx m1Fix),
    .three (fun d => 128 * (d - 1) * (d - 2) ^ 3 / d ^ 2) (cx fFix) (cx expSh) (cx expSh),
    .three (fun d => -2048 * (d - 3) * (d - 2) * (d - 1) ^ 2 / d ^ 2) (cx fmFix) (cx expSh)
      (cx expSh)]

/-- The value of `A C`. -/
noncomputable def jValAC : List LVal :=
  [.three (fun d => -256 * (d - 3) * (d - 2) * (d - 1)) (cx eikFix) (cx fmFix) (cx m1Fix),
    .three (fun d => 256 * (d - 1) * (d - 2) ^ 2 / d) (cx eikFix) (cx fFix) (cx expSh)]

/-- **The letter `C D` of f3j.** -/
theorem term_CD : LetterEq (q := 3) (fun d α => jsTerm .CD d α) jValCD :=
  letter_CD.congr fun _ _ _ => jsTerm_CD

/-- **The letter `P A` of f3j.** -/
theorem term_PA : LetterEq (q := 3) (fun d α => jsTerm .PA d α) jValPA :=
  (letter_PA_os.add letter_PA_ph).congr fun d α _ => by
    rw [jsTerm_A rfl rfl (by decide +kernel) (by decide +kernel)]
    change _ = -(d - 1) * (d - 2) / 2 * f3jO.letter (oTerm true false (jsOs .PA)) d α +
      -(d - 1) * (d - 2) / 2 * f3jO.letter (oTerm false false (jsPh .PA)) d α
    simp only [JForest.hasC, JForest.hasP, Bool.cond_false, Bool.not_true]
    ring

/-- **The letter `A C` of f3j.** -/
theorem term_AC : LetterEq (q := 3) (fun d α => jsTerm .AC d α) jValAC :=
  (letter_AC_os.add letter_AC_ph).congr fun d α _ => by
    rw [jsTerm_A rfl rfl (by decide +kernel) (by decide +kernel)]
    change _ = -(d - 1) * (d - 2) / 8 * f3jO.letter (oTerm true true (jsOs .AC)) d α +
      -(d - 1) * (d - 2) / 8 * f3jO.letter (oTerm false true (jsPh .AC)) d α
    simp only [JForest.hasC, JForest.hasP, Bool.cond_true, Bool.not_false]
    ring

/-- **The letter `P A C` of f3j** is zero. -/
theorem term_PAC : LetterEq (q := 3) (fun d α => -jsTerm .PAC d α) [] :=
  letter_PAC.congr fun d α _ => by
    rw [jsTerm_A rfl rfl (by decide +kernel) (by decide +kernel),
      show jsOs .PAC = [] by decide +kernel, letter_nil]
    change _ = (d - 1) * (d - 2) / 8 * f3jO.letter (oTerm false false (jsPh .PAC)) d α
    simp only [JForest.hasC, JForest.hasP, Bool.cond_true, Bool.not_true]
    ring

/-- **The letter `A C D` of f3j** is zero. -/
theorem term_ACD : LetterEq (q := 3) (fun d α => -jsTerm .ACD d α) [] :=
  letter_ACD.congr fun d α _ => by
    rw [jsTerm_A rfl rfl (by decide +kernel) (by decide +kernel),
      show jsOs .ACD = [] by decide +kernel, letter_nil]
    change _ = (d - 1) * (d - 2) / 8 * f3jO.letter (oTerm false true (jsPh .ACD)) d α
    simp only [JForest.hasC, JForest.hasP, Bool.cond_true, Bool.not_false]
    ring

end F3j

end QED.ChainProof.SetECrossMaj

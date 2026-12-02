/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamWordData
import QED.ChainProof.SetDWardParamCertificates

/-! # Degree and row allocation certificates for all Ward words -/

public section

open QED.ChainProof.SetALinkV
open QED.ChainProof.SetDNest

namespace QED.ChainProof.SetDWard

theorem sd_paramWordDegree_le_two (masked : Bool) (g : Fin 3) (mode : Option Bool)
    (j : Fin 4) (i : Fin 9) : sdParamWordDegree masked g mode j i ≤ 2 := by
  refine Fin.addCases (m := 5) (n := 4) ?_ ?_ i
  · intro k
    simp only [sdParamWordDegree, Fin.addCases_left]
    fin_cases k <;> decide +kernel
  · intro k
    simp only [sdParamWordDegree, Fin.addCases_right, sdParamSlotDegree]
    cases sdParamMask masked g k <;> by_cases h : k = j <;> cases mode <;> simp [h]
    all_goals rename_i b; cases b <;> simp

theorem sd_paramWordDegree_num_total (masked : Bool) (g : Fin 3) (j : Fin 4) :
    (∑ i, sdParamWordDegree masked g (some false) j i) + 12 < 2 * (8 + 1) := by
  cases masked <;> fin_cases g <;> fin_cases j <;> decide +kernel

theorem sd_paramWordDegree_current_total (g : Fin 3) (j : Fin 4) :
    (∑ i, sdParamWordDegree true g none j i) + 12 < 2 * (8 + 1) := by
  fin_cases g <;> fin_cases j <;> decide +kernel

theorem sd_paramWordDegree_den_total (masked : Bool) (g : Fin 3) (j : Fin 4) :
    (∑ i : Fin 10,
      Fin.snoc (α := fun _ : Fin 10 => ℕ) (sdParamWordDegree masked g (some true) j) 0 i) + 12 <
      2 * (9 + 1) := by
  cases masked <;> fin_cases g <;> fin_cases j <;> decide +kernel

theorem sd_paramRows_class (o : Bool) (g : Fin 3) (i : Fin 9) :
    sdParamRows o g i = sdWardRows o (sdParamClass g i) ∨
      sdParamRows o g i = -sdWardRows o (sdParamClass g i) := by
  unfold sdParamRows
  split <;> simp

theorem sd_paramRepeatedRows_class (o : Bool) (g : Fin 3) (j : Fin 4) (i : Fin 10) :
    sdParamRepeat (sdParamRows o g) j i = sdWardRows o (sdParamRepeat (sdParamClass g) j i) ∨
      sdParamRepeat (sdParamRows o g) j i = -sdWardRows o (sdParamRepeat (sdParamClass g) j i) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [sdParamRepeat, Fin.snoc_last]
    exact sd_paramRows_class _ _ _
  | cast i =>
    simp only [sdParamRepeat, Fin.snoc_castSucc]
    exact sd_paramRows_class _ _ _

/-- The allocated exponent for a numerator derivative, including masked slots. -/
theorem sd_paramBasis_wordNumerator (o masked : Bool) (g : Fin 3) (j : Fin 4) :
    BasisCrit (sdWardRows o)
      (fun x => mergeE (sdParamClass g)
        (fun i => 2 - sdParamWordDegree masked g (some false) j i) x * 3) 13 := by
  apply (sd_paramBasis_derivative o g (sdSlots g j).1).mono_e
  intro x
  cases masked <;> fin_cases g <;> fin_cases j <;> fin_cases x <;> decide +kernel

/-- The extra reciprocal in a denominator derivative compensates the higher numerator degree. -/
theorem sd_paramBasis_wordDenominator (o masked : Bool) (g : Fin 3) (j : Fin 4) :
    BasisCrit (sdWardRows o)
      (fun x => mergeE (sdParamRepeat (sdParamClass g) j)
        (fun i => 2 -
          Fin.snoc (α := fun _ : Fin 10 => ℕ) (sdParamWordDegree masked g (some true) j) 0 i)
        x * 3) 13 := by
  apply (sd_paramBasis_derivative o g (sdSlots g j).1).mono_e
  intro x
  cases masked <;> fin_cases g <;> fin_cases j <;> fin_cases x <;> decide +kernel

/-- Masking the two gap propagators also makes the derivative of the omitted current finite. -/
theorem sd_paramBasis_wordCurrent (o : Bool) (g : Fin 3) (j : Fin 4) :
    BasisCrit (sdWardRows o)
      (fun x => mergeE (sdParamClass g) (fun i => 2 - sdParamWordDegree true g none j i) x * 3)
      13 := by
  apply (sd_paramBasis_derivative o g g).mono_e
  intro x
  fin_cases g <;> fin_cases j <;> fin_cases x <;> decide +kernel

end QED.ChainProof.SetDWard

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.ValueFamily
import QED.ChainProof.SetERegIntBare

/-!
# The values of eight families with three photon weights

The families f3a, f3b, f3c, f3d, f3g, f3h, f3i and f3j have tables of their lines, and their
densities in the parameters of the table are known. Hence their values with arbitrary photon weights
follow from `familyValue_of_table`. The families f3e and f3f are in a later file.

* `integral_famIntegrand_plain`: for three equal weights of a pair of masses, the value of a family
  is `64 π⁶` times the regulated three-loop value `aSetE` of the family.
-/

public section

open Complex MeasureTheory
open QED.WickModel (Params)
open QED.ThreeLoopE (ctReg)
open QED.DimReg.DilVal
open QED.ChainProof.SetEThree QED.ChainProof.SetECrossDom QED.ChainProof.SetECtProj

namespace QED.FourLoop.SetThree

theorem familyValue_f3a : FamilyValue 0 1 :=
  familyValue_of_table (q := 5) (z := 1) famTable_f3a labelOk_f3a (fun _ hα => densThree_f3a hα)
    (funext fun _ => (one_mul _).symm)

theorem familyValue_f3b : FamilyValue 1 1 :=
  familyValue_of_table (q := 4) famTable_f3b labelOk_f3b (fun _ hα => densThree_f3b hα) rfl

theorem familyValue_f3c : FamilyValue 2 1 :=
  familyValue_of_table (q := 5) (z := 1) famTable_f3c labelOk_f3c
    (fun _ hα => densThree_f3c_ext hα) (funext fun _ => (one_mul _).symm)

theorem familyValue_f3d : FamilyValue 3 1 :=
  familyValue_of_table (q := 5) (z := 1) famTable_f3d labelOk_f3d
    (fun _ hα => (densThree_f3d hα).trans (one_mul _).symm) (funext fun _ => (one_mul _).symm)

theorem familyValue_f3g : FamilyValue 6 1 :=
  familyValue_of_table (q := 4) famTable_f3g labelOk_f3g (fun _ hα => densThree_f3g hα) rfl

theorem familyValue_f3h : FamilyValue 7 1 :=
  familyValue_of_table (q := 3) famTable_f3h labelOk_f3h (fun _ hα => densThree_f3h hα) rfl

theorem familyValue_f3i : FamilyValue 8 1 :=
  familyValue_of_table (q := 4) famTable_f3i labelOk_f3i (fun _ hα => densThree_f3i hα) rfl

theorem familyValue_f3j : FamilyValue 9 1 :=
  familyValue_of_table (q := 3) famTable_f3j labelOk_f3j (fun _ hα => densThree_f3j hα) rfl

/-- **Three equal weights of the pair of masses `mγ < Λ`**: the value of a family is `64 π⁶` times
its regulated three-loop value. -/
theorem integral_famIntegrand_plain {f : Fin 10} {σ : Equiv.Perm (Fin 3)} (H : FamilyValue f σ)
    {P : Params} (hm : 0 < P.m) {mγ Λ : ℝ} (h0 : 0 < mγ) (h1 : mγ < Λ) (h2 : mγ < 2 * P.m)
    {β : Fin 3 → ℝ} (hβ : ShiftThree (mγ / P.m) β) (hP : DoublePole f ((mγ / P.m) ^ 2) β) :
    ∫ ℓ, famIntegrand f (fun _ => photonOf (ctReg (mγ / P.m) (Λ / P.m))) (shiftPt I β ℓ) =
      64 * (Real.pi : ℂ) ^ 6 * (aSetE P f mγ Λ : ℂ) := by
  have hq : 0 < mγ / P.m := div_pos h0 hm
  obtain ⟨-, h3, h4⟩ := H _ (fun _ => ctReg (mγ / P.m) (Λ / P.m)) β
    (fun _ => photonWeight_pair hq (div_le_div_of_nonneg_right h1.le hm.le))
    (by rwa [Real.sqrt_sq hq.le]) hP
  have h5 := hasVal_model (bareRegInt P) h0 h1 h2 f
  rw [h4]
  have h6 := (HasVal.of_integrableOn h3).unique h5
  rw [h6]
  ring

end QED.FourLoop.SetThree

end

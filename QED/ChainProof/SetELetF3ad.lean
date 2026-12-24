/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterForm
public import QED.ThreeLoopE.SetECrossConv
import Mathlib.Tactic.Ring

/-!
# The letters of `f3a` and `f3d` with one-loop vertex blocks, in the form `LetterEq`

The letters carry their signs in the subtracted densities `aSharp`, `dSharp`. The two values are

* `valNest`: `32 (d - 1) (d - 2) ^ 3 / d ^ 2` times `fFix`, `expSh`, `expSh`, for `AB`, `PA`, `QB`
  of f3a and `PA`, `QA` of f3d;
* `valCross`: `-32 (d - 1) (d - 2) ^ 2 / d` times `expSh` and `crossFix`, the crossed two-loop graph
  at fixed photon parameters, for `A`, `B` of f3a and `A` of f3d.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ChainProof.SetECrossDom
open OneBlock GaussLetter

namespace QED.ChainProof.SetECrossMaj

/-- The mean over the photon names does not depend on the names. -/
theorem photonSym_comp (g : (Fin 3 → ℝ) → ℂ) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ) :
    photonSym (fun a => g (a ∘ σ)) a = photonSym g a := by
  simp only [photonSym, Function.comp_assoc]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun s => ?_)
  rfl

/-- **`LetterEq` from the value at positive photon parameters**, with the photons renamed. -/
theorem letterEq_perm (σ : Equiv.Perm (Fin 3)) {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ}
    {L : List LVal} (h : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      IntegrableOn (fun y => T d (Fin.append a y)) (orth (Fin q)) ∧
        eInt (T d) a = lsum L d (a ∘ σ)) : LetterEq T L := by
  refine ⟨phAll_of fun d h4 h5 a ha => (h d h4 h5 a ha).1, phAll_of fun d h4 h5 a ha => ?_⟩
  rw [← photonSym_comp (lsum L d) σ a]
  simp only [photonSym]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => (h d h4 h5 _ fun i => ha _).2)

/-- A real function of `d` and of two photon parameters, as a factor of `LVal`. -/
noncomputable def cx₂ (f : ℝ → ℝ → ℝ → ℝ) (d : ℂ) (b c : ℝ) : ℂ := (f d.re b c : ℂ)

/-- The value of the letters with two nested or disjoint one-loop vertex blocks. -/
noncomputable def valNest : LVal :=
  .three (fun d => 32 * (d - 1) * (d - 2) ^ 3 / d ^ 2) (cx fFix) (cx expSh) (cx expSh)

/-- The value of the letters with one one-loop vertex block. -/
noncomputable def valCross : LVal :=
  .two (fun d => -(32 * (d - 1) * (d - 2) ^ 2 / d)) (cx expSh) (cx₂ crossFix)

theorem lsum_nest (d : ℝ) (a : Fin 3 → ℝ) : lsum [valNest] d a =
    ((32 * (d - 1) * (d - 2) ^ 3 / d ^ 2 * (fFix d (a 0) * expSh d (a 1) * expSh d (a 2)) : ℝ) :
      ℂ) := by
  simp [lsum, valNest, LVal.val, cx]

theorem lsum_cross (d : ℝ) (a : Fin 3 → ℝ) : lsum [valCross] d a =
    ((-(32 * (d - 1) * (d - 2) ^ 2 / d) * (expSh d (a 0) * crossFix d (a 1) (a 2)) : ℝ) : ℂ) := by
  simp [lsum, valCross, LVal.val, cx, cx₂]

theorem eInt_neg {q : ℕ} (T : ℂ → (Fin (3 + q) → ℝ) → ℂ) (d : ℂ) (a : Fin 3 → ℝ) :
    eInt (fun α => -T d α) a = -eInt (T d) a := integral_neg _

private theorem exp_two (x y : ℝ) : Real.exp (-(x + y)) = Real.exp (-x) * Real.exp (-y) := by
  rw [← Real.exp_add]; congr 1; ring

/-- The letter `A` of f3a. -/
theorem f3a_A : LetterEq (q := 5) (fun d α => -SetEF3a.aTerm .a d α) [valCross] :=
  letterEq_perm (finRotate 3)⁻¹ fun d h4 _ a ha => by
    refine ⟨(SetEF3a.integrableOn_aLetter_ab h4 ha).1.neg, ?_⟩
    have e : (a ∘ ⇑(finRotate 3)⁻¹) 0 = a 2 ∧ (a ∘ ⇑(finRotate 3)⁻¹) 1 = a 0 ∧
      (a ∘ ⇑(finRotate 3)⁻¹) 2 = a 1 := ⟨congrArg a (by decide), congrArg a (by decide),
        congrArg a (by decide)⟩
    rw [eInt_neg, eInt, (SetEF3a.aLetter_a h4 ha).2, lsum_cross, e.1, e.2.1, e.2.2,
      ← Complex.ofReal_neg, expSh]
    congr 1; ring

/-- The letter `B` of f3a. -/
theorem f3a_B : LetterEq (q := 5) (fun d α => -SetEF3a.aTerm .b d α) [valCross] :=
  letterEq_perm 1 fun d h4 _ a ha => by
    refine ⟨(SetEF3a.integrableOn_aLetter_ab h4 ha).2.neg, ?_⟩
    rw [eInt_neg, eInt, (SetEF3a.aLetter_b h4 ha).2, lsum_cross, ← Complex.ofReal_neg, expSh]
    simp only [Function.comp_apply, Equiv.Perm.coe_one, id]
    congr 1; ring

/-- The letter `AB` of f3a. -/
theorem f3a_AB : LetterEq (q := 5) (fun d α => SetEF3a.aTerm .ab d α) [valNest] :=
  letterEq_perm (Equiv.swap 0 1) fun d h4 _ a ha => by
    refine ⟨(SetEF3a.aLetter_ab h4 ha).1, ?_⟩
    have e : (a ∘ Equiv.swap 0 1) 0 = a 1 ∧ (a ∘ Equiv.swap 0 1) 1 = a 0 ∧
      (a ∘ Equiv.swap 0 1) 2 = a 2 := ⟨congrArg a (by decide), congrArg a (by decide),
        congrArg a (by decide)⟩
    rw [eInt, (SetEF3a.aLetter_ab h4 ha).2, lsum_nest, e.1, e.2.1, e.2.2, exp_two, expSh, expSh]
    congr 1; ring

/-- The letter `PA` of f3a. -/
theorem f3a_PA : LetterEq (q := 5) (fun d α => SetEF3a.aTerm .pa d α) [valNest] :=
  letterEq_perm 1 fun d h4 _ a ha => by
    refine ⟨(SetEF3a.aLetter_pa h4 ha).1, ?_⟩
    rw [eInt, (SetEF3a.aLetter_pa h4 ha).2, lsum_nest, exp_two, expSh, expSh]
    simp only [Function.comp_apply, Equiv.Perm.coe_one, id]
    congr 1; ring

/-- The letter `QB` of f3a. -/
theorem f3a_QB : LetterEq (q := 5) (fun d α => SetEF3a.aTerm .qb d α) [valNest] :=
  letterEq_perm (Equiv.swap 0 2) fun d h4 _ a ha => by
    refine ⟨(SetEF3a.aLetter_qb h4 ha).1, ?_⟩
    have e : (a ∘ Equiv.swap 0 2) 0 = a 2 ∧ (a ∘ Equiv.swap 0 2) 1 = a 1 ∧
      (a ∘ Equiv.swap 0 2) 2 = a 0 := ⟨congrArg a (by decide), congrArg a (by decide),
        congrArg a (by decide)⟩
    rw [eInt, (SetEF3a.aLetter_qb h4 ha).2, lsum_nest, e.1, e.2.1, e.2.2, exp_two, expSh, expSh]
    congr 1; ring

/-- The letter `A` of f3d. -/
theorem f3d_A : LetterEq (q := 5) (fun d α => -SetEF3d.dTerm .a d α) [valCross] :=
  letterEq_perm (finRotate 3)⁻¹ fun d h4 _ a ha => by
    refine ⟨(SetEF3d.integrableOn_dLetter_a h4 ha).neg, ?_⟩
    have e : (a ∘ ⇑(finRotate 3)⁻¹) 0 = a 2 ∧ (a ∘ ⇑(finRotate 3)⁻¹) 1 = a 0 ∧
      (a ∘ ⇑(finRotate 3)⁻¹) 2 = a 1 := ⟨congrArg a (by decide), congrArg a (by decide),
        congrArg a (by decide)⟩
    rw [eInt_neg, eInt, (SetEF3d.dLetter_a h4 ha).2, lsum_cross, e.1, e.2.1, e.2.2,
      ← Complex.ofReal_neg, expSh]
    congr 1; ring

/-- The letter `PA` of f3d. -/
theorem f3d_PA : LetterEq (q := 5) (fun d α => SetEF3d.dTerm .pa d α) [valNest] :=
  letterEq_perm 1 fun d h4 _ a ha => by
    refine ⟨(SetEF3d.dLetter_pa h4 ha).1, ?_⟩
    rw [eInt, (SetEF3d.dLetter_pa h4 ha).2, lsum_nest, exp_two, expSh, expSh]
    simp only [Function.comp_apply, Equiv.Perm.coe_one, id]
    congr 1; ring

/-- The letter `QA` of f3d. -/
theorem f3d_QA : LetterEq (q := 5) (fun d α => SetEF3d.dTerm .qa d α) [valNest] :=
  letterEq_perm (Equiv.swap 0 1) fun d h4 _ a ha => by
    refine ⟨(SetEF3d.dLetter_qa h4 ha).1, ?_⟩
    have e : (a ∘ Equiv.swap 0 1) 0 = a 1 ∧ (a ∘ Equiv.swap 0 1) 1 = a 0 ∧
      (a ∘ Equiv.swap 0 1) 2 = a 2 := ⟨congrArg a (by decide), congrArg a (by decide),
        congrArg a (by decide)⟩
    rw [eInt, (SetEF3d.dLetter_qa h4 ha).2, lsum_nest, e.1, e.2.1, e.2.2, exp_two, expSh, expSh]
    congr 1; ring

/-- **The letters of f3a with one-loop vertex blocks**, with their signs. -/
theorem f3a_oneLetters :
    LetterEq (q := 5) (fun d α => -SetEF3a.aTerm .a d α) [valCross] ∧
      LetterEq (q := 5) (fun d α => -SetEF3a.aTerm .b d α) [valCross] ∧
      LetterEq (q := 5) (fun d α => SetEF3a.aTerm .ab d α) [valNest] ∧
      LetterEq (q := 5) (fun d α => SetEF3a.aTerm .pa d α) [valNest] ∧
      LetterEq (q := 5) (fun d α => SetEF3a.aTerm .qb d α) [valNest] :=
  ⟨f3a_A, f3a_B, f3a_AB, f3a_PA, f3a_QB⟩

/-- **The letters of f3d with one-loop vertex blocks**, with their signs. -/
theorem f3d_oneLetters :
    LetterEq (q := 5) (fun d α => -SetEF3d.dTerm .a d α) [valCross] ∧
      LetterEq (q := 5) (fun d α => SetEF3d.dTerm .pa d α) [valNest] ∧
      LetterEq (q := 5) (fun d α => SetEF3d.dTerm .qa d α) [valNest] :=
  ⟨f3d_A, f3d_PA, f3d_QA⟩

end QED.ChainProof.SetECrossMaj

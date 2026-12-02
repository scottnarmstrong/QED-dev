/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamWordData
public import QED.ChainProof.SetDWardBoxIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The product rule in the same slots as the parametric words -/

public section

open Complex
open scoped Matrix.Norms.Operator
open QED.ChainProof.SetDNest
open QED.TwoLoop.Bridge (propDenom propDenom_ne_zero)

namespace QED.ChainProof.SetDWard

/-- A line matrix supplied by one term of the product rule. -/
@[expose] noncomputable def sdParamSlotMatrix (M ε : ℝ) (v k : Fin 4 → ℝ)
    (masked : Bool) (g : Fin 3) (mode : Option Bool) (j i : Fin 4) : SetDSpinMatrix :=
  ((propDenom M ε k)⁻¹ * (if i = j ∧ mode = some true then (propDenom M ε k)⁻¹ else 1)) •
    Matrix.of (fun r s => sdParamSlotNumerator M v masked g mode j i r s k)

private theorem sd_paramSlotMatrix_unchanged (M ε : ℝ) (v k : Fin 4 → ℝ)
    (masked : Bool) (g : Fin 3) (mode : Option Bool) (j i : Fin 4)
    (h : i ≠ j ∨ mode = none) :
    sdParamSlotMatrix M ε v k masked g mode j i =
      sdMaskedPropagator M ε (sdParamMask masked g i) k := by
  ext r s
  rcases h with hi | hm
  · cases hmask : sdParamMask masked g i <;>
      simp [sdParamSlotMatrix, sdParamSlotNumerator, sdMaskedPropagator, hi, hmask,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  · subst mode
    by_cases hi : i = j
    · subst i
      cases hmask : sdParamMask masked g j <;>
        simp [sdParamSlotMatrix, sdParamSlotNumerator, sdMaskedPropagator, hmask,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    · cases hmask : sdParamMask masked g i <;>
        simp [sdParamSlotMatrix, sdParamSlotNumerator, sdMaskedPropagator, hi, hmask,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

private theorem sd_paramSlot_at_deriv (M ε : ℝ) (hε : 0 < ε) (k v : Fin 4 → ℝ)
    (masked : Bool) (g : Fin 3) (j : Fin 4) :
    HasDerivAt (fun t : ℝ => sdMaskedPropagator M ε (sdParamMask masked g j) (k + t • v))
      (sdParamSlotMatrix M ε v k masked g (some false) j j +
        sdParamSlotMatrix M ε v k masked g (some true) j j) 0 := by
  cases hmask : sdParamMask masked g j
  · have h : HasDerivAt (fun t : ℝ => sdMaskedPropagator M ε false (k + t • v))
        (sdPropDerivative M ε k v) 0 := by
      have hF (p : Fin 4 → ℝ) :
          sdMaskedPropagator M ε false p = QED.OneLoop.electronPropagator M ε p := rfl
      simpa only [hF, zero_smul, add_zero] using sd_hasDerivAt_propagator M ε hε k v 0
    refine h.congr_deriv ?_
    ext r s
    simp [sdPropDerivative, sdParamSlotMatrix, sdParamSlotNumerator, hmask, pow_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.sub_apply, sub_eq_add_neg]
    ring
  · have h := (sd_hasDerivAt_denom M ε k v 0).inv (propDenom_ne_zero hε.ne' (k + (0 : ℝ) • v))
    change HasDerivAt (fun t : ℝ => (propDenom M ε (k + t • v))⁻¹ • (1 : SetDSpinMatrix)) _ _
    refine (h.smul_const (1 : SetDSpinMatrix)).congr_deriv ?_
    ext r s
    simp [sdParamSlotMatrix, sdParamSlotNumerator, hmask, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, div_eq_mul_inv, pow_two]
    ring

private theorem sd_paramSlotTrace_update_add (H S : Fin 4 → SetDSpinMatrix)
    (j : Fin 4) (V W : SetDSpinMatrix) :
    sdSlotTrace H (Function.update S j (V + W)) =
      sdSlotTrace H (Function.update S j V) + sdSlotTrace H (Function.update S j W) := by
  fin_cases j <;>
    simp [sdSlotTrace, Function.update, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

private theorem sd_paramSlotTrace_update_zero (H S : Fin 4 → SetDSpinMatrix) (j : Fin 4) :
    sdSlotTrace H (Function.update S j 0) = 0 := by
  fin_cases j <;> simp [sdSlotTrace, Function.update]

/-- At fixed gamma matrices the Ward derivative is the sum of two terms per changing slot. -/
theorem sd_maskedWord_deriv_eq_paramSlots (M ε : ℝ) (hε : 0 < ε) (L a b q v : Fin 4 → ℝ)
    (masked : Bool) (g : Fin 3) (H : Fin 4 → SetDSpinMatrix) :
    deriv (fun t : ℝ => sdMaskedWord M ε H (sdParamMask masked g) g L a b (q + t • v)) 0 =
      ∑ j : Fin 4, if (sdSlots g j).2 then
        sdSlotTrace H (fun i => sdParamSlotMatrix M ε v (sdSlotMomentum g L a b q i)
          masked g (some false) j i) +
        sdSlotTrace H (fun i => sdParamSlotMatrix M ε v (sdSlotMomentum g L a b q i)
          masked g (some true) j i)
      else 0 := by
  let k := sdSlotMomentum g L a b q
  let S (t : ℝ) (i : Fin 4) := sdMaskedPropagator M ε (sdParamMask masked g i)
    (sdSlotMomentum g L a b (q + t • v) i)
  let V (bump : Bool) (j i : Fin 4) := sdParamSlotMatrix M ε v (k i) masked g (some bump) j i
  let S' (i : Fin 4) := if (sdSlots g i).2 then V false i i + V true i i else 0
  have hd (i : Fin 4) : HasDerivAt (fun t => S t i) (S' i) 0 := by
    by_cases hi : (sdSlots g i).2
    · have he (t : ℝ) : sdSlotMomentum g L a b (q + t • v) i = k i + t • v := by
        simp [k, sdSlotMomentum, hi, add_assoc]
      simpa only [S, S', V, he, hi, ite_true] using
        sd_paramSlot_at_deriv M ε hε (k i) v masked g i
    · have he : (fun t => S t i) =
          fun _ => sdMaskedPropagator M ε (sdParamMask masked g i) (k i) := by
        funext t
        simp [S, k, sdSlotMomentum, hi]
      rw [he, show S' i = 0 by simp [S', hi]]
      exact hasDerivAt_const _ _
  change deriv (fun t : ℝ => sdSlotTrace H (S t)) 0 = _
  rw [(sd_hasDerivAt_slotTrace H S S' 0 hd).deriv]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hS (i : Fin 4) : S 0 i = sdMaskedPropagator M ε (sdParamMask masked g i) (k i) := by
    simp only [S, k, zero_smul, add_zero]
  have hV (bump : Bool) : Function.update (S 0) j (V bump j j) = V bump j := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self]
    · rw [Function.update_of_ne hi, hS]
      exact (sd_paramSlotMatrix_unchanged M ε v (k i) masked g (some bump) j i (Or.inl hi)).symm
  by_cases hj : (sdSlots g j).2
  · simp only [S', hj, ite_true, sd_paramSlotTrace_update_add, hV]
    rfl
  · simp only [S', hj, Bool.false_eq_true, ite_false, sd_paramSlotTrace_update_zero]

/-- The current term of the remainder has no differentiated propagator. -/
theorem sd_maskedWord_eq_paramCurrent (M ε : ℝ) (L a b q v : Fin 4 → ℝ)
    (masked : Bool) (g : Fin 3) (H : Fin 4 → SetDSpinMatrix) (j : Fin 4) :
    sdMaskedWord M ε H (sdParamMask masked g) g L a b q =
      sdSlotTrace H (fun i => sdParamSlotMatrix M ε v (sdSlotMomentum g L a b q i)
        masked g none j i) := by
  unfold sdMaskedWord
  congr 1
  funext i
  exact (sd_paramSlotMatrix_unchanged M ε v _ masked g none j i (Or.inr rfl)).symm

end QED.ChainProof.SetDWard

end

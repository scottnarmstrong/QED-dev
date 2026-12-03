/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDModelMerged
public import QED.DimReg.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reality of the merged density at dimension four

The dimensions and powers at the physical point are integers, and the
coefficient list is integral. Taking real-coordinate derivatives preserves
the real subspace, including at the totalized derivative values.
-/

public section

open Complex MeasureTheory
open QED.Algebra.IBPCert
open QED.DimReg (posOrthant)
open QED.ThreeLoopD.SetDLift (sdMergedNumerator sdParent)

namespace QED.ChainProof.SetDModel

private theorem polyEval_ofReal (d : ℝ) (P : Poly) :
    Poly.eval (d : ℂ) P = (Poly.eval d P : ℝ) := by
  induction P with
  | nil => simp
  | cons p P ih => rw [Poly.eval_cons, Poly.eval_cons, ih]; push_cast; rfl

private theorem linCombEval_ofReal (J : List ℤ → ℝ) (d : ℝ) (C : LinComb) :
    LinComb.eval (fun e => (J e : ℂ)) (d : ℂ) C = (LinComb.eval J d C : ℝ) := by
  induction C with
  | nil => simp
  | cons t C ih =>
    rw [LinComb.eval_cons, LinComb.eval_cons, ih, polyEval_ofReal]
    push_cast
    rfl

private theorem schwingerKernel_im_zero (z : Fin 9 → ℝ) :
    (sdModelSchwingerKernel 4 z).im = 0 := by
  let J (e : List ℤ) := ∏ i : Fin 9, z i ^ (e.getD i.val 0).toNat
  have he (e) : (∏ i : Fin 9, (z i : ℂ) ^ (e.getD i.val 0).toNat) = (J e : ℂ) := by
    simp only [J, ofReal_prod, ofReal_pow]
  simp only [sdModelSchwingerKernel, he, ← ofReal_zero, linCombEval_ofReal]
  rw [show -(4 / 2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, cpow_neg, cpow_natCast]
  rw [← ofReal_pow, ← ofReal_inv, ← ofReal_neg, ← ofReal_div, ← ofReal_exp, ← ofReal_mul]
  exact ofReal_im _

private theorem negativePartial_im_zero {N : ℕ} (i : Fin N) (f : (Fin N → ℝ) → ℂ)
    (hf : ∀ z, (f z).im = 0) (z : Fin N → ℝ) : (sdModelNegativePartial i f z).im = 0 := by
  let F (t : ℝ) := f (Function.update z i t)
  change (-deriv F (z i)).im = 0
  by_cases hd : DifferentiableAt ℝ F (z i)
  · have h := imCLM.hasFDerivAt.comp_hasDerivAt (x := z i) hd.hasDerivAt
    have hF : (fun t => imCLM (F t)) = fun _ => (0 : ℝ) := funext fun _ => hf _
    change HasDerivAt (fun t => imCLM (F t)) (imCLM (deriv F (z i))) (z i) at h
    rw [hF] at h
    simp only [neg_im, neg_eq_zero]
    exact h.unique (hasDerivAt_const (z i) (0 : ℝ))
  · rw [deriv_zero_of_not_differentiableAt hd, neg_zero, zero_im]

private theorem schwingerDiff_im_zero (a : Fin 9 → ℕ) (f : (Fin 9 → ℝ) → ℂ)
    (hf : ∀ z, (f z).im = 0) (z : Fin 9 → ℝ) :
    (sdModelSchwingerDiff a f z).im = 0 := by
  unfold sdModelSchwingerDiff
  have hi (i : Fin 9) (n : ℕ) (g : (Fin 9 → ℝ) → ℂ) (hg : ∀ y, (g y).im = 0) :
      ∀ y, (((sdModelNegativePartial i)^[n] g) y).im = 0 := by
    induction n with
    | zero => exact hg
    | succ n ih =>
      rw [Function.iterate_succ']
      exact negativePartial_im_zero i _ ih
  induction List.finRange 9 generalizing z with
  | nil => exact hf z
  | cons i l ih => exact hi i _ _ ih z

private theorem parent_pos (i : Fin 8) : 0 < sdParent i.castSucc := by
  fin_cases i <;> decide +kernel

/-- At the physical endpoint the dimension-four merged density is real-valued. -/
theorem sdModel_mergedIntegrand_im_zero (x : Fin 8 → ℝ) : (sdMergedIntegrand 4 0 x).im = 0 := by
  let b (i : Fin 8) := (sdParent i.castSucc - 1).toNat
  have hb (i : Fin 8) : (b i : ℤ) + 1 = sdParent i.castSucc := by
    have hp := parent_pos i
    dsimp only [b]
    omega
  have hν (i : Fin 8) : (sdParent i.castSucc : ℂ) = (b i : ℂ) + 1 := by
    rw [← hb i, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hw (i : Fin 8) : ((x i : ℂ) ^ ((sdParent i.castSucc : ℂ) - 1) /
      Gamma (sdParent i.castSucc : ℂ)) =
      (x i ^ (b i) / ((b i).factorial : ℝ) : ℝ) := by
    rw [hν, add_sub_cancel_right, cpow_natCast, Gamma_nat_eq_factorial]
    push_cast
    rfl
  have hsum : ∀ l : List ((Fin 9 → ℕ) × Poly),
      ((l.map fun t => Poly.eval (4 : ℂ) t.2 *
        sdModelSchwingerDiff t.1 (sdModelSchwingerKernel 4) (Fin.snoc x 0)).sum).im = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [List.map_cons, List.sum_cons, add_im, ih]
      have h4 : Poly.eval (4 : ℂ) t.2 = (Poly.eval (4 : ℝ) t.2 : ℝ) := by
        simpa using polyEval_ofReal 4 t.2
      simp only [h4, mul_im, ofReal_im, ofReal_re, schwingerDiff_im_zero _ _
        schwingerKernel_im_zero, mul_zero, zero_mul, add_zero]
  simp only [sdMergedIntegrand, mul_zero, add_zero, hw, ← ofReal_prod, mul_im, ofReal_im,
    hsum, zero_mul]

/-- The orthant integral of the physical merged density is fixed by real projection. -/
theorem sdModel_mergedIntegral_im_zero :
    (∫ x in posOrthant 8, sdMergedIntegrand 4 0 x).im = 0 := by
  by_cases h : IntegrableOn (sdMergedIntegrand 4 0) (posOrthant 8)
  · have hh := integral_im h
    change (∫ x in posOrthant 8, (sdMergedIntegrand 4 0 x).im) = _ at hh
    change RCLike.im (∫ x in posOrthant 8, sdMergedIntegrand 4 0 x) = 0
    simpa only [sdModel_mergedIntegrand_im_zero, integral_zero] using hh.symm
  · rw [integral_undef h, zero_im]

end QED.ChainProof.SetDModel

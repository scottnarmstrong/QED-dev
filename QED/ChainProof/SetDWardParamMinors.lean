/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDWardParamRows
public import QED.ChainProof.SetDWardParamSchur
import QED.ChainProof.SetDWardParamShiftBound
import Mathlib.Data.Fin.Tuple.Sort

/-! # The nonnegative momentum-transfer contribution of the set (d) graph -/

public section

open Matrix
open QED.Integration.LoopParam
open QED.ChainProof.SetALinkV (det3)
open QED.ChainProof.SetDNest (sdSlots)

namespace QED.ChainProof.SetDWard

/-- Coefficients of the average external momentum. -/
@[expose] def sdParamMeanCoeff : Fin 9 → ℤ := ![0, 0, 0, 1, 1, 0, 0, 0, 0]

/-- Coefficients of half the transfer momentum. -/
@[expose] def sdParamDiffCoeff (g : Fin 3) : Fin 9 → ℤ :=
  Fin.addCases (motive := fun _ => _) ![0, 0, -2, 1, 1]
    (fun j => if (sdSlots g j).2 then 2 else 0)

private def sdWardMinor (a : Fin 9 → Fin 3 → ℤ) (b : Fin 9 → ℤ)
    (i j k l : Fin 9) : ℤ :=
  -(b i * det3 (a j) (a k) (a l)) + b j * det3 (a i) (a k) (a l) -
    b k * det3 (a i) (a j) (a l) + b l * det3 (a i) (a j) (a k)

private theorem sd_wardMinor_eq_det (a : Fin 9 → Fin 3 → ℤ) (b : Fin 9 → ℤ)
    (f : Fin 4 → Fin 9) :
    (Matrix.of (fun r : Fin 4 => Fin.snoc (a (f r)) (b (f r)))).det =
      sdWardMinor a b (f 0) (f 1) (f 2) (f 3) := by
  have hs (r : Fin 4) (j : Fin 3) : r.succAbove j =
      (![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] : Fin 4 → Fin 3 → Fin 4) r j := by
    fin_cases r <;> fin_cases j <;> decide +kernel
  rw [Matrix.det_succ_column _ (Fin.last 3)]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.snoc_last, Fin.succAbove_last, Fin.snoc_castSucc, sdWardMinor, det3, hs]
  norm_num [Fin.last]
  ring

private theorem sd_wardMinor_sorted (o : Bool) (g : Fin 3) (i j k l : Fin 9)
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    sdWardMinor (sdParamRows o g) sdParamMeanCoeff i j k l ^ 2 ≤
      sdWardMinor (sdParamRows o g) (sdParamDiffCoeff g) i j k l ^ 2 := by
  revert i j k l
  cases o <;> fin_cases g <;> decide +kernel

private theorem sd_wardMinor_det_le (o : Bool) (g : Fin 3) (f : Fin 4 → Fin 9) :
    (Matrix.of (fun r => Fin.snoc (sdParamRows o g (f r)) (sdParamMeanCoeff (f r)))).det ^ 2 ≤
      (Matrix.of (fun r =>
        Fin.snoc (sdParamRows o g (f r)) (sdParamDiffCoeff g (f r)))).det ^ 2 := by
  classical
  by_cases hf : Function.Injective f
  · let σ := Tuple.sort f
    let h := f ∘ σ
    have hh : StrictMono h := (Tuple.monotone_sort f).strictMono_of_injective
      (hf.comp σ.injective)
    have hperm (b : Fin 9 → ℤ) :
        (Matrix.of (fun r => Fin.snoc (sdParamRows o g (h r)) (b (h r)))).det ^ 2 =
          (Matrix.of (fun r => Fin.snoc (sdParamRows o g (f r)) (b (f r)))).det ^ 2 := by
      let M : Matrix (Fin 4) (Fin 4) ℤ :=
        Matrix.of (fun r => Fin.snoc (sdParamRows o g (f r)) (b (f r)))
      have hp := congrArg (· ^ (2 : ℕ))
        (Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _) M)
      have hsub : M.submatrix σ (Equiv.refl (Fin 4)) =
          Matrix.of (fun r => Fin.snoc (sdParamRows o g (h r)) (b (h r))) := by
        ext i j
        rfl
      simpa only [sq_abs, hsub, M] using hp
    rw [← hperm sdParamMeanCoeff, ← hperm (sdParamDiffCoeff g), sd_wardMinor_eq_det,
      sd_wardMinor_eq_det]
    exact sd_wardMinor_sorted o g _ _ _ _ (hh (by decide)) (hh (by decide)) (hh (by decide))
  · simp only [Function.Injective, not_forall] at hf
    obtain ⟨i, j, h, hij⟩ := hf
    have hzero (b : Fin 9 → ℤ) :
        (Matrix.of (fun r => Fin.snoc (sdParamRows o g (f r)) (b (f r)))).det = 0 := by
      apply Matrix.det_zero_of_row_eq hij
      exact congrArg (fun x => Fin.snoc (α := fun _ : Fin 4 => ℤ) (sdParamRows o g x) (b x)) h
    rw [hzero, hzero]

private theorem sd_wardMinor_real_cast (o : Bool) (g : Fin 3)
    (b : Fin 9 → ℤ) (f : Fin 3 ⊕ Fin 1 → Fin 9) :
    ((sdAugmentRows (sdParamAlpha o g) (fun i => (b i : ℝ))).submatrix f id).det =
      (((Matrix.of (fun r : Fin 4 => Fin.snoc (sdParamRows o g (f (finSumFinEquiv.symm r)))
        (b (f (finSumFinEquiv.symm r))))).det : ℤ) : ℝ) := by
  rw [Int.cast_det]
  rw [← Matrix.det_submatrix_equiv_self ((finSumFinEquiv (m := 3) (n := 1)).symm)]
  congr 1
  ext i j
  induction j using Fin.lastCases with
  | last => rfl
  | cast j =>
    simp [sdAugmentRows, sdParamAlpha, Fin.snoc_castSucc, finSumFinEquiv_symm_apply_castSucc]

/-- Every four-line minor certifies the sign needed for the spacelike transfer. -/
theorem sd_remainder_mean_le_diff (o : Bool) (g : Fin 3) (z : Fin 9 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hU : symanzikU (sdParamAlpha o g) z ≠ 0) :
    remainder (sdParamAlpha o g) z (fun i => (sdParamMeanCoeff i : ℝ)) ≤
      remainder (sdParamAlpha o g) z (fun i => (sdParamDiffCoeff g i : ℝ)) := by
  have hpos := lt_of_le_of_ne (sd_symanzikU_nonneg (sdParamAlpha o g) z hz) hU.symm
  refine sd_remainder_le_of_minor_sq _ _ _ z hz hpos fun f => ?_
  rw [sd_wardMinor_real_cast, sd_wardMinor_real_cast]
  rw [← Int.cast_pow, ← Int.cast_pow, Int.cast_le]
  exact sd_wardMinor_det_le o g (f ∘ (finSumFinEquiv (m := 3) (n := 1)).symm)

end QED.ChainProof.SetDWard

end

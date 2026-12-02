/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDPhotonLimPolyIdentities
public import QED.ChainProof.SetDPhotonLimRemainder
public import QED.Integration.SymanzikPositivityClasses

/-! # Coincident closed lines in the set (d) soft kernel -/

public section

open Matrix
open QED.Integration.LoopParam
open QED.Integration.TwoLoop (mergeWeights sum_mul_comp_eq minkowski_dot_eq minkowski_dot_self)
open QED.ChainProof.SetDNest (sdSlots sdWardRows)
open QED.TwoLoop.PauliZero (restMomentum)

namespace QED.ChainProof.SetDWard

/-- The soft affine row associated to each of the original nine parameters. -/
@[expose] def sdSoftClass (g : Fin 3) : Fin 9 → Fin 8 :=
  Fin.addCases (motive := fun _ => _) (fun i : Fin 5 => i.castLE (by decide))
    (fun j : Fin 4 => (sdSlots g j).1.natAdd 5)

/-- The grouped offsets along the external time axis. -/
@[expose] def sdSoftOffset (m : ℝ) (i : Fin 8) : Fin 4 → ℝ :=
  Fin.cons (m * sdSoftTime i) 0

/-- The mass assignment with the three photons massless. -/
@[expose] def sdSoftMass (m M : ℝ) : Fin 8 → ℝ := ![0, 0, 0, m, m, M, M, M]

theorem sd_softAlpha_class (o : Bool) (g : Fin 3) :
    sdParamAlpha o g = sdSoftAlpha o ∘ sdSoftClass g := by
  funext i k
  apply Int.cast_inj.mpr
  cases o <;> fin_cases g <;> fin_cases i <;> fin_cases k <;> rfl

theorem sd_softOffset_class (g : Fin 3) (m : ℝ) :
    sdParamOffsets g (restMomentum m) 0 = sdSoftOffset m ∘ sdSoftClass g := by
  funext i c
  induction c using Fin.cases with
  | zero =>
    fin_cases g <;> fin_cases i <;>
      simp [sdParamOffsets, sdSoftOffset, sdSoftClass, sdSoftTime, restMomentum,
        Fin.addCases, Fin.natAdd, sdSlots]
  | succ c =>
    have hrest : restMomentum m c.succ = 0 := by fin_cases c <;> rfl
    simp only [Function.comp_apply, sdSoftOffset, Fin.cons_succ, Pi.zero_apply]
    fin_cases i <;>
      simp [sdParamOffsets, Fin.addCases, hrest]

theorem sd_softMass_class (g : Fin 3) (m M : ℝ) :
    sdParamMasses 0 m M = sdSoftMass m M ∘ sdSoftClass g := by
  funext i
  fin_cases i <;> fin_cases g <;> rfl

theorem sd_symanzikMatrix_merge {n : ℕ} (c : Fin (n + 1) → Fin 8)
    (a : Fin 8 → Fin 3 → ℝ) (z : Fin (n + 1) → ℝ) :
    symanzikMatrix (a ∘ c) z = symanzikMatrix a (mergeWeights c z) := by
  ext s t
  simp only [symanzikMatrix, of_apply, Function.comp_apply, mul_assoc]
  exact sum_mul_comp_eq c z fun j => a j s * a j t

theorem sd_coefVec_merge {n : ℕ} (c : Fin (n + 1) → Fin 8)
    (a : Fin 8 → Fin 3 → ℝ) (q : Fin 8 → ℝ) (z : Fin (n + 1) → ℝ) :
    coefVec (a ∘ c) z (q ∘ c) = coefVec a (mergeWeights c z) q := by
  funext s
  simp only [coefVec, Function.comp_apply, mul_assoc]
  exact sum_mul_comp_eq c z fun j => a j s * q j

theorem sd_symanzikV_merge {n : ℕ} (c : Fin (n + 1) → Fin 8)
    (a : Fin 8 → Fin 3 → ℝ) (p : Fin 8 → Fin 4 → ℝ) (M : Fin 8 → ℝ)
    (z : Fin (n + 1) → ℝ) :
    symanzikV (a ∘ c) (p ∘ c) (M ∘ c) z = symanzikV a p M (mergeWeights c z) := by
  have hb : symanzikVector (a ∘ c) (p ∘ c) z = symanzikVector a p (mergeWeights c z) := by
    funext s μ
    simp only [symanzikVector, Function.comp_apply, mul_assoc]
    exact sum_mul_comp_eq c z fun j => a j s * p j μ
  rw [symanzikV, symanzikV, sd_symanzikMatrix_merge, hb]
  congr 1
  exact sum_mul_comp_eq c z (fun i => M i ^ 2 + Minkowski.dot (p i) (p i))

/-- Exact soft remainder in terms of the grouped massive weights and the
time column of the completed square. -/
theorem sd_softV_eq (o : Bool) (m M : ℝ) (z : Fin 8 → ℝ) :
    symanzikV (sdSoftAlpha o) (sdSoftOffset m) (sdSoftMass m M) z =
      M ^ 2 * (z 5 + z 6 + z 7) + m ^ 2 *
        ((coefVec (sdSoftAlpha o) z sdSoftTime) ⬝ᵥ
          (symanzikMatrix (sdSoftAlpha o) z)⁻¹ *ᵥ
            (coefVec (sdSoftAlpha o) z sdSoftTime)) := by
  let a := sdSoftAlpha o
  let B := coefVec a z sdSoftTime
  have hmass (i : Fin 8) :
      sdSoftMass m M i ^ 2 + Minkowski.dot (sdSoftOffset m i) (sdSoftOffset m i) =
        (![0, 0, 0, 0, 0, M ^ 2, M ^ 2, M ^ 2] : Fin 8 → ℝ) i := by
    rw [minkowski_dot_self]
    fin_cases i <;> simp [sdSoftMass, sdSoftOffset, sdSoftTime]
  have hB (s : Fin 3) : symanzikVector a (sdSoftOffset m) z s 0 = m * B s := by
    simp only [symanzikVector, sdSoftOffset, Fin.cons_zero, B, coefVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsp (s c : Fin 3) : symanzikVector a (sdSoftOffset m) z s c.succ = 0 := by
    simp only [symanzikVector, sdSoftOffset, Fin.cons_succ, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
  change symanzikV a (sdSoftOffset m) (sdSoftMass m M) z = _
  unfold symanzikV
  simp_rw [hmass]
  simp only [minkowski_dot_eq, hB, hsp, zero_mul, Finset.sum_const_zero, add_zero, mul_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add, a, B]
  congr 1
  · simp [Fin.sum_univ_succ]
    ring
  · simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring

/-- For (Mge m>0), the equal-mass second polynomial bounds the massless-photon
remainder from below after dividing by the Gram determinant. -/
theorem sd_softF_div_le_remainder (o : Bool) {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hU : 0 < symanzikU (sdSoftAlpha o) z) :
    m ^ 2 * (sdSoftEval (sdSoftFTerms o) z / symanzikU (sdSoftAlpha o) z) ≤
      symanzikV (sdSoftAlpha o) (sdSoftOffset m) (sdSoftMass m M) z := by
  rw [sd_softV_eq, ← sd_softF_eval]
  let U := symanzikU (sdSoftAlpha o) z
  let A := symanzikMatrix (sdSoftAlpha o) z
  let B := coefVec (sdSoftAlpha o) z sdSoftTime
  let C := z 5 + z 6 + z 7
  change m ^ 2 * ((U * C + B ⬝ᵥ A.adjugate *ᵥ B) / U) ≤ M ^ 2 * C + m ^ 2 * (B ⬝ᵥ A⁻¹ *ᵥ B)
  have he : B ⬝ᵥ A⁻¹ *ᵥ B = (B ⬝ᵥ A.adjugate *ᵥ B) / U := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul,
      smul_eq_mul, div_eq_inv_mul]
    rfl
  rw [he, add_div, mul_comm U C, mul_div_cancel_right₀ _ (show U ≠ 0 from hU.ne'), mul_add]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hM _)
      (show 0 ≤ C from add_nonneg (add_nonneg (hz 5) (hz 6)) (hz 7))) _

end QED.ChainProof.SetDWard

end

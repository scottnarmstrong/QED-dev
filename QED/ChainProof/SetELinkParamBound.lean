/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopParam
import Mathlib.Tactic.Linarith

/-!
# Uniform denominator bounds for the set (e) parametric kernels

After completing the square, the regulator keeps the complex denominator away from zero.
Bounds on the weighted least-squares remainders then compare its inverse with a positive
Feynman kernel using the original homogeneous line momenta.
-/

public section

open Complex Matrix
open QED.Integration.LoopParam
open QED.Integration.Feynman (simplexPoint simplexSet simplexPoint_mem_stdSimplex)

namespace QED.ChainProof.SetELink

variable {L m : ℕ}

private theorem setE_symanzik_quad (a : Fin (m + 1) → Fin L → ℝ)
    (z : Fin (m + 1) → ℝ) (u : Fin L → ℝ) :
    u ⬝ᵥ symanzikMatrix a z *ᵥ u = ∑ i, z i * (∑ s, a i s * u s) ^ 2 := by
  simp only [dotProduct, mulVec, symanzikMatrix, of_apply, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin L))
    (t := Finset.univ (α := Fin (m + 1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem setE_shiftedQuad_bound (a : Fin (m + 1) → Fin L → ℝ)
    {z : Fin (m + 1) → ℝ} (hz : ∀ i, 0 ≤ z i) (hs : ∑ i, z i = 1)
    (hdet : symanzikU a z ≠ 0) (p : Fin (m + 1) → ℝ) (u : Fin L → ℝ) :
    let A := symanzikMatrix a z
    let τ := A⁻¹ *ᵥ coefVec a z p
    ∑ i, z i * (∑ s, a i s * u s) ^ 2 ≤
      2 * ((u + τ) ⬝ᵥ A *ᵥ (u + τ)) + 2 * ∑ i, p i ^ 2 := by
  dsimp only
  let A := symanzikMatrix a z
  let τ := A⁻¹ *ᵥ coefVec a z p
  have hτ : τ ⬝ᵥ A *ᵥ τ ≤ ∑ i, p i ^ 2 := by
    have hmul : A *ᵥ τ = coefVec a z p := by
      rw [show τ = A⁻¹ *ᵥ coefVec a z p from rfl, mulVec_mulVec,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
    have hcross : ∑ i, z i * p i * (∑ s, a i s * τ s) = τ ⬝ᵥ coefVec a z p := by
      simp only [dotProduct, coefVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
    rw [← hmul] at hcross
    have hres : 0 ≤ ∑ i, z i * ((p i - ∑ s, a i s * τ s) ^ 2) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (sq_nonneg _)
    have hres' : (∑ i, z i * ((p i - ∑ s, a i s * τ s) ^ 2)) =
        (∑ i, z i * p i ^ 2) - 2 * (∑ i, z i * p i * (∑ s, a i s * τ s)) +
          (∑ i, z i * (∑ s, a i s * τ s) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hres', hcross, ← setE_symanzik_quad] at hres
    refine (show τ ⬝ᵥ A *ᵥ τ ≤ ∑ i, z i * p i ^ 2 by linarith).trans ?_
    have hzle (i : Fin (m + 1)) : z i ≤ 1 := by
      rw [← hs]
      exact Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i)
    exact Finset.sum_le_sum fun i _ => by nlinarith [hzle i, sq_nonneg (p i)]
  change _ ≤ 2 * ((u + τ) ⬝ᵥ A *ᵥ (u + τ)) + 2 * ∑ i, p i ^ 2
  rw [show A = symanzikMatrix a z from rfl, setE_symanzik_quad a z (u + τ)]
  have hτ' := hτ
  rw [show A = symanzikMatrix a z from rfl, setE_symanzik_quad] at hτ'
  calc
    _ ≤ 2 * (∑ i, z i * (∑ s, a i s * (u + τ) s) ^ 2) +
        2 * ∑ i, z i * (∑ s, a i s * τ s) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have h := mul_nonneg (hz i)
        (sq_nonneg ((∑ s, a i s * u s) + 2 * ∑ s, a i s * τ s))
      nlinarith
    _ ≤ _ := by linarith

private theorem setE_norm_inv_pow_le {n : ℕ} {u K ε δ : ℝ} {w : ℂ}
    (hu : 0 ≤ u) (hw : |w.re| ≤ K) (hwi : w.im ^ 2 = ε ^ 2)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδε : δ * (4 * (K + 1) ^ 2) ≤ ε ^ 2) :
    ‖(((u : ℂ) + w) ^ n)⁻¹‖ ≤ (Real.sqrt δ)⁻¹ ^ n * ((u + 1) ^ n)⁻¹ := by
  have h := norm_cpow_uniform_loopParam hu hw hwi hδ0 hδ hδε (Nat.cast_nonneg n)
  rw [← cpow_natCast, ← cpow_neg, show -((n : ℕ) : ℂ) = ((-(n : ℝ) : ℝ) : ℂ) by simp]
  rw [ofReal_neg]
  simpa only [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_neg (by positivity : 0 ≤ u + 1),
    Real.rpow_natCast, inv_pow] using h

private theorem setE_compare_inv_powers {n : ℕ} {d u C : ℝ}
    (hd : 0 < d) (hu : 0 ≤ u) (h : d ≤ C * (u + 1)) :
    ((u + 1) ^ n)⁻¹ ≤ C ^ n * (d ^ n)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hd _)]
  calc
    _ = (d / (u + 1)) ^ n := by rw [div_pow, div_eq_mul_inv, mul_comm]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      exact (div_le_iff₀ (by positivity : 0 < u + 1)).mpr h

/-- At fixed spatial momentum the shifted real-energy denominator has a positive
Feynman majorant with constants independent of the simplex point. -/
theorem exists_setE_realDenom_bound (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (v : Fin L → Fin 3 → ℝ) :
    ∃ B > (0 : ℝ), ∀ (x : Fin m → ℝ), x ∈ simplexSet m →
      (symanzikMatrix a (simplexPoint x)).PosDef →
      ∀ t : Fin L → ℝ, ‖(paramDenomLoopParam a p M ε x t v ^ (m + 1))⁻¹‖ ≤
        B * ((∑ i, simplexPoint x i * (1 + (∑ s, a i s * t s) ^ 2)) ^ (m + 1))⁻¹ := by
  let K := ∑ i, (p i 0 ^ 2 + M i ^ 2 + ∑ c : Fin 3, (∑ s, a i s * v s c + p i c.succ) ^ 2)
  let C := 2 + 2 * ∑ i, p i 0 ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨δ, hδ0, hδ, hδε⟩ := QED.Integration.TwoLoop.exists_delta
    (by dsimp [K]; positivity : 0 ≤ K) hε
  refine ⟨(Real.sqrt δ)⁻¹ ^ (m + 1) * C ^ (m + 1), by positivity, ?_⟩
  intro x hx hA t
  let z := simplexPoint x
  let A := symanzikMatrix a z
  let τ := energyShift a p z
  let u := (t + τ) ⬝ᵥ A *ᵥ (t + τ)
  let w := shiftedConstLoopParam a p M ε x v
  obtain ⟨hz, hzs⟩ := simplexPoint_mem_stdSimplex hx
  have hdet : symanzikU a z ≠ 0 := hA.det_pos.ne'
  have hu : 0 ≤ u := quadratic_nonneg_loopParam hA _
  have hw : |(-w).re| ≤ K := by
    rw [neg_re, abs_neg]
    simpa [w, K, shiftedConstLoopParam] using abs_re_shifted_le_loopParam a p M hz hzs hdet v
  have hwi : (-w).im ^ 2 = ε ^ 2 := by
    simp [w, shiftedConst_im_loopParam]
  have hquad := setE_shiftedQuad_bound a hz hzs hdet (fun i => p i 0) t
  change _ ≤ 2 * u + _ at hquad
  have hden : 0 < ∑ i, z i * (1 + (∑ s, a i s * t s) ^ 2) := by
    have hzs' : ∑ i, z i = 1 := hzs
    rw [show (∑ i, z i * (1 + (∑ s, a i s * t s) ^ 2)) =
      1 + ∑ i, z i * (∑ s, a i s * t s) ^ 2 by simp only [mul_add, mul_one,
        Finset.sum_add_distrib, hzs']]
    exact add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (sq_nonneg _))
  have hcompare : ∑ i, z i * (1 + (∑ s, a i s * t s) ^ 2) ≤ C * (u + 1) := by
    have hzs' : ∑ i, z i = 1 := hzs
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hzs', C]
    have hnon : 0 ≤ ∑ i, p i 0 ^ 2 := by positivity
    nlinarith [mul_nonneg hu hnon]
  rw [paramDenom_eq_loopParam a p M hdet]
  change ‖((-((u : ℂ)) + w) ^ (m + 1))⁻¹‖ ≤ _
  rw [show -(u : ℂ) + w = -((u : ℂ) + -w) by ring, norm_inv, norm_pow,
    norm_neg, ← norm_pow, ← norm_inv]
  calc
    _ ≤ (Real.sqrt δ)⁻¹ ^ (m + 1) * ((u + 1) ^ (m + 1))⁻¹ :=
      setE_norm_inv_pow_le hu hw hwi hδ0 hδ hδε
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (setE_compare_inv_powers hden hu hcompare) (by positivity)

open QED.Integration.Spatial (quadForm)

/-- The rotated denominator is bounded by the positive Euclidean parameter kernel,
uniformly in both the simplex point and the original spatial momenta. -/
theorem exists_setE_rotatedDenom_bound (a : Fin (m + 1) → Fin L → ℝ)
    (p : Fin (m + 1) → Fin 4 → ℝ) (M : Fin (m + 1) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0 : ℝ), ∀ (x : Fin m → ℝ), x ∈ simplexSet m →
      (symanzikMatrix a (simplexPoint x)).PosDef →
      ∀ (v : Fin L → Fin 3 → ℝ) (t : Fin L → ℝ),
        ‖((((t ⬝ᵥ symanzikMatrix a (simplexPoint x) *ᵥ t : ℝ) : ℂ) +
          shiftedConstLoopParam a p M ε x v) ^ (m + 1))⁻¹‖ ≤
          B * ((∑ i, simplexPoint x i * (1 + (∑ s, a i s * t s) ^ 2 +
            ∑ c : Fin 3, (∑ s, a i s * v s c) ^ 2)) ^ (m + 1))⁻¹ := by
  let K := ∑ i, (M i ^ 2 + ∑ j, p i j ^ 2)
  let C := 2 + 2 * ∑ c : Fin 3, ∑ i, p i c.succ ^ 2
  obtain ⟨δ, hδ0, hδ, hδε⟩ := QED.Integration.TwoLoop.exists_delta
    (by dsimp [K]; positivity : 0 ≤ K) hε
  refine ⟨(Real.sqrt δ)⁻¹ ^ (m + 1) * C ^ (m + 1), by dsimp [C]; positivity, ?_⟩
  intro x hx hA v t
  let z := simplexPoint x
  let A := symanzikMatrix a z
  let V := symanzikV a p M z
  let σ := spatialShift a p z
  let u := t ⬝ᵥ A *ᵥ t + quadForm A (v + σ)
  let w : ℂ := (V : ℂ) - (ε : ℂ) * I
  obtain ⟨hz, hzs⟩ := simplexPoint_mem_stdSimplex hx
  have hdet : symanzikU a z ≠ 0 := hA.det_pos.ne'
  have hquad₀ : 0 ≤ t ⬝ᵥ A *ᵥ t := quadratic_nonneg_loopParam hA _
  have hquad₁ : 0 ≤ quadForm A (v + σ) := by
    rw [QED.Integration.LoopWick.quadForm_eq_columns_loopWick]
    exact Finset.sum_nonneg fun c _ => quadratic_nonneg_loopParam hA _
  have hu : 0 ≤ u := add_nonneg hquad₀ hquad₁
  have hw : |w.re| ≤ K := by simpa [w, K, V] using abs_symanzikV_le a p M hz hzs hdet
  have hwi : w.im ^ 2 = ε ^ 2 := by simp [w]
  have hcomp : ∑ i, z i * (∑ c : Fin 3, (∑ s, a i s * v s c) ^ 2) ≤
      2 * quadForm A (v + σ) + 2 * ∑ c : Fin 3, ∑ i, p i c.succ ^ 2 := by
    simp only [Finset.mul_sum, QED.Integration.LoopWick.quadForm_eq_columns_loopWick]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    have hv : (fun r => (v + σ) r c) =
        (fun r => v r c) + A⁻¹ *ᵥ coefVec a z (fun i => p i c.succ) := rfl
    simpa only [hv, Finset.mul_sum, A, z] using
      setE_shiftedQuad_bound a hz hzs hdet (fun i => p i c.succ) (fun s => v s c)
  let d := ∑ i, z i * (1 + (∑ s, a i s * t s) ^ 2 +
    ∑ c : Fin 3, (∑ s, a i s * v s c) ^ 2)
  have hd : d = 1 + t ⬝ᵥ A *ᵥ t + ∑ i, z i * (∑ c : Fin 3, (∑ s, a i s * v s c) ^ 2) := by
    have hzs' : ∑ i, z i = 1 := hzs
    rw [show t ⬝ᵥ A *ᵥ t = _ from setE_symanzik_quad a z t]
    simp only [d, mul_add, mul_one, Finset.sum_add_distrib, hzs']
  have hdpos : 0 < d := by
    rw [hd]
    exact add_pos_of_pos_of_nonneg (by linarith)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (by positivity))
  have hcompare : d ≤ C * (u + 1) := by
    rw [hd]
    dsimp only [C, u]
    have hnon : 0 ≤ ∑ c : Fin 3, ∑ i, p i c.succ ^ 2 := by positivity
    nlinarith [mul_nonneg hu hnon]
  have heq : (((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + shiftedConstLoopParam a p M ε x v) =
      (u : ℂ) + w := by
    simp only [shiftedConstLoopParam, u, w, V, σ, z, A, ofReal_add]
    ring
  change ‖(((((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + shiftedConstLoopParam a p M ε x v)) ^ (m + 1))⁻¹‖ ≤ _
  rw [heq]
  calc
    _ ≤ (Real.sqrt δ)⁻¹ ^ (m + 1) * ((u + 1) ^ (m + 1))⁻¹ :=
      setE_norm_inv_pow_le hu hw hwi hδ0 hδ hδε
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (setE_compare_inv_powers hdpos hu hcompare) (by positivity)

end QED.ChainProof.SetELink

end

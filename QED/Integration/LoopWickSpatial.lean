/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickEnergy
public import QED.Integration.SpatialIntegralSix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Equiv.Fin.Basic

/-! Quadratic integrals over the spatial components of finitely many loops. -/

public section

open Complex MeasureTheory Matrix Set
open scoped Real

namespace QED.Integration.LoopWick

open QED.Integration.Spatial (quadForm)

/-- The coordinate currying equivalence preserves product Lebesgue measure. -/
theorem measurePreserving_loopWick_curry (L K : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin L) (Fin K) ℝ) volume volume := by
  let e := MeasurableEquiv.curry (Fin L) (Fin K) ℝ
  have h : MeasurePreserving e.symm volume volume := by
    refine ⟨e.symm.measurable, ?_⟩
    apply Eq.symm
    rw [volume_pi]
    apply Measure.pi_eq
    intro S _
    rw [e.symm.map_apply]
    have he : e.symm ⁻¹' (univ.pi S) = univ.pi (fun i => univ.pi fun j => S (i, j)) := by
      ext x
      simp only [mem_preimage, mem_pi, mem_univ, true_implies]
      exact Prod.forall
    rw [he, volume_pi_pi, Fintype.prod_prod_type]
    simp only [volume_pi_pi]
  exact h.symm e.symm

/-- The repeated block diagonal matrix acts on each column independently. -/
theorem blockDiagonal_mulVec_apply_loopWick {L K : ℕ}
    (A : Matrix (Fin L) (Fin L) ℝ) (x : Fin L × Fin K → ℝ) (r : Fin L) (c : Fin K) :
    (blockDiagonal (fun _ : Fin K => A) *ᵥ x) (r, c) =
      (A *ᵥ (fun s => x (s, c))) r := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

/-- The block quadratic form is the sum of the column quadratic forms. -/
theorem dotProduct_blockDiagonal_loopWick {L K : ℕ}
    (A : Matrix (Fin L) (Fin L) ℝ) (x : Fin L × Fin K → ℝ) :
    x ⬝ᵥ blockDiagonal (fun _ : Fin K => A) *ᵥ x =
      ∑ c : Fin K, (fun r => x (r, c)) ⬝ᵥ A *ᵥ (fun r => x (r, c)) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  rw [blockDiagonal_mulVec_apply_loopWick]

/-- A repeated block diagonal matrix with positive definite blocks is positive definite. -/
theorem posDef_blockDiagonal_loopWick {L K : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) : (blockDiagonal fun _ : Fin K => A).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_blockDiagonal_iff.mpr fun _ => hA.isHermitian) fun x hx => ?_
  simp only [star_trivial, dotProduct_blockDiagonal_loopWick]
  have hnonneg (c : Fin K) : 0 ≤ (fun r => x (r, c)) ⬝ᵥ A *ᵥ (fun r => x (r, c)) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (fun r => x (r, c))
  obtain ⟨⟨r, c⟩, h⟩ : ∃ i : Fin L × Fin K, x i ≠ 0 := by
    contrapose! hx
    exact funext hx
  have hn : (fun r => x (r, c)) ≠ 0 := fun he => h (congrFun he r)
  apply Finset.sum_pos' (fun c _ => hnonneg c)
  exact ⟨c, Finset.mem_univ c, by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hn⟩

private theorem loopWick_repeated_coordinates (L K : ℕ) (A : Matrix (Fin L) (Fin L) ℝ)
    (hA : A.PosDef) :
    ∃ (B : Matrix (Fin (K * L)) (Fin (K * L)) ℝ)
      (e : (Fin (K * L) → ℝ) ≃ᵐ (Fin L → Fin K → ℝ)),
      B.PosDef ∧ B.det = A.det ^ K ∧ MeasurePreserving e volume volume ∧
        ∀ x : Fin (K * L) → ℝ, x ⬝ᵥ B *ᵥ x =
          ∑ c : Fin K, (fun r => e x r c) ⬝ᵥ A *ᵥ (fun r => e x r c) := by
  let C := blockDiagonal (fun _ : Fin K => A)
  let p : Fin (K * L) ≃ Fin L × Fin K := (finCongr (Nat.mul_comm K L)).trans finProdFinEquiv.symm
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin L × Fin K => ℝ) p
  let e := f.trans (MeasurableEquiv.curry (Fin L) (Fin K) ℝ)
  let B := C.submatrix p p
  refine ⟨B, e, (posDef_blockDiagonal_loopWick hA).submatrix p.injective, ?_, ?_, ?_⟩
  · dsimp only [B, C]
    rw [det_submatrix_equiv_self, det_blockDiagonal]
    simp
  · exact (measurePreserving_loopWick_curry L K).comp (volume_measurePreserving_piCongrLeft _ p)
  · intro x
    have hx : x ⬝ᵥ B *ᵥ x = f x ⬝ᵥ C *ᵥ f x := by
      simp only [dotProduct, mulVec, B, submatrix_apply]
      refine Fintype.sum_equiv p _ _ fun i => ?_
      congr 1
      · exact (MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ => ℝ) x i).symm
      · refine Fintype.sum_equiv p _ _ fun j => ?_
        exact congrArg (C (p i) (p j) * ·)
          (MeasurableEquiv.piCongrLeft_apply_apply p (β := fun _ => ℝ) x j).symm
    rw [hx]
    dsimp only [C]
    rw [dotProduct_blockDiagonal_loopWick]
    simp [e]

/-- The spatial quadratic form is the sum of its three column forms. -/
theorem quadForm_eq_columns_loopWick {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (v : Fin L → Fin 3 → ℝ) :
    quadForm A v = ∑ c : Fin 3, (fun r => v r c) ⬝ᵥ A *ᵥ (fun r => v r c) := by
  simp only [QED.Integration.Spatial.quadForm_eq_sum, dotProduct, mulVec, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => by ring

/-- P1.3 spatial integral at L loops, complex exponent. -/
theorem integral_quadForm_add_cpow {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ} (hA : A.PosDef)
    {w : ℂ} (hw : w ∈ slitPlane) {s : ℂ} (hs : 3 * (L : ℝ) / 2 < s.re) :
    ∫ v : Fin L → Fin 3 → ℝ, (((quadForm A v : ℝ) : ℂ) + w) ^ (-s) =
      (π : ℂ) ^ (3 * (L : ℂ) / 2) * (Gamma (s - 3 * L / 2) / Gamma s) *
        ((Real.sqrt A.det ^ 3 : ℝ) : ℂ)⁻¹ * w ^ (3 * (L : ℂ) / 2 - s) := by
  obtain ⟨B, e, hB, hdet, he, hquad⟩ := loopWick_repeated_coordinates L 3 A hA
  rw [← he.integral_comp' (fun v => (((quadForm A v : ℝ) : ℂ) + w) ^ (-s))]
  simp only [quadForm_eq_columns_loopWick, ← hquad]
  have hs' : ((3 * L : ℕ) : ℝ) / 2 < s.re := by simpa using hs
  have hroot : Real.sqrt (A.det ^ 3) = Real.sqrt A.det ^ 3 := by
    calc
      _ = A.det * Real.sqrt A.det := by
        rw [pow_succ, Real.sqrt_mul (by positivity), Real.sqrt_sq hA.det_pos.le]
      _ = _ := by rw [pow_succ, Real.sq_sqrt hA.det_pos.le]
  rw [integral_dotProduct_mulVec_add_cpow_loopWick hB hw hs', hdet, hroot]
  push_cast
  ring

/-- Absolute convergence of the spatial integral with complex exponent. -/
theorem integrable_quadForm_add_cpow_loopWick {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w ∈ slitPlane) {s : ℂ} (hs : 3 * (L : ℝ) / 2 < s.re) :
    Integrable (fun v : Fin L → Fin 3 → ℝ => (((quadForm A v : ℝ) : ℂ) + w) ^ (-s)) := by
  obtain ⟨B, e, hB, _, he, hquad⟩ := loopWick_repeated_coordinates L 3 A hA
  rw [← he.integrable_comp_emb e.measurableEmbedding]
  change Integrable (fun x => (((quadForm A (e x) : ℝ) : ℂ) + w) ^ (-s))
  simp only [quadForm_eq_columns_loopWick, ← hquad]
  exact integrable_dotProduct_mulVec_add_cpow_loopWick hB hw (by simpa using hs)

end QED.Integration.LoopWick

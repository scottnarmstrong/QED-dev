/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerLoop

/-!
# Group IV(d): the similarity of a cyclic permutation of the axes

* `turnV`: the matrix with `V γ_μ = γ_(μ + 1) V` for the four Euclidean gamma matrices, the index
  taken modulo `4`; `turnW` is its inverse;
* `exists_turn`: the similarity for a permutation by `n` places;
* `conj_mul`, `conj_trace`, `conj_slashE`, `conj_numE`: its effect on products, traces and the
  numerators of the propagators.
-/

public section

open Complex Matrix
open QED.TotalProof.Lbl (gammaE slashE numE)

namespace QED.FourLoop.InnerLight

/-! ### The similarity -/

/-- The matrix which moves the index of the Euclidean gamma matrices by one place. -/
@[expose] def turnV : Spin := !![0, 0, I, I; 0, 0, I, -I; 1, -1, 0, 0; 1, 1, 0, 0]

/-- The inverse of `turnV`. -/
@[expose] noncomputable def turnW : Spin :=
  !![0, 0, 1 / 2, 1 / 2; 0, 0, -(1 / 2), 1 / 2; -(I / 2), -(I / 2), 0, 0; -(I / 2), I / 2, 0, 0]

theorem turnV_mul_turnW : turnV * turnW = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnV, turnW, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp

theorem turnV_gammaE (μ : Fin 4) : turnV * gammaE μ = gammaE (μ + 1) * turnV := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [turnV, gammaE, QED.Dirac.gamma, Matrix.mul_apply, Fin.sum_univ_four]

/-- A cyclic permutation of the axes is a similarity of the gamma matrices. -/
theorem exists_turn (n : Fin 4) : ∃ V W : Spin, V * W = 1 ∧ W * V = 1 ∧
    ∀ μ, V * gammaE μ * W = gammaE (μ + n) := by
  have h (m : ℕ) : ∃ V W : Spin, V * W = 1 ∧ W * V = 1 ∧
      ∀ μ, V * gammaE μ * W = gammaE (μ + m • (1 : Fin 4)) := by
    induction m with
    | zero => exact ⟨1, 1, by simp, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨V, W, h1, h2, h3⟩ := ih
      have hs := turnV_mul_turnW
      have hs' : turnW * turnV = 1 := mul_eq_one_comm.mp hs
      refine ⟨turnV * V, W * turnW, ?_, ?_, fun μ => ?_⟩
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h1, Matrix.one_mul, hs]
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc turnW, hs', Matrix.one_mul, h2]
      · calc turnV * V * gammaE μ * (W * turnW)
            = turnV * (V * gammaE μ * W) * turnW := by simp only [Matrix.mul_assoc]
          _ = _ := by
            rw [h3, turnV_gammaE, Matrix.mul_assoc, hs, Matrix.mul_one, succ_nsmul, add_assoc]
  have hn : n.val • (1 : Fin 4) = n := by fin_cases n <;> rfl
  simpa only [hn] using h n.val

variable {V W : Spin}

/-- A similarity of a product. -/
theorem conj_mul (h : W * V = 1) (A B : Spin) :
    V * (A * B) * W = V * A * W * (V * B * W) := by
  calc V * (A * B) * W = V * A * 1 * B * W := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← h]; simp only [Matrix.mul_assoc]

/-- A similarity does not change the trace. -/
theorem conj_trace (h : W * V = 1) (A : Spin) : trace (V * A * W) = trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The similarity of a slashed vector with permuted components. -/
theorem conj_slashE {n : Fin 4} (h : ∀ μ, V * gammaE μ * W = gammaE (μ + n))
    (v : Fin 4 → ℂ) : V * slashE (fun μ => v (μ + n)) * W = slashE v := by
  simp only [slashE, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]
  exact Equiv.sum_comp (Equiv.addRight n) fun μ => v μ • gammaE μ

/-- The similarity of a numerator with permuted components. -/
theorem conj_numE (h1 : V * W = 1) {n : Fin 4}
    (h : ∀ μ, V * gammaE μ * W = gammaE (μ + n)) (M : ℝ) (v : Fin 4 → ℂ) :
    V * numE M (fun μ => v (μ + n)) * W = numE M v := by
  rw [numE, Matrix.mul_sub, Matrix.sub_mul, conj_slashE h, numE, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, h1]

end QED.FourLoop.InnerLight

end

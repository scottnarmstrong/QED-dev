/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussForm
public import QED.DimReg.InsSmooth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The Gaussian function of a quadratic form is smooth

* `GaussForm.dom`: the open set of the parameters `y` where the determinant of the block of the
  loop momenta is positive;
* `GaussForm.smooth_gauss`: `gauss` is smooth there;
* `GaussForm.Lines.mem_dom`: under the conditions `Lines`, all points of the open orthant of the
  lines belong to it.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop

namespace QED.DimReg

/-- The determinant of a matrix with smooth entries. -/
theorem contDiff_matrix_det {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype n]
    [DecidableEq n] {A : E → Matrix n n ℝ} (h : ∀ i j, ContDiff ℝ ⊤ fun y => A y i j) :
    ContDiff ℝ ⊤ fun y => (A y).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

namespace GaussForm

variable {L K N : ℕ} (E : GaussForm L K) {g : Fin N ↪ Fin K} {d s : ℝ}

/-- **The domain**: the block of the loop momenta has a positive determinant. -/
def dom : Set (Fin K → ℝ) := {y | 0 < (loopBlock (E.Q y)).det}

theorem contDiff_Q (i j : Fin (L + 1)) : ContDiff ℝ ⊤ fun y => E.Q y i j := by
  simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ContDiff.sum fun h _ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) h).contDiff.mul contDiff_const

theorem contDiff_det_Q : ContDiff ℝ ⊤ fun y => (loopBlock (E.Q y)).det :=
  contDiff_matrix_det fun i j => E.contDiff_Q i.castSucc j.castSucc

theorem isOpen_dom : IsOpen E.dom := isOpen_lt continuous_const E.contDiff_det_Q.continuous

theorem contDiffOn_schur : ContDiffOn ℝ ⊤ (fun y => schur (E.Q y)) E.dom := by
  have h (i j : Fin L) : ContDiff ℝ ⊤ fun y => (loopBlock (E.Q y)).adjugate i j := by
    simp only [Matrix.adjugate_apply]
    refine contDiff_matrix_det fun a b => ?_
    by_cases ha : a = j
    · subst ha
      simpa using contDiff_const
    · simpa [Matrix.updateRow_ne ha, loopBlock] using E.contDiff_Q a.castSucc b.castSucc
  simp only [schur, dotProduct, Matrix.mulVec, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  refine (E.contDiff_Q _ _).contDiffOn.sub (ContDiffOn.sum fun i _ =>
    (E.contDiff_Q _ _).contDiffOn.mul (ContDiffOn.sum fun j _ => ?_))
  exact ((E.contDiff_det_Q.contDiffOn.inv fun y hy => ne_of_gt hy).mul
    (h i j).contDiffOn).mul (E.contDiff_Q _ _).contDiffOn

/-- **`gauss` is smooth** where the determinant is positive. -/
theorem smooth_gauss (d s : ℝ) : Smooth E.dom fun y => (E.gauss d s y : ℂ) := by
  refine ⟨E.isOpen_dom, Complex.ofRealCLM.contDiff.comp_contDiffOn ?_⟩
  refine ContDiffOn.mul (fun y hy => ((E.contDiff_det_Q.contDiffAt).rpow_const_of_ne
    (ne_of_gt hy)).contDiffWithinAt) (ContDiffOn.exp (ContDiffOn.sub ?_
      (contDiffOn_const.mul E.contDiffOn_schur)))
  exact (ContDiff.sum fun h _ => (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin K => ℝ) h).contDiff.mul contDiff_const).neg.contDiffOn

variable {E}

/-- At the points of the lines the form is a sum of squares. -/
theorem Q_extend (g : Fin N ↪ Fin K) (x : Fin N → ℝ) :
    E.Q (mellinZeroExtend g x) = ∑ i, x i • E.B (g i) := by
  classical
  rw [Q, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g)) (fun b _ hb => by
    rw [mellinZeroExtend_off _ _ (by simpa using hb), zero_smul]), Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [mellinZeroExtend_apply]

/-- **The determinant is positive** on the open orthant of the lines. -/
theorem Lines.mem_dom (h : E.Lines g s) {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) :
    mellinZeroExtend g x ∈ E.dom := by
  choose u hu using fun i => (h.line i).imp fun _ => And.left
  obtain ⟨x₀, -, h0⟩ := h.det
  have hq (x : Fin N → ℝ) (v : Fin L → ℝ) :
      (loopBlock (E.Q (mellinZeroExtend g x))).mulVec v =
        ∑ i, (x i * ((fun a : Fin L => u i a.castSucc) ⬝ᵥ v)) • fun a : Fin L =>
          u i a.castSucc := by
    funext a
    simp only [Q_extend, hu, loopBlock, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Finset.sum_apply,
      Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  have hs : (loopBlock (E.Q (mellinZeroExtend g x))).IsSymm := by
    ext a b
    simp only [Q_extend, loopBlock, Matrix.transpose_apply, Matrix.submatrix_apply,
      Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [(h.symm (g i)).apply]
  have hp : (loopBlock (E.Q (mellinZeroExtend g x))).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2
      ⟨(conjTranspose_eq_transpose_of_trivial _).trans hs, fun {v} hv => ?_⟩
    have h1 : star v ⬝ᵥ (loopBlock (E.Q (mellinZeroExtend g x))).mulVec v =
        ∑ i, x i * ((fun a : Fin L => u i a.castSucc) ⬝ᵥ v) ^ 2 := by
      rw [hq, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_smul, star_trivial, dotProduct_comm v, smul_eq_mul]
      ring
    rw [h1]
    have h2 : ∀ i ∈ Finset.univ, 0 ≤ x i * ((fun a : Fin L => u i a.castSucc) ⬝ᵥ v) ^ 2 :=
      fun i _ => mul_nonneg (hx i).le (sq_nonneg _)
    refine (Finset.sum_nonneg h2).lt_of_ne fun h3 => hv ?_
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h3.symm
    have h5 : (loopBlock (E.Q (mellinZeroExtend g x₀))).mulVec v = 0 := by
      rw [hq]
      refine Finset.sum_eq_zero fun i hi => ?_
      have := (mul_eq_zero.1 (h4 i hi)).resolve_left (hx i).ne'
      rw [pow_eq_zero_iff two_ne_zero] at this
      rw [this, mul_zero, zero_smul]
    exact Matrix.eq_zero_of_mulVec_eq_zero h0 h5
  exact hp.det_pos

end GaussForm

end QED.DimReg

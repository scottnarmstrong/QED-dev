/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GramForm
public import QED.DimReg.GaussSmooth
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Gaussian function with several external momenta is smooth

* `GramForm.dom`: the open set of the parameters `y` where the determinant of the block of the
  loop momenta is positive;
* `GramForm.smooth_gauss`: `gauss` is smooth there, for every matrix `G` of scalar products;
* `GramForm.Lines.posDef`, `GramForm.Lines.mem_dom`: under the conditions `Lines` the block of the
  loop momenta is positive definite at all points of the open orthant of the lines, so these points
  belong to the domain.
-/

@[expose] public section

open Matrix Set QED.DimReg.Sector QED.DimReg.DilVal QED.DimReg.F3cJet QED.DimReg.ThreeLoop

namespace QED.DimReg

namespace GramForm

variable {L X K N : ℕ} (E : GramForm L X K) {g : Fin N ↪ Fin K} {d : ℝ}

/-- **The domain**: the block of the loop momenta has a positive determinant. -/
def dom : Set (Fin K → ℝ) := {y | 0 < (E.Q y).toBlocks₁₁.det}

theorem contDiff_Q (i j : Fin L ⊕ Fin X) : ContDiff ℝ ⊤ fun y => E.Q y i j := by
  simp only [Q, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ContDiff.sum fun h _ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) h).contDiff.mul contDiff_const

theorem contDiff_det_Q : ContDiff ℝ ⊤ fun y => (E.Q y).toBlocks₁₁.det :=
  contDiff_matrix_det fun i j => E.contDiff_Q (.inl i) (.inl j)

theorem isOpen_dom : IsOpen E.dom := isOpen_lt continuous_const E.contDiff_det_Q.continuous

theorem contDiffOn_schurExt (a b : Fin X) :
    ContDiffOn ℝ ⊤ (fun y => schurExt (E.Q y) a b) E.dom := by
  have h (i j : Fin L) : ContDiff ℝ ⊤ fun y => (E.Q y).toBlocks₁₁.adjugate i j := by
    simp only [Matrix.adjugate_apply]
    refine contDiff_matrix_det fun a b => ?_
    by_cases ha : a = j
    · subst ha
      simpa using contDiff_const
    · simpa [Matrix.updateRow_ne ha, toBlocks₁₁] using E.contDiff_Q (.inl a) (.inl b)
  simp only [schurExt, Matrix.sub_apply, Matrix.mul_apply, Matrix.inv_def, Matrix.smul_apply,
    smul_eq_mul, Ring.inverse_eq_inv']
  refine (E.contDiff_Q (.inr a) (.inr b)).contDiffOn.sub (ContDiffOn.sum fun i _ =>
    (ContDiffOn.sum fun j _ => ?_).mul (E.contDiff_Q (.inl i) (.inr b)).contDiffOn)
  exact (E.contDiff_Q (.inr a) (.inl j)).contDiffOn.mul
    ((E.contDiff_det_Q.contDiffOn.inv fun y hy => ne_of_gt hy).mul (h j i).contDiffOn)

/-- **`gauss` is smooth** where the determinant is positive. -/
theorem smooth_gauss (d : ℝ) (G : Matrix (Fin X) (Fin X) ℝ) :
    Smooth E.dom fun y => (E.gauss d G y : ℂ) := by
  refine ⟨E.isOpen_dom, Complex.ofRealCLM.contDiff.comp_contDiffOn ?_⟩
  refine ContDiffOn.mul (fun y hy => ((E.contDiff_det_Q.contDiffAt).rpow_const_of_ne
    (ne_of_gt hy)).contDiffWithinAt) (ContDiffOn.exp (ContDiffOn.sub ?_ ?_))
  · exact (ContDiff.sum fun h _ => (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin K => ℝ) h).contDiff.mul contDiff_const).neg.contDiffOn
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      contDiffOn_const.mul (E.contDiffOn_schurExt b a)

variable {E}

/-- At the points of the lines the form is a sum of squares. -/
theorem Q_extend (g : Fin N ↪ Fin K) (x : Fin N → ℝ) :
    E.Q (mellinZeroExtend g x) = ∑ i, x i • E.B (g i) := by
  classical
  rw [Q, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g)) (fun b _ hb => by
    rw [mellinZeroExtend_off _ _ (by simpa using hb), zero_smul]), Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [mellinZeroExtend_apply]

/-- **The block of the loop momenta is positive definite** on the open orthant of the lines. -/
theorem Lines.posDef (h : E.Lines g) {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) :
    (E.Q (mellinZeroExtend g x)).toBlocks₁₁.PosDef := by
  choose u hu using fun i => (h.line i).imp fun _ => And.left
  obtain ⟨x₀, -, h0⟩ := h.det
  have hq (x : Fin N → ℝ) (v : Fin L → ℝ) :
      (E.Q (mellinZeroExtend g x)).toBlocks₁₁.mulVec v =
        ∑ i, (x i * ((fun a : Fin L => u i (.inl a)) ⬝ᵥ v)) • fun a : Fin L =>
          u i (.inl a) := by
    funext a
    simp only [Q_extend, hu, toBlocks₁₁, of_apply, Matrix.mulVec, dotProduct,
      Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Finset.sum_apply,
      Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  have hs : (E.Q (mellinZeroExtend g x)).toBlocks₁₁.IsSymm := by
    ext a b
    simp only [Q_extend, toBlocks₁₁, of_apply, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [(h.symm (g i)).apply]
  refine posDef_iff_dotProduct_mulVec.2
    ⟨(conjTranspose_eq_transpose_of_trivial _).trans hs, fun {v} hv => ?_⟩
  have h1 : star v ⬝ᵥ (E.Q (mellinZeroExtend g x)).toBlocks₁₁.mulVec v =
      ∑ i, x i * ((fun a : Fin L => u i (.inl a)) ⬝ᵥ v) ^ 2 := by
    rw [hq, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, star_trivial, dotProduct_comm v, smul_eq_mul]
    ring
  rw [h1]
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ x i * ((fun a : Fin L => u i (.inl a)) ⬝ᵥ v) ^ 2 :=
    fun i _ => mul_nonneg (hx i).le (sq_nonneg _)
  refine (Finset.sum_nonneg h2).lt_of_ne fun h3 => hv ?_
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h3.symm
  have h5 : (E.Q (mellinZeroExtend g x₀)).toBlocks₁₁.mulVec v = 0 := by
    rw [hq]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := (mul_eq_zero.1 (h4 i hi)).resolve_left (hx i).ne'
    rw [pow_eq_zero_iff two_ne_zero] at this
    rw [this, mul_zero, zero_smul]
  exact Matrix.eq_zero_of_mulVec_eq_zero h0 h5

/-- **The determinant is positive** on the open orthant of the lines. -/
theorem Lines.mem_dom (h : E.Lines g) {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) :
    mellinZeroExtend g x ∈ E.dom := (h.posDef hx).det_pos

end GramForm

end QED.DimReg

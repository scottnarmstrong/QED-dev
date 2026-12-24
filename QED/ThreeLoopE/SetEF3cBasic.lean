/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary properties of the parametric data of f3c

Positivity of the Symanzik polynomials, their matrix forms, the reflection of the electron line,
homogeneity, measurability in the parameters and continuity in the dimension, for the density
`cBare`, the subtraction terms `cTermP`, `cTermQ` and the subtracted density `cSub`. The numerator
enters through its expansion over the support of `cNum` (`cMean_eq_sum`); its coefficients are not
computed.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open MvPolynomial QED.Algebra.IBPCert

variable {α : Fin 8 → ℝ}

/-! ### Positivity -/

theorem cU_pos (h : ∀ i, 0 < α i) : 0 < cU α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6; have := h 7
  unfold cU; positivity

theorem cF_pos (h : ∀ i, 0 < α i) : 0 < cF α := by
  have := h 0; have := h 1; have := h 2; have := h 3
  have := h 4; have := h 5; have := h 6; have := h 7
  unfold cF; positivity

theorem cUP_pos (h : ∀ i, 0 < α i) : 0 < cUP α := by
  have := h 1; have := h 2; have := h 4; have := h 5; have := h 6; have := h 7
  unfold cUP; positivity

theorem cFP_pos (h : ∀ i, 0 < α i) : 0 < cFP α := by
  have := h 1; have := h 2; have := h 4; have := h 5; have := h 6; have := h 7
  unfold cFP; positivity

theorem cSP_mem (h : ∀ i, 0 < α i) : cSP α ∈ Set.Ioo 0 1 := by
  have h0 := h 0; have h3 := h 3
  exact ⟨div_pos h3 (add_pos h0 h3), (div_lt_one (add_pos h0 h3)).2 (by linarith)⟩

theorem cSwap_pos (h : ∀ i, 0 < α i) (i : Fin 8) : 0 < cSwap α i := by
  fin_cases i <;> simp [cSwap, h]

/-! ### Matrix forms -/

/-- **The first Symanzik polynomial is the determinant of the quadratic form.** -/
theorem cU_eq_det (α : Fin 8 → ℝ) : cU α = (cMat α).det := by
  simp [cU, cMat, Matrix.det_fin_three]; ring

/-- **The second Symanzik polynomial is the adjugate form at the vector of the linear form.** -/
theorem cF_eq (α : Fin 8 → ℝ) : cF α = cVec α ⬝ᵥ (cMat α).adjugate.mulVec (cVec α) := by
  simp [cF, cMat, cVec, Matrix.adjugate_fin_three, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

theorem cF_div_cU (α : Fin 8 → ℝ) : cF α / cU α = ∑ j, cVec α j * cS α j := by
  simp only [cF_eq, dotProduct, cS, Finset.sum_div, mul_div_assoc]

/-- The means solve the linear system of the Gaussian weight. -/
theorem cMat_mulVec_cS (hU : cU α ≠ 0) : (cMat α).mulVec (cS α) = cVec α := by
  have h : cS α = (cU α)⁻¹ • (cMat α).adjugate.mulVec (cVec α) := by
    ext j; simp [cS, div_eq_inv_mul]
  rw [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, ← cU_eq_det,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hU, one_smul]

/-- `cUP` is the determinant of the block of `k₂, k₃`. -/
theorem cUP_eq (α : Fin 8 → ℝ) : cUP α =
    (α 1 + α 4 + α 5 + α 6) * (α 2 + α 5 + α 6 + α 7) - (α 5 + α 6) ^ 2 := by
  unfold cUP; ring

/-- The first Symanzik polynomial, split at the block `P`: the second term is cubic in the
parameters of `P`. -/
theorem cU_eq_block (α : Fin 8 → ℝ) : cU α = cUP α * (α 0 + α 3) +
    cU ![0, α 1, α 2, 0, α 4, α 5, α 6, α 7] := by
  simp only [cU, cUP, Matrix.cons_val]; ring

/-! ### The reflection -/

theorem cSwap_cSwap (α : Fin 8 → ℝ) : cSwap (cSwap α) = α := by
  ext i; fin_cases i <;> rfl

theorem cU_cSwap (α : Fin 8 → ℝ) : cU (cSwap α) = cU α := by
  simp only [cU, cSwap, Matrix.cons_val]; ring

theorem cF_cSwap (α : Fin 8 → ℝ) : cF (cSwap α) = cF α := by
  simp only [cF, cSwap, Matrix.cons_val]; ring

theorem cSwap_smul (t : ℝ) (α : Fin 8 → ℝ) : cSwap (t • α) = t • cSwap α := by
  ext i; fin_cases i <;> rfl

/-! ### The labels at `d = 4` -/

/-- At `d = 4` the labels are the certificate target and the scaleless remainder of the
four-dimensional trace. -/
theorem cLabels_eval_four {K : Type*} [CommRing K] (J : List ℤ → K) :
    LinComb.eval J 4 cLabels = LinComb.eval J 4 SetECert.f3cTarget +
      LinComb.eval J 4 SetETrace.f3cScalelessRemainder := by
  have h : ∀ l m : LinComb,
      LinComb.eval J 4 (l ++ m) = LinComb.eval J 4 l + LinComb.eval J 4 m := by
    intro l m
    induction l with
    | nil => simp
    | cons t l ih => rw [List.cons_append, LinComb.eval_cons, LinComb.eval_cons, ih, add_assoc]
  rw [cLabels, h, SetETrace.f3cScalelessCompletion_four]

/-! ### Homogeneity -/

theorem cU_smul (t : ℝ) (α : Fin 8 → ℝ) : cU (t • α) = t ^ 3 * cU α := by
  simp only [cU, Pi.smul_apply, smul_eq_mul]; ring

theorem cF_smul (t : ℝ) (α : Fin 8 → ℝ) : cF (t • α) = t ^ 4 * cF α := by
  simp only [cF, Pi.smul_apply, smul_eq_mul]; ring

theorem cUP_smul (t : ℝ) (α : Fin 8 → ℝ) : cUP (t • α) = t ^ 2 * cUP α := by
  simp only [cUP, Pi.smul_apply, smul_eq_mul]; ring

theorem cFP_smul (t : ℝ) (α : Fin 8 → ℝ) : cFP (t • α) = t ^ 3 * cFP α := by
  simp only [cFP, Pi.smul_apply, smul_eq_mul]; ring

theorem cMat_smul (t : ℝ) (α : Fin 8 → ℝ) : cMat (t • α) = t • cMat α := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cMat, mul_add]

theorem cVec_smul (t : ℝ) (α : Fin 8 → ℝ) : cVec (t • α) = t • cVec α := by
  ext i; fin_cases i <;> simp [cVec, mul_add]

theorem cS_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 8 → ℝ) (j : Fin 3) : cS (t • α) j = cS α j := by
  have h : (((cMat (t • α)).adjugate.mulVec (cVec (t • α))) j) =
      t ^ 3 * ((cMat α).adjugate.mulVec (cVec α)) j := by
    rw [cMat_smul, cVec_smul, Matrix.adjugate_smul, Matrix.mulVec_smul, Matrix.smul_mulVec]
    simp [pow_succ]; ring
  rw [cS, h, cU_smul, mul_div_mul_left _ _ (pow_ne_zero 3 ht), cS]

theorem cC_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 8 → ℝ) (j k : Fin 3) :
    cC (t • α) j k = t⁻¹ * cC α j k := by
  rw [cC, cC, cMat_smul, cU_smul, Matrix.adjugate_smul]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Nat.add_one_sub_one]
  rcases eq_or_ne (cU α) 0 with h | h
  · simp [h]
  · field_simp

/-- The degree of a monomial of `cNum` in the covariances. -/
@[expose] def cDeg (m : Fin 10 →₀ ℕ) : ℕ := m 3 + m 4 + m 5 + m 6 + m 7 + m 8

/-- The value of a monomial of `cNum`. -/
@[expose] noncomputable def cMono (d : ℂ) (α : Fin 8 → ℝ) (m : Fin 10 →₀ ℕ) : ℂ :=
  ∏ i, cPt d α i ^ m i

/-- **The mean as a sum over the monomials of the numerator.** -/
theorem cMean_eq_sum (d : ℂ) (α : Fin 8 → ℝ) :
    cMean d α = ∑ m ∈ cNum.support, (cNum.coeff m : ℂ) * cMono d α m := by
  simp [cMean, aeval_def, eval₂_eq', cMono]

/-- Each monomial is homogeneous of degree minus its degree in the covariances. -/
theorem cMono_smul {t : ℝ} (ht : t ≠ 0) (d : ℂ) (α : Fin 8 → ℝ) (m : Fin 10 →₀ ℕ) :
    cMono d (t • α) m = ((t : ℂ) ^ cDeg m)⁻¹ * cMono d α m := by
  simp only [cMono, cPt, Fin.prod_univ_succ, Fin.prod_univ_zero, cS_smul ht, cC_smul ht, cDeg]
  simp [mul_pow, pow_add]
  ring

theorem cSP_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 8 → ℝ) : cSP (t • α) = cSP α := by
  simp only [cSP, Pi.smul_apply, smul_eq_mul, ← mul_add, mul_div_mul_left _ _ ht]

theorem cP22_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 8 → ℝ) : cP22 (t • α) = t⁻¹ * cP22 α := by
  simp only [cP22, cUP_smul, Pi.smul_apply, smul_eq_mul, ← mul_add]
  rcases eq_or_ne (cUP α) 0 with h | h
  · simp [h]
  · field_simp

theorem cP23_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 8 → ℝ) : cP23 (t • α) = t⁻¹ * cP23 α := by
  simp only [cP23, cUP_smul, Pi.smul_apply, smul_eq_mul, ← mul_add]
  rcases eq_or_ne (cUP α) 0 with h | h
  · simp [h]
  · field_simp

theorem cP33_smul {t : ℝ} (ht : t ≠ 0) (α : Fin 8 → ℝ) : cP33 (t • α) = t⁻¹ * cP33 α := by
  simp only [cP33, cUP_smul, Pi.smul_apply, smul_eq_mul, ← mul_add]
  rcases eq_or_ne (cUP α) 0 with h | h
  · simp [h]
  · field_simp

/-- The block coefficient is homogeneous of degree `6`. -/
theorem cG_mul (d t x y z : ℂ) : cG d (t * x) (t * y) (t * z) = t ^ 6 * cG d x y z := by
  simp only [cG, cGTable, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem cMeanP_smul {t : ℝ} (ht : t ≠ 0) (d : ℂ) (α : Fin 8 → ℝ) :
    cMeanP d (t • α) = ((t : ℂ) ^ 6)⁻¹ * cMeanP d α := by
  simp only [cMeanP, cSP_smul ht, cP22_smul ht, cP23_smul ht, cP33_smul ht, Complex.ofReal_mul,
    cG_mul, Complex.ofReal_inv, inv_pow]
  ring

/-! ### Measurability in the parameters -/

theorem measurable_cU : Measurable cU := by unfold cU; fun_prop

theorem measurable_cF : Measurable cF := by unfold cF; fun_prop

theorem measurable_cUP : Measurable cUP := by unfold cUP; fun_prop

theorem measurable_cFP : Measurable cFP := by unfold cFP; fun_prop

theorem measurable_cS (j : Fin 3) : Measurable fun α => cS α j := by
  have := measurable_cU
  fin_cases j <;>
    simp only [cS, cMat, cVec, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> simp <;> fun_prop

theorem measurable_cC (j k : Fin 3) : Measurable fun α => cC α j k := by
  have := measurable_cU
  fin_cases j <;> fin_cases k <;>
    simp only [cC, cMat, Matrix.adjugate_fin_three] <;> simp <;> fun_prop

theorem measurable_cPt (d : ℂ) (i : Fin 10) : Measurable fun α => cPt d α i := by
  have hS := measurable_cS; have hC := measurable_cC
  fin_cases i
  · exact Complex.measurable_ofReal.comp (hS 0)
  · exact Complex.measurable_ofReal.comp (hS 1)
  · exact Complex.measurable_ofReal.comp (hS 2)
  · exact Complex.measurable_ofReal.comp (hC 0 0)
  · exact Complex.measurable_ofReal.comp (hC 0 1)
  · exact Complex.measurable_ofReal.comp (hC 0 2)
  · exact Complex.measurable_ofReal.comp (hC 1 1)
  · exact Complex.measurable_ofReal.comp (hC 1 2)
  · exact Complex.measurable_ofReal.comp (hC 2 2)
  · exact measurable_const

theorem measurable_cMono (d : ℂ) (m : Fin 10 →₀ ℕ) : Measurable fun α => cMono d α m :=
  Finset.measurable_fun_prod _ fun i _ => (measurable_cPt d i).pow_const _

theorem measurable_cMean (d : ℂ) : Measurable (cMean d) := by
  simp only [funext (cMean_eq_sum d)]
  exact Finset.measurable_fun_sum _ fun m _ => (measurable_cMono d m).const_mul _

theorem measurable_cBare (d : ℂ) : Measurable (cBare d) := by
  have := measurable_cU; have := measurable_cF; have := measurable_cMean d
  unfold cBare; fun_prop

private theorem measurable_list_sum' {A ι : Type*} [MeasurableSpace A] (L : List ι)
    (f : ι → A → ℂ) (h : ∀ i, Measurable (f i)) :
    Measurable fun x => (L.map fun i => f i x).sum := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a).add ih

theorem measurable_cMeanP (d : ℂ) : Measurable (cMeanP d) := by
  have := measurable_cUP
  have h1 : Measurable cSP := by unfold cSP; fun_prop
  have h2 : Measurable cP22 := by unfold cP22; fun_prop
  have h3 : Measurable cP23 := by unfold cP23; fun_prop
  have h4 : Measurable cP33 := by unfold cP33; fun_prop
  have h5 : Measurable fun α => cG d (cP22 α) (cP23 α) (cP33 α) :=
    measurable_list_sum' cGTable _ fun _ => by fun_prop
  unfold cMeanP; fun_prop

theorem measurable_cTermP (d : ℂ) : Measurable (cTermP d) := by
  have := measurable_cUP; have := measurable_cFP; have := measurable_cMeanP d
  unfold cTermP; fun_prop

theorem measurable_cSwap : Measurable cSwap := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i <;> exact measurable_pi_apply _

theorem measurable_cTermQ (d : ℂ) : Measurable (cTermQ d) :=
  (measurable_cTermP d).comp measurable_cSwap

/-- **The subtracted density is measurable in the parameters.** -/
theorem measurable_cSub (d : ℂ) : Measurable (cSub d) :=
  ((measurable_cBare d).sub (measurable_cTermP d)).sub (measurable_cTermQ d)

/-! ### Continuity in the dimension -/

theorem continuous_cPt (α : Fin 8 → ℝ) (i : Fin 10) : Continuous fun d => cPt d α i := by
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_id

/-- The mean is continuous (a polynomial) in the dimension, at every parameter point. -/
theorem continuous_cMean (α : Fin 8 → ℝ) : Continuous fun d => cMean d α := by
  simp only [cMean_eq_sum, cMono]
  exact continuous_finsetSum _ fun m _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => (continuous_cPt α i).pow _)

private theorem continuous_cpow_dim {x : ℝ} (hx : x ≠ 0) :
    Continuous fun d : ℂ => (x : ℂ) ^ (-d / 2) :=
  (by fun_prop : Continuous fun d : ℂ => -d / 2).const_cpow (Or.inl (by exact_mod_cast hx))

theorem continuous_cBare (hU : cU α ≠ 0) : Continuous fun d => cBare d α := by
  have := continuous_cMean α; have := continuous_cpow_dim hU
  unfold cBare; fun_prop

private theorem continuous_polyEval' : ∀ p : Poly, Continuous fun d : ℂ => Poly.eval d p
  | [] => by simpa only [Poly.eval_nil] using continuous_const
  | a :: p => by
    have := continuous_polyEval' p
    simp only [Poly.eval_cons]; fun_prop

theorem continuous_cG (x y z : ℂ) : Continuous fun d => cG d x y z := by
  unfold cG
  induction cGTable with
  | nil => exact continuous_const
  | cons r L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((continuous_polyEval' _).mul continuous_const).add ih

theorem continuous_cTermP (hU : cUP α * (α 0 + α 3) ≠ 0) : Continuous fun d => cTermP d α := by
  have := continuous_cpow_dim hU
  have := continuous_cG (cP22 α) (cP23 α) (cP33 α)
  unfold cTermP cMeanP; fun_prop

/-- **The subtracted density is continuous in the dimension at every positive parameter point.** -/
theorem continuous_cSub (h : ∀ i, 0 < α i) : Continuous fun d => cSub d α := by
  have hs := cSwap_pos h
  exact ((continuous_cBare (cU_pos h).ne').sub
    (continuous_cTermP (mul_pos (cUP_pos h) (add_pos (h 0) (h 3))).ne')).sub
    (continuous_cTermP (mul_pos (cUP_pos hs) (add_pos (hs 0) (hs 3))).ne')

end QED.ThreeLoopE.SetEF3c

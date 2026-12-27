/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopTensorB
public import QED.FourLoop.SetFour.OuterPowers
public import QED.TotalProof.LblEuclidSoft
public import Mathlib.Analysis.Matrix.Normed

/-!
# The electron line of the light-by-light groups at real Euclidean momenta

The electron line at rest has the denominators `k² + 2 i m k⁰`, which are small only near `k⁰ = 0`.

* `norm_electronLine_div_le`: the line at the mass `y`, divided by `y`, is at most `y` times a
  function of the momenta which does not depend on `y ≤ 1`;
* `norm_lineForm_sub_le`: the change of the line divided by `y²` between two masses, with the
  logarithm of their ratio;
* `outerMajorant`: the integrable majorant of the outer integral for a tensor with the bound
  `softSize δ`, for any `δ > 0` (`lineSum_le_majorant`).
-/

@[expose] public section

open MeasureTheory Matrix Complex
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-! ### Norms of matrices -/

private theorem gammaE_le (μ : Fin 4) : ‖gammaE μ‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases i <;> simp [gammaE, Dirac.gamma]

private theorem trace_le (X : Matrix (Fin 4) (Fin 4) ℂ) : ‖trace X‖ ≤ 4 * ‖X‖ := by
  have h : ∀ i, ‖X i i‖ ≤ ‖X‖ := fun i => by
    rw [Matrix.linfty_opNorm_def]
    refine le_trans ?_ (NNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ i)))
    rw [NNReal.coe_sum]
    exact Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  calc ‖trace X‖ ≤ ∑ i, ‖X i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖X‖ := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem slashE_le (k : E4) : ‖slashE (castE k)‖ ≤ 4 * ‖k‖ := by
  calc ‖slashE (castE k)‖ ≤ ∑ μ, ‖castE k μ • gammaE μ‖ := norm_sum_le _ _
    _ ≤ ∑ _μ : Fin 4, ‖k‖ := Finset.sum_le_sum fun μ _ => by
        rw [norm_smul, castE, Complex.norm_real]
        exact (mul_le_of_le_one_right (norm_nonneg _) (gammaE_le μ)).trans (norm_le_pi_norm k μ)
    _ = _ := by simp

/-- Twice the projector on the energies of an electron at rest. -/
noncomputable def atRest : Matrix (Fin 4) (Fin 4) ℂ := 1 + Dirac.gamma 0

private theorem atRest_le : ‖atRest‖ ≤ 2 := by
  have e : Dirac.gamma 0 = I • gammaE 0 := by simp [gammaE, smul_smul]
  calc ‖atRest‖ ≤ ‖(1 : Matrix (Fin 4) (Fin 4) ℂ)‖ + ‖Dirac.gamma 0‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add (by rw [norm_one]) (by
        rw [e, norm_smul, norm_I, one_mul]; exact gammaE_le 0)
    _ = 2 := by norm_num

theorem numE_line (y : ℝ) (k : E4) :
    numE y (restE y - castE k) = (y : ℂ) • atRest + slashE (castE k) := by
  have h : slashE (restE y - castE k) = slashE (restE y) - slashE (castE k) := by
    simp [slashE, sub_smul]
  have h1 : slashE (restE y) = -((y : ℂ) • Dirac.gamma 0) := by
    have h2 : slashE (restE y) = (-(I * y)) • ((-I) • Dirac.gamma 0) := by
      simp [slashE, restE, Fin.sum_univ_four, gammaE]
    rw [h2, smul_smul, ← neg_smul]
    congr 1
    linear_combination (y : ℂ) * I_mul_I
  rw [numE, h, h1, atRest, smul_add]
  abel

theorem numE_rest (y : ℝ) : numE y (restE y) = (y : ℂ) • atRest := by
  have h := numE_line y 0
  have h0 : castE 0 = 0 := by funext μ; simp [castE]
  have h1 : slashE 0 = 0 := by simp [slashE]
  rwa [h0, sub_zero, h1, add_zero] at h

private theorem numE_le {y : ℝ} (hy : 0 ≤ y) (k : E4) :
    ‖numE y (restE y - castE k)‖ ≤ 4 * (y + ‖k‖) := by
  rw [numE_line]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hy]
  nlinarith [atRest_le, slashE_le k, norm_nonneg k]

/-! ### One propagator -/

theorem electronDen_re (y : ℝ) (k : E4) : (electronDen y k).re = sqE k := by
  simp [electronDen]

theorem electronDen_im (y : ℝ) (k : E4) : (electronDen y k).im = 2 * y * k 0 := by
  simp [electronDen]

theorem sq_le_electronDen (y : ℝ) (k : E4) : ‖k‖ ^ 2 ≤ ‖electronDen y k‖ :=
  (norm_sq_le_sqE k).trans ((electronDen_re y k).symm.le.trans (Complex.re_le_norm _))

theorem energy_le_electronDen {y : ℝ} (hy : 0 ≤ y) (k : E4) :
    2 * y * |k 0| ≤ ‖electronDen y k‖ := by
  have h := Complex.abs_im_le_norm (electronDen y k)
  rwa [electronDen_im, abs_mul, abs_of_nonneg (by positivity)] at h

/-- **One line**, uniformly in the mass. -/
theorem div_electronDen_le {ε y : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hy : 0 < y) (hy1 : y ≤ 1)
    {k : E4} (hk : k 0 ≠ 0) : (y + ‖k‖) / ‖electronDen y k‖ ≤ 2 * restWeight ε k := by
  have h0 : 0 < |k 0| := abs_pos.2 hk
  have hr0 : |k 0| ≤ ‖k‖ := norm_le_pi_norm k 0
  have hr : 0 < ‖k‖ := h0.trans_le hr0
  have hc := cutLength_pos hr
  have d1 := sq_le_electronDen y k
  have d2 := energy_le_electronDen hy.le k
  have hD : 0 < ‖electronDen y k‖ := lt_of_lt_of_le (by positivity) d1
  have hc1 : 1 ≤ cutLength ‖k‖ ^ (-(4 * ε)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc (min_le_left _ _) (by linarith)
  rcases le_total y ‖k‖ with hyk | hyk
  · have e : ‖k‖⁻¹ = ‖k‖ ^ (-(1 - 4 * ε)) * ‖k‖ ^ (-(4 * ε)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_neg_one]; ring_nf
    calc _ ≤ (2 * ‖k‖) / ‖k‖ ^ 2 := by gcongr; linarith
      _ = 2 * ‖k‖⁻¹ := by field_simp
      _ = 2 * (‖k‖ ^ (-(1 - 4 * ε)) * (‖k‖ ^ (-(4 * ε)) * 1)) := by rw [e, mul_one]
      _ ≤ _ := by
          unfold restWeight
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity))
            (by norm_num)
          · exact Real.rpow_le_rpow_of_nonpos h0 hr0 (by linarith)
          · exact mul_le_mul_of_nonneg_left hc1 (by positivity)
  · have hcr : cutLength ‖k‖ = ‖k‖ := min_eq_right (hyk.trans hy1)
    have hle : ‖k‖ ^ (8 * ε) * (y ^ (1 - 4 * ε) * |k 0| ^ (1 - 4 * ε)) ≤ ‖electronDen y k‖ := by
      calc _ = (‖k‖ ^ 2) ^ (4 * ε) * (y * |k 0|) ^ (1 - 4 * ε) := by
            rw [Real.mul_rpow hy.le h0.le, ← Real.rpow_natCast_mul hr.le]
            push_cast
            ring_nf
        _ ≤ ‖electronDen y k‖ ^ (4 * ε) * ‖electronDen y k‖ ^ (1 - 4 * ε) := by
            refine mul_le_mul (Real.rpow_le_rpow (by positivity) d1 (by linarith))
              (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) (by positivity) (by positivity)
            nlinarith [mul_pos hy h0]
        _ = _ := by rw [← Real.rpow_add hD]; simp
    have hyy : y = y ^ (4 * ε) * y ^ (1 - 4 * ε) := by rw [← Real.rpow_add hy]; simp
    have hy4 : y ^ (4 * ε) ≤ 1 := Real.rpow_le_one hy.le hy1 (by linarith)
    calc _ ≤ (2 * y) / (‖k‖ ^ (8 * ε) * (y ^ (1 - 4 * ε) * |k 0| ^ (1 - 4 * ε))) := by
          gcongr; linarith
      _ = 2 * (y ^ (4 * ε) * ((|k 0| ^ (1 - 4 * ε))⁻¹ * (‖k‖ ^ (8 * ε))⁻¹)) := by
          have : 0 < y ^ (1 - 4 * ε) := by positivity
          have hy' : 2 * y = 2 * (y ^ (4 * ε) * y ^ (1 - 4 * ε)) := by rw [← hyy]
          rw [hy']
          field_simp
      _ ≤ 2 * (1 * ((|k 0| ^ (1 - 4 * ε))⁻¹ * (‖k‖ ^ (8 * ε))⁻¹)) := by gcongr
      _ = _ := by
          rw [restWeight, hcr, ← Real.rpow_add hr, Real.rpow_neg h0.le,
            ← Real.rpow_neg hr.le (8 * ε)]
          ring_nf

/-- The propagator of the open line, without its phase. -/
noncomputable def linePropagator (y : ℝ) (k : E4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (electronDen y k)⁻¹ • numE y (restE y - castE k)

theorem restWeight_nonneg (ε : ℝ) (k : E4) : 0 ≤ restWeight ε k := by
  unfold restWeight cutLength; positivity

theorem norm_linePropagator_le {ε y : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hy : 0 < y) {k : E4}
    (hk : k 0 ≠ 0) : ‖linePropagator y k‖ ≤ 8 * max 1 y * restWeight ε k := by
  have hw := restWeight_nonneg ε k
  have h0 : 0 < ‖k‖ := (abs_pos.2 hk).trans_le (norm_le_pi_norm k 0)
  have hd (t : ℝ) : 0 < ‖electronDen t k‖ := lt_of_lt_of_le (by positivity) (sq_le_electronDen t k)
  have hn : ‖linePropagator y k‖ ≤ 4 * ((y + ‖k‖) / ‖electronDen y k‖) := by
    rw [linePropagator, norm_smul, norm_inv, inv_mul_eq_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (numE_le hy.le k) (hd y).le
  rcases le_total y 1 with hy1 | hy1
  · rw [max_eq_left hy1]
    linarith [div_electronDen_le h h' hy hy1 hk]
  · rw [max_eq_right hy1]
    have h1 := div_electronDen_le h h' one_pos le_rfl hk
    have h2 : ‖electronDen 1 k‖ ≤ ‖electronDen y k‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, electronDen_re,
        electronDen_re, electronDen_im, electronDen_im]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_nonneg (k 0), mul_le_mul_of_nonneg_right (one_le_pow₀ hy1 : 1 ≤ y ^ 2)
        (sq_nonneg (k 0))]
    have h3 : (y + ‖k‖) / ‖electronDen y k‖ ≤ y * ((1 + ‖k‖) / ‖electronDen 1 k‖) := by
      rw [← mul_div_assoc]
      exact div_le_div₀ (by positivity) (by nlinarith) (hd 1) h2
    nlinarith

/-- The change of a line between two masses is of the order of the logarithm of their ratio. -/
theorem norm_linePropagator_sub_le {ε y z : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hz : 0 < z)
    (hzy : z ≤ y) (hy1 : y ≤ 1) {k : E4} (hk : k 0 ≠ 0) :
    ‖linePropagator y k - linePropagator z k‖ ≤ 12 * Real.log (y / z) * restWeight ε k := by
  have hy := hz.trans_le hzy
  have h0 : 0 < ‖k‖ := (abs_pos.2 hk).trans_le (norm_le_pi_norm k 0)
  have hd (t : ℝ) : 0 < ‖electronDen t k‖ := lt_of_lt_of_le (by positivity) (sq_le_electronDen t k)
  have hw := restWeight_nonneg ε k
  have hl : 1 - z / y ≤ Real.log (y / z) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hy hz)
    rwa [inv_div] at this
  have hl0 : 0 ≤ Real.log (y / z) := Real.log_nonneg ((one_le_div hz).2 hzy)
  have hyz : y - z ≤ Real.log (y / z) * y := by
    calc y - z = (1 - z / y) * y := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hy.le
  have e : linePropagator y k - linePropagator z k =
      ((y - z : ℝ) * (electronDen y k)⁻¹ : ℂ) • atRest -
      ((y - z : ℝ) * (2 * I * k 0) * (electronDen y k)⁻¹ : ℂ) • linePropagator z k := by
    have n1 : electronDen y k ≠ 0 := norm_pos_iff.1 (hd y)
    have n2 : electronDen z k ≠ 0 := norm_pos_iff.1 (hd z)
    have hD : electronDen y k - electronDen z k = (y - z : ℝ) * (2 * I * k 0) := by
      simp only [electronDen]; push_cast; ring
    rw [← hD]
    simp only [linePropagator, numE_line]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have b1 : (y - z) * ‖electronDen y k‖⁻¹ ≤ Real.log (y / z) * (2 * restWeight ε k) := by
    calc _ ≤ Real.log (y / z) * y * ‖electronDen y k‖⁻¹ := by gcongr
      _ = Real.log (y / z) * (y / ‖electronDen y k‖) := by ring
      _ ≤ Real.log (y / z) * ((y + ‖k‖) / ‖electronDen y k‖) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_electronDen_le h h' hy hy1 hk) hl0
  have b2 : (y - z) * (2 * |k 0|) * ‖electronDen y k‖⁻¹ ≤ Real.log (y / z) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (hd y)]
    calc _ ≤ Real.log (y / z) * y * (2 * |k 0|) := by gcongr
      _ = Real.log (y / z) * (2 * y * |k 0|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (energy_le_electronDen hy.le k) hl0
  have n1 : ‖((y - z : ℝ) * (electronDen y k)⁻¹ : ℂ)‖ = (y - z) * ‖electronDen y k‖⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have n2 : ‖((y - z : ℝ) * (2 * I * k 0) * (electronDen y k)⁻¹ : ℂ)‖ =
      (y - z) * (2 * |k 0|) * ‖electronDen y k‖⁻¹ := by
    simp only [norm_mul, norm_inv, Complex.norm_real, norm_I, Complex.norm_ofNat, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hzy)]
  have hS := norm_linePropagator_le h h' hz hk
  rw [max_eq_left (hzy.trans hy1), mul_one] at hS
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, n1, n2]
  calc _ ≤ Real.log (y / z) * (2 * restWeight ε k) * 2 +
        Real.log (y / z) * (8 * restWeight ε k) :=
        add_le_add (mul_le_mul b1 atRest_le (norm_nonneg _) (by positivity))
          (mul_le_mul b2 hS (norm_nonneg _) hl0)
    _ = _ := by ring

/-! ### The electron line -/

/-- The Pauli projector of an electron with unit mass. -/
noncomputable def pauliRest (u ρ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  atRest * (gammaE ρ * gammaE u - gammaE u * gammaE ρ) * atRest

private theorem pauliRest_le (u ρ : Fin 4) : ‖pauliRest u ρ‖ ≤ 8 := by
  have hg (μ ν : Fin 4) : ‖gammaE μ * gammaE ν‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (gammaE_le μ)).trans
      (gammaE_le ν))
  have hc : ‖gammaE ρ * gammaE u - gammaE u * gammaE ρ‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hg ρ u, hg u ρ])
  calc _ ≤ ‖atRest‖ * ‖gammaE ρ * gammaE u - gammaE u * gammaE ρ‖ * ‖atRest‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 2 * 2 * 2 := mul_le_mul (mul_le_mul atRest_le hc (norm_nonneg _) (by norm_num)) atRest_le
        (norm_nonneg _) (by norm_num)
    _ = 8 := by norm_num

/-- The trace of the line with the propagators `A` and `B`. -/
noncomputable def lineTrace (A B : Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ℂ :=
  trace (gammaE (a 0) * A * gammaE (a 1) * B * gammaE (a 2) * pauliRest u ρ)

private theorem lineTrace_le (A B : Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ‖lineTrace A B a u ρ‖ ≤ 32 * (‖A‖ * ‖B‖) := by
  have hr (X : Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4) : ‖X * gammaE μ‖ ≤ ‖X‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (gammaE_le μ))
  have h1 : ‖gammaE (a 0) * A‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (gammaE_le _))
  have h2 : ‖gammaE (a 0) * A * gammaE (a 1) * B * gammaE (a 2)‖ ≤ ‖A‖ * ‖B‖ :=
    (hr _ _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hr _ _).trans h1) (norm_nonneg _)))
  calc _ ≤ 4 * ‖gammaE (a 0) * A * gammaE (a 1) * B * gammaE (a 2) * pauliRest u ρ‖ := trace_le _
    _ ≤ 4 * (‖A‖ * ‖B‖ * 8) := by
        refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by norm_num)
        exact mul_le_mul h2 (pauliRest_le u ρ) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The electron line divided by the square of the mass. -/
noncomputable def lineForm (y : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  lineTrace (linePropagator y k₁) (linePropagator y k₃) a u ρ

theorem electronLine_eq (y : ℝ) (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    electronLine y k₁ k₃ a u ρ = (y : ℂ) ^ 2 * lineForm y k₁ k₃ a u ρ := by
  have hp : pauliE y u ρ = ((y : ℂ) ^ 2) • pauliRest u ρ := by
    rw [pauliE, numE_rest, pauliRest]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  rw [electronLine, hp, lineForm, lineTrace, linePropagator, linePropagator]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

theorem norm_lineForm_le {ε y : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hy : 0 < y) {k₁ k₃ : E4}
    (h1 : k₁ 0 ≠ 0) (h3 : k₃ 0 ≠ 0) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ‖lineForm y k₁ k₃ a u ρ‖ ≤
      2048 * max 1 y ^ 2 * (restWeight ε k₁ * restWeight ε k₃) := by
  have b1 := norm_linePropagator_le h h' hy h1
  have b3 := norm_linePropagator_le h h' hy h3
  have w1 := restWeight_nonneg ε k₁
  calc _ ≤ 32 * (‖linePropagator y k₁‖ * ‖linePropagator y k₃‖) := lineTrace_le _ _ a u ρ
    _ ≤ 32 * (8 * max 1 y * restWeight ε k₁ * (8 * max 1 y * restWeight ε k₃)) := by gcongr
    _ = _ := by ring

/-- **The electron line divided by the mass** is at most the mass times a function of the momenta
which does not depend on the mass, for `y ≤ 1`. -/
theorem norm_electronLine_div_le {ε y : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hy : 0 < y) (hy1 : y ≤ 1)
    {k₁ k₃ : E4} (h1 : k₁ 0 ≠ 0) (h3 : k₃ 0 ≠ 0) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ‖electronLine y k₁ k₃ a u ρ‖ / y ≤ 2048 * y * (restWeight ε k₁ * restWeight ε k₃) := by
  have hb := norm_lineForm_le h h' hy h1 h3 a u ρ
  rw [max_eq_left hy1, one_pow, mul_one] at hb
  rw [electronLine_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le,
    div_le_iff₀ hy]
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg y)]

theorem norm_lineForm_sub_le {ε y z : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hz : 0 < z) (hzy : z ≤ y)
    (hy1 : y ≤ 1) {k₁ k₃ : E4} (h1 : k₁ 0 ≠ 0) (h3 : k₃ 0 ≠ 0) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ‖lineForm y k₁ k₃ a u ρ - lineForm z k₁ k₃ a u ρ‖ ≤
      6144 * Real.log (y / z) * (restWeight ε k₁ * restWeight ε k₃) := by
  have hy := hz.trans_le hzy
  have hl0 : 0 ≤ Real.log (y / z) := Real.log_nonneg ((one_le_div hz).2 hzy)
  have b1 := norm_linePropagator_le h h' hz h1
  have b3 := norm_linePropagator_le h h' hy h3
  rw [max_eq_left (hzy.trans hy1), mul_one] at b1
  rw [max_eq_left hy1, mul_one] at b3
  have d1 := norm_linePropagator_sub_le h h' hz hzy hy1 h1
  have d3 := norm_linePropagator_sub_le h h' hz hzy hy1 h3
  have w1 := restWeight_nonneg ε k₁
  have w3 := restWeight_nonneg ε k₃
  have e : lineForm y k₁ k₃ a u ρ - lineForm z k₁ k₃ a u ρ =
      lineTrace (linePropagator y k₁ - linePropagator z k₁) (linePropagator y k₃) a u ρ +
        lineTrace (linePropagator z k₁) (linePropagator y k₃ - linePropagator z k₃) a u ρ := by
    simp only [lineForm, lineTrace, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    ring
  rw [e]
  calc _ ≤ 32 * (‖linePropagator y k₁ - linePropagator z k₁‖ * ‖linePropagator y k₃‖) +
        32 * (‖linePropagator z k₁‖ * ‖linePropagator y k₃ - linePropagator z k₃‖) :=
        norm_add_le_of_le (lineTrace_le _ _ a u ρ) (lineTrace_le _ _ a u ρ)
    _ ≤ 32 * (12 * Real.log (y / z) * restWeight ε k₁ * (8 * restWeight ε k₃)) +
        32 * (8 * restWeight ε k₁ * (12 * Real.log (y / z) * restWeight ε k₃)) := by gcongr
    _ = _ := by ring

/-! ### The contraction with a tensor -/

/-- The contraction divided by the square of the mass. -/
noncomputable def lineSum (y : ℝ) (W : SoftTensor) (k : E4 × E4) : ℂ :=
  ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4, lineForm y k.1 k.2 a u ρ * W a u ρ

theorem contraction_eq (y : ℝ) (W : E4 → E4 → SoftTensor) (k : E4 × E4) :
    contraction y W k = (y : ℂ) ^ 2 * lineSum y (W k.1 k.2) k := by
  simp only [contraction, lineSum, electronLine_eq, Finset.mul_sum, mul_assoc]

theorem lineSum_add_smul (y : ℝ) (V W : SoftTensor) (c : ℂ) (k : E4 × E4) :
    lineSum y (V + c • W) k = lineSum y V k + c * lineSum y W k := by
  simp only [lineSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun ρ _ => by ring

private theorem sum_le {f : (Fin 3 → Fin 4) → Fin 4 → Fin 4 → ℂ} {B : ℝ}
    (h : ∀ a u ρ, ‖f a u ρ‖ ≤ B) : ‖∑ a, ∑ u, ∑ ρ, f a u ρ‖ ≤ 1024 * B := by
  calc _ ≤ ∑ _a : Fin 3 → Fin 4, ∑ _u : Fin 4, ∑ _ρ : Fin 4, B :=
        norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun u _ =>
          norm_sum_le_of_le _ fun ρ _ => h a u ρ
    _ = _ := by simp; ring

theorem norm_lineSum_le {ε y B : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hy : 0 < y) {k : E4 × E4}
    (h1 : k.1 0 ≠ 0) (h3 : k.2 0 ≠ 0) {W : SoftTensor} (hW : ∀ a u ρ, ‖W a u ρ‖ ≤ B) :
    ‖lineSum y W k‖ ≤
      2 ^ 21 * max 1 y ^ 2 * (restWeight ε k.1 * restWeight ε k.2) * B := by
  have w1 := restWeight_nonneg ε k.1
  have w3 := restWeight_nonneg ε k.2
  refine (sum_le (B := 2048 * max 1 y ^ 2 * (restWeight ε k.1 * restWeight ε k.2) * B)
    fun a u ρ => ?_).trans (le_of_eq (by ring))
  rw [norm_mul]
  exact mul_le_mul (norm_lineForm_le h h' hy h1 h3 a u ρ) (hW a u ρ) (norm_nonneg _)
    (by positivity)

theorem norm_lineSum_sub_le {ε y z B : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) (hz : 0 < z) (hzy : z ≤ y)
    (hy1 : y ≤ 1) {k : E4 × E4} (h1 : k.1 0 ≠ 0) (h3 : k.2 0 ≠ 0) {W : SoftTensor}
    (hW : ∀ a u ρ, ‖W a u ρ‖ ≤ B) :
    ‖lineSum y W k - lineSum z W k‖ ≤
      2 ^ 23 * Real.log (y / z) * (restWeight ε k.1 * restWeight ε k.2) * B := by
  have w1 := restWeight_nonneg ε k.1
  have w3 := restWeight_nonneg ε k.2
  have hl0 : 0 ≤ Real.log (y / z) := Real.log_nonneg ((one_le_div hz).2 hzy)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW 0 0 0)
  have e : lineSum y W k - lineSum z W k = ∑ a : Fin 3 → Fin 4, ∑ u : Fin 4, ∑ ρ : Fin 4,
      (lineForm y k.1 k.2 a u ρ - lineForm z k.1 k.2 a u ρ) * W a u ρ := by
    simp only [lineSum, ← Finset.sum_sub_distrib, sub_mul]
  rw [e]
  refine (sum_le (B := 6144 * Real.log (y / z) * (restWeight ε k.1 * restWeight ε k.2) * B)
    fun a u ρ => ?_).trans ?_
  · rw [norm_mul]
    exact mul_le_mul (norm_lineForm_sub_le h h' hz hzy hy1 h1 h3 a u ρ) (hW a u ρ)
      (norm_nonneg _) (by positivity)
  · have : 0 ≤ Real.log (y / z) * (restWeight ε k.1 * restWeight ε k.2) * B := by positivity
    linarith

theorem measurable_lineForm (y : ℝ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Measurable fun k : E4 × E4 => lineForm y k.1 k.2 a u ρ := by
  have hD : Measurable fun k : E4 => electronDen y k := by
    unfold electronDen sqE; fun_prop
  have hS (i j : Fin 4) : Measurable fun k : E4 => linePropagator y k i j := by
    simp only [linePropagator, numE_line, slashE, castE, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sum_apply, smul_eq_mul]
    fun_prop
  have h1 (i j : Fin 4) : Measurable fun k : E4 × E4 => linePropagator y k.1 i j :=
    (hS i j).comp measurable_fst
  have h2 (i j : Fin 4) : Measurable fun k : E4 × E4 => linePropagator y k.2 i j :=
    (hS i j).comp measurable_snd
  simp only [lineForm, lineTrace, trace, Matrix.diag_apply, Matrix.mul_apply]
  fun_prop

/-! ### The majorant -/

/-- The bound of a tensor for the outer integral. -/
def TensorBound (C δ : ℝ) (W : E4 → E4 → SoftTensor) : Prop :=
  ∀ k₁ k₃ a u ρ, ‖W k₁ k₃ a u ρ‖ ≤ C * softSize δ (k₁, k₃)

/-- **The majorant of the outer integral** for the exponent `δ` of the tensor. -/
noncomputable def outerMajorant (δ : ℝ) (k : E4 × E4) : ℝ :=
  2 ^ 30 * outerSum (min δ 1 / 16) k

theorem outerMajorant_nonneg (δ : ℝ) (k : E4 × E4) : 0 ≤ outerMajorant δ k :=
  mul_nonneg (by norm_num) (outerSum_nonneg _ k)

theorem integrable_outerMajorant {δ : ℝ} (h : 0 < δ) : Integrable (outerMajorant δ) :=
  (integrable_outerSum (by positivity) (by linarith [min_le_right δ 1])).const_mul _

/-- Almost everywhere no component of a photon momentum vanishes. -/
theorem ae_axes : ∀ᵐ k : E4 × E4, (∀ μ, k.1 μ ≠ 0) ∧ (∀ μ, k.2 μ ≠ 0) ∧
    ∀ μ, (k.2 - k.1) μ ≠ 0 := by
  have h : ∀ᵐ k : E4, ∀ μ, k μ ≠ 0 := by
    rw [ae_all_iff]
    intro μ
    rw [volume_pi]
    exact Measure.ae_eval_ne (μ := fun _ : Fin 4 => (volume : Measure ℝ)) μ 0
  have h1 : ∀ᵐ k : E4 × E4, ∀ μ, k.1 μ ≠ 0 := Measure.quasiMeasurePreserving_fst.ae h
  have h2 : ∀ᵐ k : E4 × E4, ∀ μ, k.2 μ ≠ 0 := Measure.quasiMeasurePreserving_snd.ae h
  have h3 : ∀ᵐ k : E4 × E4, ∀ μ, (k.1 - k.2) μ ≠ 0 :=
    (measurePreserving_sub_prod volume volume).quasiMeasurePreserving.ae h1
  filter_upwards [h1, h2, h3] with k a b c
  refine ⟨a, b, fun μ hμ => c μ ?_⟩
  simp only [Pi.sub_apply] at hμ ⊢
  linarith

theorem photons_le {ε P : ℝ} (h : 0 < ε) (h' : ε ≤ 1 / 16) {k : E4 × E4}
    (h1 : ∀ μ, k.1 μ ≠ 0) (h3 : ∀ μ, k.2 μ ≠ 0) (h2 : ∀ μ, (k.2 - k.1) μ ≠ 0)
    (hP : |P| ≤ (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹) :
    |P| * (restWeight ε k.1 * restWeight ε k.2) * softSize (16 * ε) k ≤ 96 * outerSum ε k := by
  have w1 := restWeight_nonneg ε k.1
  have w3 := restWeight_nonneg ε k.2
  have p1 := norm_pos_of_axes h1
  have p2 := norm_pos_of_axes h2
  have p3 := norm_pos_of_axes h3
  refine le_trans ?_ (power_le_outerSum h h' h1 h3 h2)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hP.trans ?_) (by positivity))
    (softSize_nonneg _ k)
  refine inv_anti₀ (by positivity) ?_
  have q (v : E4) : 0 ≤ sqE v := (sq_nonneg _).trans (norm_sq_le_sqE v)
  exact mul_le_mul (mul_le_mul (norm_sq_le_sqE _) (norm_sq_le_sqE _) (by positivity) (q _))
    (norm_sq_le_sqE _) (by positivity) (mul_nonneg (q _) (q _))

/-- **The bound of the integrand**, for any photon factor `P` below that of massless photons. -/
theorem lineSum_le_majorant {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {k : E4 × E4}
    (hk : (∀ μ, k.1 μ ≠ 0) ∧ (∀ μ, k.2 μ ≠ 0) ∧ ∀ μ, (k.2 - k.1) μ ≠ 0) {W : SoftTensor}
    (hW : ∀ a u ρ, ‖W a u ρ‖ ≤ C * softSize δ k) {P : ℝ}
    (hP : |P| ≤ (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹) :
    (∀ y, 0 < y → |P| * ‖lineSum y W k‖ ≤ max 1 y ^ 2 * C * outerMajorant δ k) ∧
      ∀ y z, 0 < z → z ≤ y → y ≤ 1 → |P| * ‖lineSum y W k - lineSum z W k‖ ≤
        Real.log (y / z) * C * outerMajorant δ k := by
  obtain ⟨h1, h3, h2⟩ := hk
  set ε := min δ 1 / 16 with hε
  have h : 0 < ε := by positivity
  have h' : ε ≤ 1 / 16 := by linarith [min_le_right δ 1]
  have hs : softSize δ k ≤ softSize (16 * ε) k :=
    softSize_le (by rw [hε]; linarith [min_le_left δ 1]) (by positivity) k
  have hW' (a u ρ) : ‖W a u ρ‖ ≤ C * softSize (16 * ε) k :=
    (hW a u ρ).trans (mul_le_mul_of_nonneg_left hs hC)
  have hq := photons_le h h' h1 h3 h2 hP
  have ho := outerSum_nonneg ε k
  constructor
  · intro y hy
    calc _ ≤ |P| * (2 ^ 21 * max 1 y ^ 2 * (restWeight ε k.1 * restWeight ε k.2) *
          (C * softSize (16 * ε) k)) :=
          mul_le_mul_of_nonneg_left (norm_lineSum_le h h' hy (h1 0) (h3 0) hW') (abs_nonneg P)
      _ = 2 ^ 21 * max 1 y ^ 2 * C *
          (|P| * (restWeight ε k.1 * restWeight ε k.2) * softSize (16 * ε) k) := by ring
      _ ≤ 2 ^ 21 * max 1 y ^ 2 * C * (96 * outerSum ε k) := by gcongr
      _ = max 1 y ^ 2 * C * (2 ^ 21 * 96 * outerSum ε k) := by ring
      _ ≤ _ := by unfold outerMajorant; gcongr; norm_num
  · intro y z hz hzy hy1
    have hl0 : 0 ≤ Real.log (y / z) := Real.log_nonneg ((one_le_div hz).2 hzy)
    calc _ ≤ |P| * (2 ^ 23 * Real.log (y / z) * (restWeight ε k.1 * restWeight ε k.2) *
          (C * softSize (16 * ε) k)) :=
          mul_le_mul_of_nonneg_left (norm_lineSum_sub_le h h' hz hzy hy1 (h1 0) (h3 0) hW')
            (abs_nonneg P)
      _ = 2 ^ 23 * Real.log (y / z) * C *
          (|P| * (restWeight ε k.1 * restWeight ε k.2) * softSize (16 * ε) k) := by ring
      _ ≤ 2 ^ 23 * Real.log (y / z) * C * (96 * outerSum ε k) := by gcongr
      _ = Real.log (y / z) * C * (2 ^ 23 * 96 * outerSum ε k) := by ring
      _ ≤ _ := by unfold outerMajorant; gcongr; norm_num

end QED.FourLoop.LoopB

end

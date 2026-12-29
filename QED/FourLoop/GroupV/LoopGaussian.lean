/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceMatrix
public import QED.DimReg.GaussSub
public import Mathlib.MeasureTheory.Integral.Pi
public import QED.DimReg.GaussMove
public import QED.DimReg.GaussSlope
public import QED.DimReg.LaplaceComplex
public import QED.DimReg.GaussNumerator
public import QED.ChainProof.SetDModelGaussianTranslation
public import QED.Integration.LoopWickLineIBP
public import QED.Integration.LoopWickSpatial
public import Mathlib.Analysis.Matrix.Order

/-!
# Gaussian integrals over loop momenta in even dimensions

* The insertions of the variables of a `GaussForm` in dimension `N` are integrals of polynomials in
  the momenta against the Gaussian; after a shift the Gaussian has no linear term
  (`integral_host_insPoly_centered`).
* The integral of a product of affine functions against such a Gaussian is a sum over the
  involutions of the factors: a fixed point stands for the mean of a factor, and a pair stands for a
  covariance (`affineMoment_eq_wickSum`).
-/

@[expose] public section

open QED.DimReg QED.DimReg.F3cJet QED.DimReg.FormalTrace Matrix MvPolynomial

namespace QED.FourLoop.GroupV.Word

noncomputable section

section ScalarProducts

variable {L : ℕ}

/-- Contract a real quadratic form with a complex matrix of scalar products. -/
def formValue (G : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ →ₗ[ℝ] ℂ where
  toFun B := ∑ i, ∑ j, (B i j : ℂ) * G i j
  map_add' B C := by
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a B := by
    simp [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, mul_assoc, Finset.mul_sum]

/-- Evaluating a diagonal or off-diagonal matrix unit reads the corresponding scalar product. -/
theorem formValue_single (G : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (i j : Fin (L + 1)) : formValue G (Matrix.single i j 1) = G i j := by
  classical
  change (∑ a, ∑ b, ((Matrix.single i j 1 : Matrix _ _ ℝ) a b : ℂ) * G a b) = _
  simp only [Matrix.single, Matrix.of_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, ite_mul, one_mul, zero_mul, ite_and]
  simp

/-- Evaluating a symmetrized basis tensor reads one entry of a symmetric matrix. -/
theorem formValue_symProd (G : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hG : G.IsSymm) (i j : Fin (L + 1)) :
    formValue G (symProd (Pi.single i 1) (Pi.single j 1)) = G i j := by
  have hSingle (a b : Fin (L + 1)) :
      vecMulVec (Pi.single a (1 : ℝ)) (Pi.single b 1) = Matrix.single a b 1 := by
    ext x y
    by_cases hx : a = x <;> by_cases hy : b = y <;>
      simp [Matrix.single, vecMulVec_apply, hx, hy, eq_comm]
  have h : symProd (Pi.single i 1) (Pi.single j 1) =
      (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1) := by
    rw [← hSingle, ← hSingle]
    ext a b
    simp [symProd, Matrix.smul_apply, vecMulVec_apply, div_eq_inv_mul]
  rw [h, map_smul, map_add, formValue_single, formValue_single,
    hG.apply j i, Complex.real_smul]
  push_cast
  ring

end ScalarProducts

section GaussianIntegral

open Complex MeasureTheory QED.ChainProof.SetDModel QED.Integration.LoopWick

open scoped MatrixOrder Topology

/-- The scalar Gaussian integral for a positive definite matrix. -/
private theorem integral_centered_gauss {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (∫ x : ι → ℝ, exp (-sdModelGaussianQuadratic M (fun i => (x i : ℂ)))) =
      ((Real.sqrt M.det)⁻¹ * (Real.sqrt Real.pi) ^ Fintype.card ι : ℝ) := by
  let B := CFC.sqrt M
  have hB : B.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hBt : Bᵀ = B := by rw [← conjTranspose_eq_transpose_of_trivial, hB.isHermitian.eq]
  have hBB : B * B = M := by
    simpa only [pow_two] using CFC.sq_sqrt M hM.posSemidef.nonneg
  have hdet : B.det = Real.sqrt M.det := by
    simpa only [RCLike.sqrt_real, abs_of_nonneg hM.det_pos.le] using hM.posSemidef.det_sqrt
  have hdetpos : 0 < B.det := hdet ▸ Real.sqrt_pos.2 hM.det_pos
  have hQ (x : ι → ℝ) : sdModelGaussianQuadratic M (fun i => (x i : ℂ)) =
      (∑ i, (B *ᵥ x) i ^ 2 : ℝ) := by
    have h (x : ι → ℝ) : x ⬝ᵥ M *ᵥ x = ∑ i, (B *ᵥ x) i ^ 2 := by
      calc
        _ = x ⬝ᵥ Bᵀ *ᵥ (B *ᵥ x) := by rw [mulVec_mulVec, hBt, hBB]
        _ = _ := by rw [dotProduct_transpose_mulVec, dotProduct]; simp only [pow_two]
    rw [← h]
    push_cast [sdModelGaussianQuadratic, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hQ]
  rw [QED.Integration.Spatial.integral_comp_mulVec hdetpos.ne'
    (fun x => exp (-((∑ i, x i ^ 2 : ℝ) : ℂ))), abs_of_pos hdetpos, hdet]
  simp only [← ofReal_neg, ← ofReal_exp, integral_complex_ofReal, real_smul, ofReal_mul,
    ofReal_inv]
  congr 1
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (fun r : ℝ => Real.exp (-(r ^ 2)))]
  simp_rw [← neg_one_mul (a := (_ : ℝ) ^ 2), integral_gaussian, div_one]

variable {L N : ℕ}

/-- The loop momentum coordinates, with external momentum `I` in direction `μ₀`. -/
def complexMomentumCoordinates (μ₀ : Fin N) (x : Fin L × Fin N → ℂ)
    (i : Fin (L + 1)) (μ : Fin N) : ℂ :=
  (Fin.snoc (fun r => x (r, μ)) ((Pi.single μ₀ Complex.I : Fin N → ℂ) μ) :
    Fin (L + 1) → ℂ) i

/-- The matrix of scalar products of the loop and external momenta. -/
def complexMomentumGram (μ₀ : Fin N) (x : Fin L × Fin N → ℂ) :
    Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ :=
  of fun i j => ∑ μ, complexMomentumCoordinates μ₀ x i μ * complexMomentumCoordinates μ₀ x j μ

/-- Real loop coordinates are included in the complex momentum space. -/
private def momentumCoordinates (μ₀ : Fin N) (x : Fin L × Fin N → ℝ) :=
  complexMomentumCoordinates μ₀ (fun i => (x i : ℂ))

/-- The Gram matrix on the real integration contour. -/
def momentumGram (μ₀ : Fin N) (x : Fin L × Fin N → ℝ) :=
  complexMomentumGram μ₀ (fun i => (x i : ℂ))

/-- The external square of the chosen coordinates. -/
theorem momentumGram_last (μ₀ : Fin N) (x : Fin L × Fin N → ℂ) :
    complexMomentumGram μ₀ x (Fin.last L) (Fin.last L) = -1 := by
  simp only [complexMomentumGram, Matrix.of_apply, complexMomentumCoordinates, Fin.snoc_last]
  simp [Pi.single_apply, ← pow_two, apply_ite, I_sq]

/-- The matrix of scalar products is symmetric. -/
theorem momentumGram_symm (μ₀ : Fin N) (x : Fin L × Fin N → ℂ) :
    (complexMomentumGram μ₀ x).IsSymm := by
  ext i j
  simp only [complexMomentumGram, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The external column of a form above its last entry. -/
def externalCol (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (i : Fin L) : ℝ :=
  M i.castSucc (Fin.last L)

/-- The quadratic form on one spacetime component. -/
private theorem formValue_component (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (hM : M.IsSymm)
    (z : Fin L → ℂ) (w : ℂ) :
    formValue (vecMulVec (Fin.snoc z w) (Fin.snoc z w)) M =
      sdModelGaussianQuadratic (loopBlock M) z +
        2 * w * (∑ i, (externalCol M i : ℂ) * z i) + (M (Fin.last L) (Fin.last L) : ℂ) * w ^ 2 := by
  simp only [formValue, LinearMap.coe_mk, AddHom.coe_mk, vecMulVec_apply,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_add_distrib,
    sdModelGaussianQuadratic, loopBlock, Matrix.submatrix_apply, externalCol,
    ← hM.apply (Fin.last L)]
  have h1 : (∑ i : Fin L, (M i.castSucc (Fin.last L) : ℂ) * (z i * w)) =
      ∑ i : Fin L, w * ((M i.castSucc (Fin.last L) : ℂ) * z i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i : Fin L, (M i.castSucc (Fin.last L) : ℂ) * (w * z i)) =
      ∑ i : Fin L, w * ((M i.castSucc (Fin.last L) : ℂ) * z i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : (∑ i : Fin L, ∑ j : Fin L, (M i.castSucc j.castSucc : ℂ) * (z i * z j)) =
      ∑ i : Fin L, ∑ j : Fin L, (M i.castSucc j.castSucc : ℂ) * z i * z j :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, ← Finset.mul_sum]
  ring

/-- A repeated loop form has a quadratic value given by the sum over spacetime components. -/
private theorem complexQuadratic_block (A : Matrix (Fin L) (Fin L) ℝ)
    (z : Fin L × Fin N → ℂ) :
    sdModelGaussianQuadratic (blockDiagonal fun _ : Fin N => A) z =
      ∑ μ, sdModelGaussianQuadratic A (fun i => z (i, μ)) := by
  simp only [sdModelGaussianQuadratic, Fintype.sum_prod_type, blockDiagonal_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The quadratic form evaluated on a real vector plus an imaginary shift. -/
private theorem quadratic_imag_shift {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) (x u : ι → ℝ) :
    sdModelGaussianQuadratic A (fun i => (x i : ℂ) + Complex.I * (u i : ℂ)) =
      ((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + 2 * Complex.I * ((x ⬝ᵥ A *ᵥ u : ℝ) : ℂ) -
        ((u ⬝ᵥ A *ᵥ u : ℝ) : ℂ) := by
  let B := A.map Complex.ofRealHom
  have hquad (z : ι → ℂ) : sdModelGaussianQuadratic A z = z ⬝ᵥ B *ᵥ z := by
    simp only [sdModelGaussianQuadratic, dotProduct, mulVec, Finset.mul_sum, B,
      Matrix.map_apply, Complex.ofRealHom_eq_coe]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcast (a b : ι → ℝ) : (fun i => (a i : ℂ)) ⬝ᵥ B *ᵥ (fun i => (b i : ℂ)) =
      ((a ⬝ᵥ A *ᵥ b : ℝ) : ℂ) := by
    simp [B, dotProduct, mulVec]
  rw [hquad]
  change ((fun i => (x i : ℂ)) + Complex.I • (fun i => (u i : ℂ))) ⬝ᵥ
      B *ᵥ ((fun i => (x i : ℂ)) + Complex.I • (fun i => (u i : ℂ))) = _
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, hcast, smul_eq_mul, dotProduct_mulVec_comm_of_isSymm hA u x]
  linear_combination ((u ⬝ᵥ A *ᵥ u : ℝ) : ℂ) * Complex.I_sq

/-- The imaginary translation determined by the external column. -/
def imaginaryShift (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ) (μ₀ : Fin N)
    (i : Fin L × Fin N) : ℝ :=
  if i.2 = μ₀ then ((loopBlock M)⁻¹ *ᵥ externalCol M) i.1 else 0

/-- Complete the square at external square `-1`. -/
private theorem formValue_complete_square (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ)
    (hM : M.IsSymm) (hA : (loopBlock M).PosDef) (μ₀ : Fin N) (x : Fin L × Fin N → ℝ) :
    formValue (momentumGram μ₀ x) M =
      sdModelGaussianQuadratic (blockDiagonal fun _ : Fin N => loopBlock M)
        (fun i => (x i : ℂ) + Complex.I * (imaginaryShift M μ₀ i : ℂ)) - schur M := by
  let A := loopBlock M
  let b := A⁻¹ *ᵥ externalCol M
  have hAb : A *ᵥ b = externalCol M := by
    rw [show b = A⁻¹ *ᵥ externalCol M from rfl, mulVec_mulVec,
      mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec]
  have hForm : formValue (momentumGram μ₀ x) M =
      ∑ μ, formValue (vecMulVec (momentumCoordinates μ₀ x · μ) (momentumCoordinates μ₀ x · μ)) M :=
          by
    simp only [formValue, LinearMap.coe_mk, AddHom.coe_mk, momentumGram, complexMomentumGram,
      momentumCoordinates, Matrix.of_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hShift (μ : Fin N) : sdModelGaussianQuadratic A
      (fun i => (x (i, μ) : ℂ) + Complex.I * (imaginaryShift M μ₀ (i, μ) : ℂ)) =
      sdModelGaussianQuadratic A (fun i => (x (i, μ) : ℂ)) +
        if μ = μ₀ then 2 * Complex.I * (∑ i, (externalCol M i : ℂ) * (x (i, μ) : ℂ)) -
          ((externalCol M ⬝ᵥ b : ℝ) : ℂ) else 0 := by
    by_cases hh : μ = μ₀
    · subst μ
      simp only [imaginaryShift, ite_true]
      change sdModelGaussianQuadratic A (fun i => (x (i, μ₀) : ℂ) + Complex.I * (b i : ℂ)) = _
      have hAs : A.IsSymm := hM.submatrix Fin.castSucc
      rw [quadratic_imag_shift A hAs (fun i => x (i, μ₀)) b, hAb, dotProduct_comm b]
      simp only [sdModelGaussianQuadratic, dotProduct, mulVec, Complex.ofReal_sum,
          Complex.ofReal_mul,
        Finset.mul_sum]
      have h1 : (∑ i, ∑ j, (x (i, μ₀) : ℂ) * ((A i j : ℂ) * x (j, μ₀))) =
          ∑ i, ∑ j, (A i j : ℂ) * x (i, μ₀) * x (j, μ₀) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (∑ i : Fin L, (x (i, μ₀) : ℂ) * externalCol M i) =
          ∑ i : Fin L, (externalCol M i : ℂ) * x (i, μ₀) := by
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [h1]
      simp_rw [← Finset.mul_sum]
      rw [h2]
      ring
    · simp [imaginaryShift, hh]
  simp only [hForm, momentumCoordinates, complexMomentumCoordinates, formValue_component M hM,
    complexQuadratic_block]
  change _ = (∑ μ, sdModelGaussianQuadratic A
    (fun i => (x (i, μ) : ℂ) + Complex.I * (imaginaryShift M μ₀ (i, μ) : ℂ))) - _
  simp only [hShift, Finset.sum_add_distrib, Pi.single_apply, ite_mul, mul_ite, ite_pow, I_sq,
    zero_mul, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, schur, externalCol, b, A]
  push_cast
  unfold externalCol
  ring

/-- A host variable evaluated on the complex on-shell momenta. -/
def complexHostLine {K : ℕ} (E : GaussForm L K) (μ₀ : Fin N) (b : Fin K)
    (x : Fin L × Fin N → ℂ) : ℂ :=
  formValue (complexMomentumGram μ₀ x) (E.B b) + (E.m b : ℂ)

/-- A host variable on the real integration contour. -/
def hostLine {K : ℕ} (E : GaussForm L K) (μ₀ : Fin N) (b : Fin K)
    (x : Fin L × Fin N → ℝ) : ℂ :=
  complexHostLine E μ₀ b (fun i => (x i : ℂ))

/-- The exponent of the Laplace kernel is the shifted quadratic form plus its Schur term. -/
private theorem hostExponent {K : ℕ} (E : GaussForm L K) (hE : ∀ b, (E.B b).IsSymm)
    (μ₀ : Fin N) (y : Fin K → ℝ) (hy : (loopBlock (E.Q y)).PosDef) (x : Fin L × Fin N → ℝ) :
    (∑ b, (y b : ℂ) * hostLine E μ₀ b x) =
      sdModelGaussianQuadratic (blockDiagonal fun _ : Fin N => loopBlock (E.Q y))
        (fun i => (x i : ℂ) + Complex.I * (imaginaryShift (E.Q y) μ₀ i : ℂ)) +
      ((∑ b, y b * E.m b) - schur (E.Q y) : ℝ) := by
  simp only [hostLine, complexHostLine, mul_add, Finset.sum_add_distrib,
    ← ofReal_mul, ← ofReal_sum]
  have hSum : (∑ b, (y b : ℂ) * formValue (complexMomentumGram μ₀ (fun i => (x i : ℂ))) (E.B b)) =
      formValue (momentumGram μ₀ x) (E.Q y) := by
    simp only [GaussForm.Q, momentumGram, map_sum, map_smul, Complex.real_smul]
  rw [hSum, formValue_complete_square _ (GaussForm.isSymm_Q_of_symm hE y) hy]
  push_cast
  ring

/-- The scalar host Laplace integral in an even dimension, before normalizing the loop measure. -/
theorem integral_exp_host {K : ℕ} (E : GaussForm L K) (hE : ∀ b, (E.B b).IsSymm)
    (m : ℕ) (μ₀ : Fin (2 * m)) (y : Fin K → ℝ) (hy : (loopBlock (E.Q y)).PosDef) :
    (∫ x, clap (hostLine E μ₀) y x) =
      ((Real.sqrt Real.pi) ^ (L * (2 * m)) : ℝ) * (E.gauss (2 * m) (-1) y : ℂ) := by
  let A := loopBlock (E.Q y)
  let B := blockDiagonal fun _ : Fin (2 * m) => A
  let b := imaginaryShift (E.Q y) μ₀
  have hB : B.PosDef := posDef_blockDiagonal_loopWick hy
  have hShift := sdModel_integral_gaussian_translate hB (1 : MvPolynomial (Fin L × Fin (2 * m)) ℂ)
    b Complex.I
  simp only [map_one, one_mul] at hShift
  simp only [clap, hostExponent E hE μ₀ y hy, neg_add, exp_add, integral_mul_const]
  change (∫ x : Fin L × Fin (2 * m) → ℝ, exp (-sdModelGaussianQuadratic B
    (fun i => (x i : ℂ) + Complex.I * (b i : ℂ)))) * _ = _
  rw [hShift, integral_centered_gauss hB]
  have hDet : B.det = A.det ^ (2 * m) := by simp [B, det_blockDiagonal]
  have hSqrt : Real.sqrt B.det = A.det ^ m := by
    rw [hDet, mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg hy.det_pos.le _)]
  have hPower : A.det ^ (-(2 * (m : ℝ)) / 2) = (A.det ^ m)⁻¹ := by
    rw [show -(2 * (m : ℝ)) / 2 = -(m : ℝ) by ring, Real.rpow_neg hy.det_pos.le,
      Real.rpow_natCast]
  have hExp : -((∑ j, y j * E.m j) - schur (E.Q y)) =
      -(∑ j, y j * E.m j) - (-1) * schur (E.Q y) := by ring
  simp only [hSqrt, Fintype.card_prod, Fintype.card_fin, GaussForm.gauss,
    ← ofReal_neg, ← ofReal_exp]
  rw [hPower, hExp]
  push_cast
  ring

/-- An entrywise bound on the quadratic form of a matrix perturbation. -/
private theorem quadratic_le_entryNorm {ι : Type} [Fintype ι] (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ B *ᵥ x ≤ (∑ i, ∑ j, |B i j|) * ‖x‖ ^ 2 := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc
    _ ≤ |x i * (B i j * x j)| := le_abs_self _
    _ = |B i j| * (‖x i‖ * ‖x j‖) := by simp only [abs_mul, Real.norm_eq_abs]; ring
    _ ≤ _ := by
      have hx := mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm x j) (norm_nonneg (x j))
        (norm_nonneg x)
      exact mul_le_mul_of_nonneg_left (by simpa only [pow_two] using hx) (abs_nonneg _)

/-- Positivity of the loop form persists under small perturbations of the parameters. -/
private theorem isOpen_hostPosDef {K : ℕ} (E : GaussForm L K) (hE : ∀ b, (E.B b).IsSymm) :
    IsOpen {y : Fin K → ℝ | (loopBlock (E.Q y)).PosDef} := by
  refine isOpen_iff_eventually.2 fun y hy => ?_
  obtain ⟨c, hc, hBound⟩ := loopWick_quadratic_coercive hy
  let f (z : Fin K → ℝ) := ∑ i : Fin L, ∑ j : Fin L,
    |loopBlock (E.Q y) i j - loopBlock (E.Q z) i j|
  have hf : Continuous f := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.sub (E.contDiff_Q i.castSucc j.castSucc).continuous).abs
  have hy0 : f y = 0 := by simp [f]
  have hClose : ∀ᶠ z in 𝓝 y, f z < c :=
      hf.continuousAt.eventually_lt continuousAt_const (by rwa [hy0])
  filter_upwards [hClose] with z hz
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact ((GaussForm.isSymm_Q_of_symm hE z).submatrix Fin.castSucc).eq
  · have hdiff := quadratic_le_entryNorm (loopBlock (E.Q y) - loopBlock (E.Q z)) x
    simp only [sub_mulVec, dotProduct_sub] at hdiff
    rw [star_trivial]
    change _ ≤ f z * ‖x‖ ^ 2 at hdiff
    have hstrict := mul_lt_mul_of_pos_right hz (sq_pos_of_pos (norm_pos_iff.2 hx))
    linarith only [hBound x, hstrict, hdiff]

/-- Each host variable is a complex polynomial in the real integration coordinates. -/
private theorem hostLine_isPolynomial {K : ℕ} (E : GaussForm L K) (μ₀ : Fin N) :
    ∃ p : Fin K → MvPolynomial (Fin L × Fin N) ℂ,
      ∀ b x, eval x (p b) = complexHostLine E μ₀ b x := by
  let a (i : Fin (L + 1)) (μ : Fin N) : MvPolynomial (Fin L × Fin N) ℂ :=
    (Fin.snoc (fun r => X (r, μ)) (C ((Pi.single μ₀ Complex.I : Fin N → ℂ) μ)) :
      Fin (L + 1) → MvPolynomial (Fin L × Fin N) ℂ) i
  have ha (x : Fin L × Fin N → ℂ) (i : Fin (L + 1)) (μ : Fin N) :
      eval x (a i μ) = complexMomentumCoordinates μ₀ x i μ := by
    induction i using Fin.lastCases <;> simp [a, complexMomentumCoordinates]
  refine ⟨fun b => (∑ i, ∑ j, C (E.B b i j : ℂ) * (∑ μ, a i μ * a j μ)) + C (E.m b : ℂ), ?_⟩
  intro b x
  simp [complexHostLine, formValue, complexMomentumGram, ha]

/-- A polynomial radius controls every variable and every inserted power on the host domain. -/
private theorem hostLine_integrablePowers {K : ℕ} (E : GaussForm L K)
    (hE : ∀ b, (E.B b).IsSymm) (μ₀ : Fin N) :
    ∃ ρ : (Fin L × Fin N → ℝ) → ℝ,
      (∀ b, AEStronglyMeasurable (hostLine E μ₀ b) volume) ∧
      (∀ b x, ‖hostLine E μ₀ b x‖ ≤ ρ x) ∧
      ∀ y, (loopBlock (E.Q y)).PosDef → ∀ k : ℕ,
        Integrable (fun x => ρ x ^ k * ‖clap (hostLine E μ₀) y x‖) := by
  obtain ⟨p, hpC⟩ := hostLine_isPolynomial E μ₀
  have hpt (b : Fin K) (x : Fin L × Fin N → ℝ) :
      eval (fun i => (x i : ℂ)) (p b) = hostLine E μ₀ b x := hpC b _
  let a (b : Fin K) : ℝ := ∑ e ∈ (p b).support, ‖(p b).coeff e‖
  let D : ℕ := ∑ b, (p b).totalDegree
  let M : ℝ := ∑ b, a b
  let ρ (x : Fin L × Fin N → ℝ) := M * (max 1 ‖x‖) ^ D
  have ha (b : Fin K) : 0 ≤ a b := by positivity
  have hM : 0 ≤ M := Finset.sum_nonneg fun b _ => ha b
  have hm (b : Fin K) : Continuous (hostLine E μ₀ b) := by
    change Continuous (fun x => hostLine E μ₀ b x)
    simp_rw [← hpt b, eval_eq]
    fun_prop
  refine ⟨ρ, fun b => (hm b).aestronglyMeasurable, fun b x => ?_, fun y hy k => ?_⟩
  · rw [← hpt b x]
    refine (norm_eval_le_loopWick (p b) (le_max_left 1 ‖x‖) (fun i => ?_)).trans ?_
    · rw [norm_real]
      exact (norm_le_pi_norm x i).trans (le_max_right _ _)
    · exact mul_le_mul (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ b))
        (pow_le_pow_right₀ (le_max_left _ _) (Finset.single_le_sum
          (fun i _ => Nat.zero_le (p i).totalDegree) (Finset.mem_univ b))) (by positivity) hM
  · let B := blockDiagonal (fun _ : Fin N => loopBlock (E.Q y))
    let b := imaginaryShift (E.Q y) μ₀
    let q (x : Fin L × Fin N → ℝ) : ℂ := ∑ j, (y j : ℂ) * hostLine E μ₀ j x
    have hB : B.PosDef := posDef_blockDiagonal_loopWick hy
    have hHalf := PosDef.of_dotProduct_mulVec_pos
      (M := (1 / 2 : ℝ) • B) (hB.1.smul (by simp [IsSelfAdjoint])) (fun x hx => by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact mul_pos (by norm_num) (hB.dotProduct_mulVec_pos hx))
    have hρ : Continuous fun x => (ρ x ^ k : ℂ) := by dsimp [ρ]; fun_prop
    have hq : Continuous q := continuous_finsetSum _ fun j _ => continuous_const.mul (hm j)
    let C₀ := 2 * (b ⬝ᵥ B *ᵥ b) - ((∑ j, y j * E.m j) - schur (E.Q y))
    have h := sdModel_integrable_mul_gaussian_of_growth hHalf (D * k) (pow_nonneg hM k) C₀
      hρ.measurable hq.measurable (fun x => by
        rw [← ofReal_pow, norm_real, Real.norm_of_nonneg (show 0 ≤
            ρ x ^ k by dsimp [ρ]; positivity)]
        simp [ρ, mul_pow, pow_mul]) (fun x => by
        have hl := sdModel_gaussian_translate_lower hB x b Complex.I (by simp : ‖Complex.I‖ ≤ 1)
        dsimp only [q]
        rw [hostExponent E hE μ₀ y hy, add_re, ofReal_re]
        change _ - C₀ ≤ _
        simp only [C₀, one_pow, mul_one] at hl ⊢
        linarith only [hl])
    have hNorm (x : Fin L × Fin N → ℝ) : ‖ρ x ^ k‖ = ρ x ^ k :=
      Real.norm_of_nonneg (by dsimp [ρ]; positivity)
    simpa only [clap, q, norm_mul, ← ofReal_pow, norm_real, hNorm] using h.norm

/-- Polynomial insertions into the normalized Gaussian give the corresponding momentum integral. -/
theorem integral_host_insPoly {K : ℕ} (E : GaussForm L K) (hE : ∀ b, (E.B b).IsSymm)
    (m : ℕ) (μ₀ : Fin (2 * m)) (y : Fin K → ℝ) (hy : (loopBlock (E.Q y)).PosDef)
    (q : MvPolynomial (Fin K) ℝ) :
    ((Real.sqrt Real.pi) ^ (L * (2 * m)) : ℝ) *
      insPoly (fun y => (E.gauss (2 * m) (-1) y : ℂ)) y q =
    ∫ x, q.aeval (fun b => hostLine E μ₀ b x) * clap (hostLine E μ₀) y x := by
  let r : ℂ := ((Real.sqrt Real.pi) ^ (L * (2 * m)) : ℝ)
  let g (y : Fin K → ℝ) := (E.gauss (2 * m) (-1) y : ℂ)
  let Ω := {y : Fin K → ℝ | (loopBlock (E.Q y)).PosDef}
  have hOpen : IsOpen Ω := isOpen_hostPosDef E hE
  obtain ⟨ρ, hMeas, hρ, hInt⟩ := hostLine_integrablePowers E hE μ₀
  rw [← clap_insPoly (P := Ω) hOpen hMeas hρ (fun y hy => hInt y hy) q hy]
  change r * insPoly g y q = _
  simp only [insPoly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hEq := GaussForm.insPow_congr hOpen (fun z hz => integral_exp_host E hE m μ₀ z hz)
    (fun b => α b) hy
  rw [hEq]
  change _ = _ * insPow _ (fun z => r * g z) y
  rw [GaussForm.insPow_const_mul]
  ring

/-- Translate each variable in a multivariate polynomial by a fixed complex amount. -/
private def translatePoly {ι : Type} (u : ι → ℂ) (P : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  eval₂Hom C (fun i => X i + C (u i)) P

private theorem eval_translatePoly {ι : Type} (u x : ι → ℂ) (P : MvPolynomial ι ℂ) :
    eval x (translatePoly u P) = eval (fun i => x i + u i) P := by
  rw [translatePoly, map_eval₂Hom]
  have h : (eval x).comp C = RingHom.id ℂ := by ext z; exact eval_C z
  rw [h]
  exact eval₂Hom_congr rfl (funext fun i => by rw [map_add, eval_X, eval_C]) rfl

/-- The polynomial obtained by substituting polynomial expressions for all the host variables. -/
private theorem eval_host_substitution {ι : Type} {K : ℕ} (p : Fin K → MvPolynomial ι ℂ)
    (q : MvPolynomial (Fin K) ℝ) (x : ι → ℂ) :
    eval x (eval₂Hom (C.comp Complex.ofRealHom) p q) =
      q.aeval (fun b => eval x (p b)) := by
  rw [map_eval₂Hom]
  apply eval₂Hom_congr ?_ rfl rfl
  ext z
  exact eval_C _

/-- Translation transfers a fixed-contour polynomial to the centered Gaussian. -/
private theorem integral_translatePoly {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (P : MvPolynomial ι ℂ) (u : ι → ℝ) :
    (∫ x : ι → ℝ, eval (fun i => (x i : ℂ)) P *
      exp (-sdModelGaussianQuadratic A (fun i => (x i : ℂ) + Complex.I * (u i : ℂ)))) =
      ∫ x : ι → ℝ, eval (fun i => (x i : ℂ) - Complex.I * (u i : ℂ)) P *
        exp (-sdModelGaussianQuadratic A (fun i => (x i : ℂ))) := by
  have h := sdModel_integral_gaussian_translate hA (translatePoly (fun i => -(Complex.I * (u i :
      ℂ))) P)
    u Complex.I
  simpa only [eval_translatePoly, ← sub_eq_add_neg, add_sub_cancel_right] using h

/-- Shift the contour to the centered Gaussian after inserting a polynomial. -/
theorem integral_host_insPoly_centered {K : ℕ} (E : GaussForm L K)
    (hE : ∀ b, (E.B b).IsSymm) (m : ℕ) (μ₀ : Fin (2 * m)) (y : Fin K → ℝ)
    (hy : (loopBlock (E.Q y)).PosDef) (q : MvPolynomial (Fin K) ℝ) :
    ((Real.sqrt Real.pi) ^ (L * (2 * m)) : ℝ) *
      insPoly (fun y => (E.gauss (2 * m) (-1) y : ℂ)) y q =
    (∫ x : Fin L × Fin (2 * m) → ℝ,
      q.aeval (fun b => complexHostLine E μ₀ b
        (fun i => (x i : ℂ) - Complex.I * (imaginaryShift (E.Q y) μ₀ i : ℂ))) *
      exp (-sdModelGaussianQuadratic (blockDiagonal fun _ : Fin (2 * m) => loopBlock (E.Q y))
        (fun i => (x i : ℂ)))) * exp (-(((∑ b, y b * E.m b) - schur (E.Q y) : ℝ) : ℂ)) := by
  rw [integral_host_insPoly E hE m μ₀ y hy]
  let A := blockDiagonal fun _ : Fin (2 * m) => loopBlock (E.Q y)
  let u := imaginaryShift (E.Q y) μ₀
  let v₀ : ℂ := (((∑ b, y b * E.m b) - schur (E.Q y) : ℝ) : ℂ)
  obtain ⟨p, hpt⟩ := hostLine_isPolynomial E μ₀
  let P := eval₂Hom (C.comp Complex.ofRealHom) p q
  have hP (x : Fin L × Fin (2 * m) → ℂ) : eval x P = q.aeval (fun b => complexHostLine E μ₀ b x) :=
      by
    rw [eval_host_substitution, funext fun b => hpt b x]
  have hA : A.PosDef := posDef_blockDiagonal_loopWick hy
  have hShift := integral_translatePoly hA P u
  simp only [hP] at hShift
  have hk (x : Fin L × Fin (2 * m) → ℝ) : clap (hostLine E μ₀) y x =
      exp (-sdModelGaussianQuadratic A (fun i => (x i : ℂ) + Complex.I * (u i : ℂ))) * exp (-v₀) :=
          by
    rw [clap, hostExponent E hE μ₀ y hy, neg_add, exp_add]
  simp_rw [hk, ← mul_assoc, integral_mul_const]
  exact congrArg (fun z : ℂ => z * exp (-v₀)) hShift

end GaussianIntegral

section Involutions

variable {ι R : Type} [Fintype ι] [LinearOrder ι] [CommSemiring R]

/-- Involutions fixing every position outside `S`. -/
def involutionsOn (S : Finset ι) : Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter fun σ => Function.Involutive σ ∧ ∀ i ∉ S, σ i = i

/-- A permutation is in the set exactly if it is an involution that moves only elements of `S`. -/
theorem mem_involutionsOn {S : Finset ι} {σ : Equiv.Perm ι} :
    σ ∈ involutionsOn S ↔ Function.Involutive σ ∧ ∀ i ∉ S, σ i = i := by
  classical
  simp [involutionsOn]

/-- The image of a position in `S` under an involution of `S` is again in `S`. -/
private theorem involutionsOn_mapsTo {S : Finset ι} {σ : Equiv.Perm ι}
    (hσ : σ ∈ involutionsOn S) {i : ι} (hi : i ∈ S) : σ i ∈ S := by
  by_contra hh
  obtain ⟨hinv, hfix⟩ := mem_involutionsOn.mp hσ
  exact hh ((hinv i).symm.trans (hfix (σ i) hh) ▸ hi)

omit [Fintype ι] in

/-- Changing a transposition into two fixed points preserves all other entries. -/
private theorem swap_mul_off {σ : Equiv.Perm ι} {e f : ι}
    (h : (σ e = e ∧ σ f = f) ∨ (σ e = f ∧ σ f = e)) {i : ι} (hie : i ≠ e) (hif : i ≠ f) :
    (Equiv.swap e f * σ) i = σ i := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  · intro hh
    exact h.elim (fun h => hie (σ.injective (hh.trans h.1.symm)))
      (fun h => hif (σ.injective (hh.trans h.2.symm)))
  · intro hh
    exact h.elim (fun h => hif (σ.injective (hh.trans h.2.symm)))
      (fun h => hie (σ.injective (hh.trans h.1.symm)))

omit [Fintype ι] in

/-- Toggling a transposition preserves the involution equation when its two positions are invariant.
-/
private theorem involutive_swap_mul {σ : Equiv.Perm ι} {e f : ι}
    (hσ : Function.Involutive σ) (h : (σ e = e ∧ σ f = f) ∨ (σ e = f ∧ σ f = e)) :
    Function.Involutive (Equiv.swap e f * σ) := by
  have hout (i : ι) (hie : i ≠ e) (hif : i ≠ f) : (Equiv.swap e f * σ) i = σ i :=
    swap_mul_off h hie hif
  intro i
  by_cases hie : i = e
  · subst i
    rcases h with h | h <;> simp [Equiv.Perm.mul_apply, h.1, h.2]
  by_cases hif : i = f
  · subst i
    rcases h with h | h <;> simp [Equiv.Perm.mul_apply, h.1, h.2]
  have hiσe : σ i ≠ e := fun h' => by
    have hh := congrArg σ h'
    rw [hσ i] at hh
    exact h.elim (fun h => hie (hh.trans h.1)) (fun h => hif (hh.trans h.1))
  have hiσf : σ i ≠ f := fun h' => by
    have hh := congrArg σ h'
    rw [hσ i] at hh
    exact h.elim (fun h => hif (hh.trans h.2)) (fun h => hie (hh.trans h.2))
  rw [hout i hie hif, hout (σ i) hiσe hiσf, hσ i]

/-- Removing the pair `(e,f)` gives an involution supported on the complement of the pair. -/
private theorem remove_transposition {S : Finset ι} {σ : Equiv.Perm ι} {e f : ι}
    (hσ : σ ∈ involutionsOn S) (h : σ e = f) :
    Equiv.swap e f * σ ∈ involutionsOn ((S.erase e).erase f) := by
  obtain ⟨hi, hfix⟩ := mem_involutionsOn.1 hσ
  have hf : σ f = e := by simpa only [h] using hi e
  refine mem_involutionsOn.2 ⟨involutive_swap_mul hi (Or.inr ⟨h, hf⟩), fun i hi' => ?_⟩
  by_cases hie : i = e
  · subst i; simp [Equiv.Perm.mul_apply, h]
  by_cases hif : i = f
  · subst i; simp [Equiv.Perm.mul_apply, hf]
  rw [swap_mul_off (Or.inr ⟨h, hf⟩) hie hif]
  exact hfix i (fun hs => hi' (Finset.mem_erase.2 ⟨hif, Finset.mem_erase.2 ⟨hie, hs⟩⟩))

/-- Adding the pair `(e,f)` to an involution fixing those positions. -/
private theorem add_transposition {S : Finset ι} {σ : Equiv.Perm ι} {e f : ι}
    (hσ : σ ∈ involutionsOn ((S.erase e).erase f)) (he : e ∈ S) (hf : f ∈ S) :
    Equiv.swap e f * σ ∈ involutionsOn S ∧ (Equiv.swap e f * σ) e = f := by
  obtain ⟨hi, hfix⟩ := mem_involutionsOn.1 hσ
  have hse := hfix e (by simp)
  have hsf := hfix f (by simp)
  refine ⟨mem_involutionsOn.2 ⟨involutive_swap_mul hi (Or.inl ⟨hse, hsf⟩), fun i hi' => ?_⟩,
    by simp [Equiv.Perm.mul_apply, hse]⟩
  have hie : i ≠ e := fun h => hi' (h.symm ▸ he)
  have hif : i ≠ f := fun h => hi' (h.symm ▸ hf)
  rw [swap_mul_off (Or.inl ⟨hse, hsf⟩) hie hif]
  exact hfix i (fun h => hi' (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2)

/-- Each fixed point contributes its mean and each transposition contributes its covariance once. -/
def wickWeight (S : Finset ι) (m : ι → R) (c : ι → ι → R) (σ : Equiv.Perm ι) : R :=
  ∏ i ∈ S, if σ i = i then m i else if i < σ i then c i (σ i) else 1

/-- The sum of the weights of involutions supported on the selected positions. -/
def wickSum (S : Finset ι) (m : ι → R) (c : ι → ι → R) : R :=
  ∑ σ ∈ involutionsOn S, wickWeight S m c σ

omit [Fintype ι] in

/-- The weight after taking out a transposition. -/
private theorem wickWeight_transposition {S : Finset ι} {m : ι → R} {c : ι → ι → R}
    (hc : ∀ i j, c i j = c j i) {σ : Equiv.Perm ι} {e f : ι} (he : e ∈ S)
    (hf : f ∈ S.erase e) (h : σ e = f) (hf' : σ f = e) :
    wickWeight S m c σ = c e f * wickWeight ((S.erase e).erase f) m c (Equiv.swap e f * σ) := by
  have hne := (Finset.mem_erase.1 hf).1
  unfold wickWeight
  rw [← Finset.mul_prod_erase S _ he, ← Finset.mul_prod_erase (S.erase e) _ hf, ← mul_assoc]
  congr 1
  · rcases lt_or_gt_of_ne hne.symm with hl | hl <;>
      simp [h, hf', hne, hne.symm, hl, not_lt_of_gt hl, hc f e]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hif := (Finset.mem_erase.1 hi).1
    have hie := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
    rw [swap_mul_off (Or.inr ⟨h, hf'⟩) hie hif]

/-- Wick's recurrence partitions the involutions according to the partner of `e`. -/
private theorem wickSum_recurrence {S : Finset ι} {m : ι → R} {c : ι → ι → R}
    (hc : ∀ i j, c i j = c j i) {e : ι} (he : e ∈ S) :
    wickSum S m c = m e * wickSum (S.erase e) m c +
      ∑ f ∈ S.erase e, c e f * wickSum ((S.erase e).erase f) m c := by
  classical
  unfold wickSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm ι => σ e)
    (t := S) (fun σ hσ => involutionsOn_mapsTo hσ he) (wickWeight S m c),
    ← Finset.add_sum_erase _ _ he]
  congr 1
  · have hs : (involutionsOn S).filter (fun σ => σ e = e) = involutionsOn (S.erase e) := by
      ext σ
      simp only [Finset.mem_filter, mem_involutionsOn, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hi, hσ⟩, h⟩
        refine ⟨hi, fun i hi' => ?_⟩
        by_cases hie : i = e
        · simpa only [hie] using h
        · exact hσ i (fun hi => hi' ⟨hie, hi⟩)
      · rintro ⟨hi, hσ⟩
        exact ⟨⟨hi, fun i hi' => hσ i (fun h => hi' h.2)⟩, hσ e (fun h => h.1 rfl)⟩
    rw [hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hh := (mem_involutionsOn.1 hσ).2 e (by simp)
    rw [wickWeight, ← Finset.mul_prod_erase S _ he]
    simp [hh, wickWeight]
  · refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun σ _ => Equiv.swap e f * σ) (fun σ _ => Equiv.swap e f *
        σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      exact remove_transposition (Finset.mem_filter.1 hσ).1 (Finset.mem_filter.1 hσ).2
    · intro σ hσ
      exact Finset.mem_filter.2 (add_transposition hσ he (Finset.mem_erase.1 hf).2)
    · intro σ _; exact Equiv.swap_smul_self_smul e f σ
    · intro σ _; exact Equiv.swap_smul_self_smul e f σ
    · intro σ hσ
      obtain ⟨hs, hh⟩ := Finset.mem_filter.1 hσ
      have hh' := (mem_involutionsOn.1 hs).1 e
      rw [hh] at hh'
      exact wickWeight_transposition hc he hf hh hh'

end Involutions

section GaussianMoments

open Complex Filter MeasureTheory QED.ChainProof.SetDModel QED.Integration.LoopWick

open scoped Topology

variable {ι J : Type} [Fintype ι]

/-- The unnormalized centered Gaussian density. -/
def centeredDensity (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℂ :=
  exp (-((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ))

/-- A polynomial multiplied by a positive definite Gaussian is integrable. -/
theorem integrable_poly_gaussian {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (P : MvPolynomial ι ℂ) : Integrable (fun x => eval (fun i => (x i : ℂ)) P *
        centeredDensity A x) := by
  have hP : Continuous fun x : ι → ℝ => eval (fun i => (x i : ℂ)) P := by
    simp only [eval_eq]
    fun_prop
  have hQ : Continuous fun x : ι → ℝ => x ⬝ᵥ A *ᵥ x := by
    simp only [dotProduct, mulVec]
    fun_prop
  refine sdModel_integrable_mul_gaussian_of_growth hA P.totalDegree
    (M := ∑ e ∈ P.support, ‖P.coeff e‖) (Finset.sum_nonneg fun _ _ => norm_nonneg _) 0 hP.measurable
    (continuous_ofReal.comp hQ).measurable (fun x => ?_) (fun x => by simp)
  exact norm_eval_le_loopWick P (le_max_left _ _) fun i => by
    rw [norm_real]
    exact (norm_le_pi_norm x i).trans (le_max_right _ _)

/-- A polynomial times a Gaussian vanishes at either end of a nonconstant line. -/
private theorem tendsto_poly_gaussian_line {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (P : MvPolynomial ι ℂ) (x v : ι → ℝ) (hv : v ≠ 0) {l : Filter ℝ}
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => eval (fun i => ((x + t • v) i : ℂ)) P * centeredDensity A (x + t • v))
      l (𝓝 0) := by
  obtain ⟨c, hc, hco⟩ := loopWick_quadratic_coercive hA
  let r (t : ℝ) := ‖x + t • v‖
  have hNorm : Tendsto r l atTop := by
    refine tendsto_atTop.2 fun B => ?_
    have hvn := norm_pos_iff.mpr hv
    filter_upwards [hl.eventually_ge_atTop ((B + ‖x‖) / ‖v‖)] with t ht
    have h := norm_sub_le (x + t • v) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    have hmul := (div_le_iff₀ hvn).mp ht
    exact (le_sub_iff_add_le.2 hmul).trans (sub_le_iff_le_add.2 h)
  let M : ℝ := ∑ e ∈ P.support, ‖P.coeff e‖
  have hLim : Tendsto (fun u : ℝ => u ^ P.totalDegree * Real.exp (-c * u ^ 2)) atTop (𝓝 0) := by
    simp_rw [← Real.rpow_natCast _ P.totalDegree]
    exact (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hc _).tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun t => M * (r t ^ P.totalDegree * Real.exp (-c * r t ^ 2))) ?_
    (by simpa only [Function.comp_apply, mul_zero] using (hLim.comp hNorm).const_mul M)
  filter_upwards [hNorm.eventually_ge_atTop 1] with t ht
  rw [norm_mul, centeredDensity, norm_exp, neg_re, ofReal_re, ← mul_assoc]
  have hpt := norm_eval_le_loopWick P ht (fun i => by rw [norm_real]; exact norm_le_pi_norm _ i)
  refine mul_le_mul hpt (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le ?_
  · linarith only [hco (x + t • v)]
  · positivity

/-- A complex affine function of the real integration variables, represented as a polynomial. -/
def affinePolynomial (m : ℂ) (a : ι → ℝ) : MvPolynomial ι ℂ :=
  C m + ∑ i, C (a i : ℂ) * X i

/-- The value of the polynomial is the affine function. -/
theorem eval_affinePolynomial (m : ℂ) (a x : ι → ℝ) :
    eval (fun i => (x i : ℂ)) (affinePolynomial m a) = m + ((a ⬝ᵥ x : ℝ) : ℂ) := by
  simp [affinePolynomial, dotProduct]

/-- An unnormalized moment of finitely many affine functions. -/
def affineMoment (A : Matrix ι ι ℝ) (m : J → ℂ) (a : J → ι → ℝ) (S : Finset J) : ℂ :=
  ∫ x, (∏ i ∈ S, (m i + ((a i ⬝ᵥ x : ℝ) : ℂ))) * centeredDensity A x

/-- The derivative of the centered density under real translation. -/
private theorem deriv_centeredDensity {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => centeredDensity A (x + u • v))
      (-(2 * (((A *ᵥ v) ⬝ᵥ (x + t • v) : ℝ) : ℂ)) * centeredDensity A (x + t • v)) t := by
  have hQ (u : ℝ) : (x + u • v : ι → ℝ) ⬝ᵥ A *ᵥ (x + u • v) =
      (x ⬝ᵥ A *ᵥ x) + 2 * u * (x ⬝ᵥ A *ᵥ v) + u ^ 2 * (v ⬝ᵥ A *ᵥ v) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, dotProduct_mulVec_comm_of_isSymm hA v x]
    ring
  have hD := ((((hasDerivAt_id t).const_mul 2).mul_const (x ⬝ᵥ A *ᵥ v)).const_add (x ⬝ᵥ A *ᵥ x)).add
    (((hasDerivAt_id t).pow 2).mul_const (v ⬝ᵥ A *ᵥ v))
  have hDeriv : HasDerivAt (fun u : ℝ => (x + u • v : ι → ℝ) ⬝ᵥ A *ᵥ (x + u • v))
      (2 * ((A *ᵥ v) ⬝ᵥ (x + t • v))) t := by
    refine (hD.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    · rw [dotProduct_comm (A *ᵥ v), add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp only [id]
      push_cast
      ring
    · exact hQ u
  simpa only [centeredDensity, ofReal_mul, ofReal_ofNat, Pi.neg_apply,
      mul_comm] using hDeriv.ofReal_comp.neg.cexp

/-- Integration by parts pairs a selected affine function with each of the remaining functions. -/
private theorem affineMoment_recurrence [DecidableEq ι] [DecidableEq J]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (m : J → ℂ) (a : J → ι → ℝ) (S : Finset J)
    {e : J} (he : e ∈ S) :
    affineMoment A m a S = m e * affineMoment A m a (S.erase e) +
      ∑ f ∈ S.erase e, ((a f ⬝ᵥ A⁻¹ *ᵥ a e : ℝ) : ℂ) / 2 *
          affineMoment A m a ((S.erase e).erase f) := by
  classical
  let T := S.erase e
  let v := A⁻¹ *ᵥ a e
  let f (i : J) (x : ι → ℝ) := m i + ((a i ⬝ᵥ x : ℝ) : ℂ)
  let p (U : Finset J) (x : ι → ℝ) := ∏ i ∈ U, f i x
  let g := centeredDensity A
  let P (U : Finset J) := ∏ i ∈ U, affinePolynomial (m i) (a i)
  have hP (U : Finset J) (x : ι → ℝ) : eval (fun i => (x i : ℂ)) (P U) = p U x := by
    simp [P, p, f, eval_affinePolynomial]
  have hInt (U : Finset J) : Integrable (fun x => p U x * g x) := by
    simpa only [hP] using integrable_poly_gaussian hA (P U)
  let H (x : ι → ℝ) := (∑ i ∈ T, ((a i ⬝ᵥ v : ℝ) : ℂ) * p (T.erase i) x) * g x
  let J₀ (x : ι → ℝ) := ((a e ⬝ᵥ x : ℝ) : ℂ) * p T x * g x
  have hH : Integrable H := by
    simp only [H, Finset.sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun i _ => (hInt _).const_mul _
  have hJ : Integrable J₀ := by
    simpa only [J₀, map_mul, eval_affinePolynomial, zero_add, hP] using
      integrable_poly_gaussian hA (affinePolynomial 0 (a e) * P T)
  have hAv : A *ᵥ v = a e := by
    rw [show v = A⁻¹ *ᵥ a e from rfl, mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit,
        one_mulVec]
  have hD (x : ι → ℝ) (t : ℝ) : HasDerivAt (fun u : ℝ => p T (x + u • v) * g (x + u • v))
      (H (x + t • v) - 2 * J₀ (x + t • v)) t := by
    have hF (i : J) : HasDerivAt (fun u : ℝ => f i (x + u • v)) (a i ⬝ᵥ v : ℝ) t := by
      convert ((((hasDerivAt_id t).mul_const (a i ⬝ᵥ v)).const_add (a i ⬝ᵥ x)).ofReal_comp.const_add
          (m i)) using 1
      all_goals simp [f, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hProd := HasDerivAt.fun_finsetProd (u := T) (fun i _ => hF i)
    have hS : A.IsSymm := by rw [IsSymm,
        ← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq
    refine (hProd.mul (deriv_centeredDensity hS x v t)).congr_deriv ?_
    simp only [H, J₀, hAv, p, g, smul_eq_mul]
    simp_rw [mul_comm (∏ j ∈ T.erase _, f j (x + t • v))]
    ring
  have hCov (i : J) : ((a i ⬝ᵥ v : ℝ) : ℂ) / 2 * affineMoment A m a (T.erase i) =
      (1 / 2) * (((a i ⬝ᵥ v : ℝ) : ℂ) * ∫ x, p (T.erase i) x * g x) := by
    unfold affineMoment
    ring
  have hTerms : (∫ x, J₀ x) = (1 / 2) * ∫ x, H x := by
    by_cases hv : v = 0
    · have h0 : a e = 0 := by rw [← hAv, hv, mulVec_zero]
      simp [H, J₀, hv, h0]
    have hdecay {l : Filter ℝ} (hl : Tendsto (fun u : ℝ => |u|) l atTop) (x : ι → ℝ) :=
      tendsto_poly_gaussian_line hA (P T) x v hv hl
    have hz := integral_eq_zero_of_line_decay_loopWick (F := fun x => p T x * g x) (v := v)
      (hH.sub (hJ.const_mul 2)) (fun x t => hD x t)
      (fun x => by simpa only [hP] using hdecay tendsto_abs_atBot_atTop x)
      (fun x => by simpa only [hP] using hdecay tendsto_abs_atTop_atTop x)
    change (∫ x, H x - 2 * J₀ x) = 0 at hz
    rw [integral_sub hH (hJ.const_mul 2), integral_const_mul, sub_eq_zero] at hz
    linear_combination -(1 / 2 : ℂ) * hz
  have hSplit : affineMoment A m a S = m e * affineMoment A m a T + ∫ x, J₀ x := by
    unfold affineMoment
    simp only [← Finset.mul_prod_erase S _ he, add_mul, J₀, p, f, g, mul_assoc]
    rw [integral_add, integral_const_mul]
    · exact (hInt T).const_mul _
    · simpa only [J₀, mul_assoc] using hJ
  rw [hSplit, hTerms]
  congr 1
  simp only [H, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hInt _).const_mul _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, ← hCov]

/-- Wick's formula for products of affine functions under a centered Gaussian. -/
theorem affineMoment_eq_wickSum [DecidableEq ι] [Fintype J] [LinearOrder J]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (m : J → ℂ) (a : J → ι → ℝ) (S : Finset J) :
    affineMoment A m a S =
      (∫ x, centeredDensity A x) * wickSum S m (fun i j => ((a i ⬝ᵥ A⁻¹ *ᵥ a j : ℝ) : ℂ) / 2) := by
  let c (i j : J) := ((a i ⬝ᵥ A⁻¹ *ᵥ a j : ℝ) : ℂ) / 2
  have hAs : A.IsSymm := by rw [IsSymm,
      ← conjTranspose_eq_transpose_of_trivial]; exact hA.isHermitian.eq
  have hInv : A⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hAs.eq]
  have hc (i j : J) : c i j = c j i := by
    dsimp only [c]
    rw [dotProduct_mulVec_comm_of_isSymm hInv]
  change _ = _ * wickSum S m c
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases hS : S = ∅
  · subst S
    have hEmpty : involutionsOn (∅ : Finset J) = {1} := by
      ext σ
      simp only [mem_involutionsOn, Finset.notMem_empty, not_false_eq_true, true_implies,
        Finset.mem_singleton]
      exact ⟨fun h => Equiv.ext h.2, fun h => by subst σ; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
    simp [affineMoment, wickSum, hEmpty, wickWeight]
  · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hS
    rw [affineMoment_recurrence hA m a S he, wickSum_recurrence hc he]
    rw [ih _ (Finset.erase_ssubset he), mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun f hf => ?_
      rw [ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset f (S.erase e))
        (Finset.erase_ssubset he))]
      change c f e * ((∫ x, centeredDensity A x) * _) = _
      rw [hc f e]
      ring

end GaussianMoments

end

end QED.FourLoop.GroupV.Word

end

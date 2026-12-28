/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import QED.DimReg.GaussPower
import QED.FourLoop.LoopA.LaplacePower
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Estimates for one line with a small parameter

The parameter `x` of one line with the vector `v` changes the quadratic form `A` of the other lines
to `A + x v vᵀ`. If the integral of the other parameters is continuous at `x = 0` with the
exponent `a`, then `T` times the Laplace integral over `x` has a limit for `T → ∞`.

* `det_add_rankOne`, `dot_inv_add_rankOne`: the determinant and the inverse of `A + x v vᵀ`;
* `dot_inv_le`: `vᵀ A⁻¹ v ≤ 1 / x_a + 1 / x_b`, if `v` is a combination of the vectors of two lines
  with the parameters `x_a`, `x_b`;
* `exists_abs_exp_sub_le`: the change of the integrand;
* `exists_laplace_top`: the Laplace integral for large `T`.
-/

public section

open Matrix MeasureTheory Filter Topology Set

namespace QED.FourLoop.LoopA

/-! ### Changes of rank one -/

section RankOne

variable {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}

theorem det_add_rankOne (hA : A.PosDef) (v : Fin L → ℝ) (x : ℝ) :
    (A + x • vecMulVec v v).det = A.det * (1 + x * (v ⬝ᵥ A⁻¹ *ᵥ v)) := by
  rw [← smul_vecMulVec, vecMulVec_eq Unit,
    det_add_replicateCol_mul_replicateRow hA.det_pos.ne'.isUnit]
  congr 1
  rw [det_unique, Matrix.add_apply, one_apply_eq, Matrix.mul_assoc, ← replicateCol_mulVec,
    replicateRow_mul_replicateCol_apply, mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem dot_inv_nonneg (hA : A.PosDef) (v : Fin L → ℝ) : 0 ≤ v ⬝ᵥ A⁻¹ *ᵥ v := by
  simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg v

theorem dot_inv_comm (hA : A.PosDef) (v b : Fin L → ℝ) :
    v ⬝ᵥ A⁻¹ *ᵥ b = b ⬝ᵥ A⁻¹ *ᵥ v := by
  have h : A⁻¹ᵀ = A⁻¹ := by simpa using hA.inv.isHermitian.eq
  rw [dotProduct_comm, ← vecMul_transpose, h, ← dotProduct_mulVec]

theorem dot_inv_add_rankOne (hA : A.PosDef) (v b : Fin L → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    b ⬝ᵥ (A + x • vecMulVec v v)⁻¹ *ᵥ b = b ⬝ᵥ A⁻¹ *ᵥ b -
      x * (v ⬝ᵥ A⁻¹ *ᵥ b) ^ 2 / (1 + x * (v ⬝ᵥ A⁻¹ *ᵥ v)) := by
  have h1 : 0 < 1 + x * (v ⬝ᵥ A⁻¹ *ᵥ v) := by
    have := mul_nonneg hx (dot_inv_nonneg hA v)
    linarith
  have hU : IsUnit A.det := hA.det_pos.ne'.isUnit
  have h2 : IsUnit (A + x • vecMulVec v v).det := by
    rw [det_add_rankOne hA]
    exact (mul_pos hA.det_pos h1).ne'.isUnit
  set t := v ⬝ᵥ A⁻¹ *ᵥ b with ht
  set s := v ⬝ᵥ A⁻¹ *ᵥ v with hs
  have h3 : (A + x • vecMulVec v v)⁻¹ *ᵥ b = A⁻¹ *ᵥ b - (x * t / (1 + x * s)) • A⁻¹ *ᵥ v := by
    have h4 : (A + x • vecMulVec v v) *ᵥ (A⁻¹ *ᵥ b - (x * t / (1 + x * s)) • A⁻¹ *ᵥ v) = b := by
      have h5 (w : Fin L → ℝ) : A *ᵥ (A⁻¹ *ᵥ w) = w := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
      rw [add_mulVec, mulVec_sub, mulVec_smul, h5, h5, smul_mulVec, vecMulVec_mulVec]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct_sub,
        dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [← ht, ← hs]
      field_simp
      ring
    rw [← h4, mulVec_mulVec, nonsing_inv_mul _ h2, one_mulVec, h4]
  rw [h3, dotProduct_sub, dotProduct_smul, dot_inv_comm hA b v, ← ht, smul_eq_mul]
  ring

/-- **The bound by two other lines.** -/
theorem dot_inv_le (hA : A.PosDef) {v a b : Fin L → ℝ} {p q ε δ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hε : |ε| ≤ 1) (hδ : |δ| ≤ 1) (hv : v = ε • a + δ • b)
    (h : ∀ y, p * (a ⬝ᵥ y) ^ 2 + q * (b ⬝ᵥ y) ^ 2 ≤ y ⬝ᵥ A *ᵥ y) :
    v ⬝ᵥ A⁻¹ *ᵥ v ≤ 1 / p + 1 / q := by
  set y := A⁻¹ *ᵥ v with hy
  have h1 : y ⬝ᵥ A *ᵥ y = v ⬝ᵥ y := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ hA.det_pos.ne'.isUnit, one_mulVec, dotProduct_comm]
  have h2 : v ⬝ᵥ y = ε * (a ⬝ᵥ y) + δ * (b ⬝ᵥ y) := by
    rw [hv, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have key (p e z : ℝ) (hp : 0 < p) (he : |e| ≤ 1) : 2 * (e * z) - p * z ^ 2 ≤ 1 / p := by
    have h3 : e ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one e).2 he
    rw [le_div_iff₀ hp]
    nlinarith [sq_nonneg (p * z - e)]
  have h3 := h y
  rw [h1] at h3
  linarith [key p ε (a ⬝ᵥ y) hp hε, key q δ (b ⬝ᵥ y) hq hδ]

end RankOne

/-! ### The change of the integrand -/

private theorem one_sub_exp_le {a z : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hz : 0 ≤ z) :
    1 - Real.exp (-z) ≤ z ^ a := one_sub_exp_neg_le_rpow ha ha1 hz

/-- **The estimate of the change**: the determinant grows by the factor `μ`, and the exponent `S`
lies between `S₀ / μ` and `S₀`. -/
theorem exists_abs_exp_sub_le {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ μ S₀ S : ℝ, 1 ≤ μ → 0 ≤ S₀ → S₀ / μ ≤ S → S ≤ S₀ →
      |(μ ^ 2)⁻¹ * Real.exp (-S) - Real.exp (-S₀)| ≤ C * (μ - 1) ^ a * ((1 + S₀) ^ 2)⁻¹ := by
  obtain ⟨C₁, hC₁, h1⟩ := QED.DimReg.rpow_mul_exp_neg_le (2 + a) (by linarith)
  obtain ⟨C₂, hC₂, h2⟩ := QED.DimReg.rpow_mul_exp_neg_le 2 (by norm_num)
  -- the two weights
  have hb (θ C y : ℝ) (hy : 0 ≤ y) (h : ∀ y : ℝ, 0 ≤ y → y ^ θ * Real.exp (-y) ≤ C) :
      (1 + y) ^ θ * Real.exp (-y) ≤ C * Real.exp 1 := by
    have h3 := h (1 + y) (by linarith)
    rw [neg_add, Real.exp_add] at h3
    have h4 : (1 + y) ^ θ * Real.exp (-y) =
        (1 + y) ^ θ * (Real.exp (-1) * Real.exp (-y)) * Real.exp 1 := by
      rw [show (1 + y) ^ θ * (Real.exp (-1) * Real.exp (-y)) * Real.exp 1 =
        (1 + y) ^ θ * Real.exp (-y) * (Real.exp (-1) * Real.exp 1) by ring, ← Real.exp_add]
      simp
    rw [h4]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  refine ⟨C₁ * Real.exp 1 + 2 * (C₂ * Real.exp 1), by positivity,
    fun μ S₀ S hμ h0 hl hu => ?_⟩
  have hμ0 : 0 < μ := by linarith
  have hw : 0 ≤ μ - 1 := by linarith
  have h1S : 0 < 1 + S₀ := by linarith
  set y := S₀ / μ with hy
  have hy0 : 0 ≤ y := div_nonneg h0 hμ0.le
  have hyS : S₀ = μ * y := by rw [hy]; field_simp
  have hr0 : 0 ≤ (μ - 1) ^ a := Real.rpow_nonneg hw _
  -- the change of the exponent
  have h3 : (μ ^ 2)⁻¹ * (Real.exp (-S) - Real.exp (-S₀)) ≤
      C₁ * Real.exp 1 * (μ - 1) ^ a * ((1 + S₀) ^ 2)⁻¹ := by
    have h4 : Real.exp (-S) - Real.exp (-S₀) ≤ Real.exp (-y) * ((μ - 1) ^ a * y ^ a) := by
      have h5 : Real.exp (-S₀) = Real.exp (-y) * Real.exp (-((μ - 1) * y)) := by
        rw [← Real.exp_add, hyS]
        congr 1
        ring
      have h6 := one_sub_exp_le ha ha1 (mul_nonneg hw hy0)
      rw [Real.mul_rpow hw hy0] at h6
      have h7 : Real.exp (-S) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-y)).le]
    have h5 : y ^ a * Real.exp (-y) ≤ C₁ * Real.exp 1 * ((1 + y) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (hb (2 + a) C₁ y hy0 h1)
      rw [Real.rpow_add (by linarith), Real.rpow_two]
      have h6 : y ^ a ≤ (1 + y) ^ a := Real.rpow_le_rpow hy0 (by linarith) ha
      nlinarith [mul_le_mul_of_nonneg_right h6
        (mul_nonneg (Real.exp_pos (-y)).le (sq_nonneg (1 + y)))]
    have h6 : (μ ^ 2)⁻¹ * ((1 + y) ^ 2)⁻¹ ≤ ((1 + S₀) ^ 2)⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      rw [← mul_pow, hyS]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    calc (μ ^ 2)⁻¹ * (Real.exp (-S) - Real.exp (-S₀))
        ≤ (μ ^ 2)⁻¹ * (Real.exp (-y) * ((μ - 1) ^ a * y ^ a)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (μ ^ 2)⁻¹ * (μ - 1) ^ a * (y ^ a * Real.exp (-y)) := by ring
      _ ≤ (μ ^ 2)⁻¹ * (μ - 1) ^ a * (C₁ * Real.exp 1 * ((1 + y) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = C₁ * Real.exp 1 * (μ - 1) ^ a * ((μ ^ 2)⁻¹ * ((1 + y) ^ 2)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
  -- the change of the determinant
  have h4 : (1 - (μ ^ 2)⁻¹) * Real.exp (-S₀) ≤
      2 * (C₂ * Real.exp 1) * (μ - 1) ^ a * ((1 + S₀) ^ 2)⁻¹ := by
    have h5 : 1 - (μ ^ 2)⁻¹ ≤ 2 * (μ - 1) ^ a := by
      rcases le_total (μ - 1) 1 with h | h
      · have h6 : μ - 1 ≤ (μ - 1) ^ a := by
          rcases hw.eq_or_lt with h7 | h7
          · rw [← h7]
            exact Real.rpow_nonneg le_rfl _
          · simpa using Real.rpow_le_rpow_of_exponent_ge h7 h ha1
        have h7 : 1 - (μ ^ 2)⁻¹ ≤ 2 * (μ - 1) := by
          have h8 : (μ ^ 2)⁻¹ * μ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
          have h9 : 0 < (μ ^ 2)⁻¹ := by positivity
          nlinarith [mul_nonneg h9.le (mul_nonneg hw (sq_nonneg (μ - 1))),
            mul_nonneg h9.le (sq_nonneg (μ - 1))]
        linarith
      · have h6 : 1 ≤ (μ - 1) ^ a := Real.one_le_rpow h ha
        have h7 : 0 < (μ ^ 2)⁻¹ := by positivity
        linarith
    have h6 : Real.exp (-S₀) ≤ C₂ * Real.exp 1 * ((1 + S₀) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← Real.rpow_two]
      exact hb 2 C₂ S₀ h0 h2
    calc (1 - (μ ^ 2)⁻¹) * Real.exp (-S₀) ≤ 2 * (μ - 1) ^ a * Real.exp (-S₀) :=
          mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ ≤ 2 * (μ - 1) ^ a * (C₂ * Real.exp 1 * ((1 + S₀) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have h5 : 0 ≤ (μ ^ 2)⁻¹ * (Real.exp (-S) - Real.exp (-S₀)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  have h6 : 0 ≤ (1 - (μ ^ 2)⁻¹) * Real.exp (-S₀) :=
    mul_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ hμ))) (Real.exp_pos _).le
  have h7 : (μ ^ 2)⁻¹ * Real.exp (-S) - Real.exp (-S₀) =
      (μ ^ 2)⁻¹ * (Real.exp (-S) - Real.exp (-S₀)) - (1 - (μ ^ 2)⁻¹) * Real.exp (-S₀) := by ring
  rw [h7, abs_le]
  constructor <;> nlinarith

/-! ### The Laplace integral for large arguments -/

/-- A function with a power bound is integrable with the exponential. -/
theorem integrable_exp_mul {φ : ℝ → ℝ} {K b T : ℝ} (hb : 0 ≤ b) (hT : 0 < T)
    (hm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (h : ∀ x : ℝ, 0 < x → |φ x| ≤ K * x ^ b) :
    Integrable (fun x => Real.exp (-(T * x)) * φ x) (volume.restrict (Ioi 0)) := by
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := b) (p := 1) (by linarith) one_pos hT
  simp only [Real.rpow_one, neg_mul] at h2
  refine (h2.const_mul K).mono' ((by fun_prop : Continuous fun x : ℝ =>
    Real.exp (-(T * x))).aestronglyMeasurable.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (h x hx) (Real.exp_pos (-(T * x))).le]

/-- The integral of a power. -/
private theorem abs_integral_le {φ : ℝ → ℝ} {K b T : ℝ} (hb : 0 ≤ b) (hT : 0 < T)
    (h : ∀ x : ℝ, 0 < x → |φ x| ≤ K * x ^ b) :
    |∫ x in Ioi (0 : ℝ), Real.exp (-(T * x)) * φ x| ≤ K * Real.Gamma (b + 1) * T ^ (-(b + 1)) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := b) (p := 1) (by linarith) one_pos hT
  simp only [Real.rpow_one, neg_mul] at h1
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := b + 1) (by linarith) hT
  rw [add_sub_cancel_right] at h2
  have h3 : |∫ x in Ioi (0 : ℝ), Real.exp (-(T * x)) * φ x| ≤
      ∫ x in Ioi (0 : ℝ), K * (x ^ b * Real.exp (-(T * x))) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (h1.const_mul K) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (h x hx) (Real.exp_pos (-(T * x))).le]
  refine h3.trans_eq ?_
  rw [integral_const_mul, h2, one_div, Real.inv_rpow hT.le, ← Real.rpow_neg hT.le]
  ring

/-- **The Laplace integral for large `T`**: if `|ψ x| ≤ K x ^ a`, then `T` times the integral is at
most `C T ^ (-a)`, and its derivative at most `C T ^ (-a - 1)`. -/
theorem exists_laplace_top {ψ : ℝ → ℝ} {K a : ℝ} (ha : 0 ≤ a)
    (hm : AEStronglyMeasurable ψ (volume.restrict (Ioi 0)))
    (h : ∀ x : ℝ, 0 < x → |ψ x| ≤ K * x ^ a) : ∃ C : ℝ, ∀ T : ℝ, 1 < T →
      |T * ∫ x in Ioi (0 : ℝ), Real.exp (-(T * x)) * ψ x| ≤ C * T ^ (-a) ∧
        |deriv (fun T => T * ∫ x in Ioi (0 : ℝ), Real.exp (-(T * x)) * ψ x) T| ≤
          C * T ^ (-(a + 1)) := by
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (h 1 one_pos)
  have hG : 0 ≤ K * Real.Gamma (a + 1) :=
    mul_nonneg hK (Real.Gamma_nonneg_of_nonneg (by linarith))
  have hG' : 0 ≤ K * Real.Gamma (a + 1 + 1) :=
    mul_nonneg hK (Real.Gamma_nonneg_of_nonneg (by linarith))
  refine ⟨K * Real.Gamma (a + 1) + K * Real.Gamma (a + 1 + 1), fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  set q : ℝ → ℝ := fun T => ∫ x in Ioi (0 : ℝ), Real.exp (-(T * x)) * ψ x with hq
  have h1 := abs_integral_le ha hT0 h
  -- the derivative of the integral
  have hw : Integrable (fun x => Real.exp (-x) * ψ x) (volume.restrict (Ioi 0)) := by
    simpa only [one_mul] using integrable_exp_mul ha one_pos hm h
  have h2 (T : ℝ) (θ : ℝ) : laplace (volume.restrict (Ioi 0)) (fun x : ℝ => x)
      (fun x => Real.exp (-x) * ψ x) θ (T - 1) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(T * x)) * (x ^ θ * ψ x) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    change x ^ θ * Real.exp (-((T - 1) * x)) * (Real.exp (-x) * ψ x) =
      Real.exp (-(T * x)) * (x ^ θ * ψ x)
    rw [show -(T * x) = -((T - 1) * x) + -x by ring, Real.exp_add]
    ring
  have h3 : HasDerivAt q (-∫ x in Ioi (0 : ℝ), Real.exp (-(T * x)) * (x ^ (1 : ℝ) * ψ x)) T := by
    have h4 := hasDerivAt_laplace (θ := 0) measurable_id
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => (le_of_lt hx : (0 : ℝ) ≤ x)) hw le_rfl
      (sub_pos.2 hT)
    have h5 := h4.comp_sub_const T 1
    rw [zero_add] at h5
    refine (h5.congr_deriv (congrArg _ (h2 T 1))).congr_of_eventuallyEq (.of_forall fun S => ?_)
    refine ((h2 S 0).trans ?_).symm
    simp only [Real.rpow_zero, one_mul, hq]
  have h4 := abs_integral_le (φ := fun x => x ^ (1 : ℝ) * ψ x) (b := a + 1) (K := K) (by linarith)
    hT0 fun x hx => by
      rw [abs_mul, Real.rpow_one, abs_of_pos hx, Real.rpow_add hx, Real.rpow_one]
      nlinarith [mul_le_mul_of_nonneg_left (h x hx) hx.le]
  have h5 (b : ℝ) : T * T ^ (-(b + 1)) = T ^ (-b) := by
    rw [show -b = -(b + 1) + 1 by ring, Real.rpow_add_one hT0.ne', mul_comm]
  have hp (b : ℝ) : 0 ≤ T ^ b := Real.rpow_nonneg hT0.le b
  constructor
  · rw [abs_mul, abs_of_pos hT0, add_mul, ← h5 a]
    nlinarith [mul_le_mul_of_nonneg_left h1 hT0.le,
      mul_nonneg hG' (mul_nonneg hT0.le (hp (-(a + 1))))]
  · have h6 : HasDerivAt (fun T => T * q T) (1 * q T + T * _) T := (hasDerivAt_id T).mul h3
    rw [h6.deriv, one_mul, mul_neg, ← sub_eq_add_neg, add_mul]
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_pos hT0, ← h5 (a + 1)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hT0.le]

end QED.FourLoop.LoopA

end

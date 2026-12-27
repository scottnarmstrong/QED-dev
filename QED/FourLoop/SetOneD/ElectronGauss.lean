/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronForm
public import QED.Integration.LoopWickRot
public import Mathlib.Analysis.Distribution.TemperateGrowth
import QED.ChainProof.SetDModelGaussianExponential
import QED.Integration.LoopWickGrowth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian integrals over the loop momenta at a real external momentum

The weight is `exp (-action)`, where `action` is the sum of the squared momenta of the nine lines
with their parameters. `integral_action` is its integral. `stein` is the integration by parts that
replaces a component of a line by its mean and a derivative.
-/

@[expose] public section

open MeasureTheory QED.PowerCounting QED.ThreeLoopE.SetEGauss
open QED.Integration.LoopWick (euclQuad)
open Function (HasTemperateGrowth)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (β : Fin 9 → ℝ) (κ : ℝ)

/-- The direction of the external momentum. -/
def axis : Vec := ![0, 1, 0, 0]

/-- The sum of the squared momenta of the lines with their parameters. -/
def action (ℓ : Fin 3 → Vec) : ℝ :=
  ∑ i, β i * dotE (lineMom L e κ ℓ i) (lineMom L e κ ℓ i)

/-- The translation that centres the weight. -/
def centre : Fin 3 → Vec := fun a μ => κ * gS L e β a * axis μ

theorem lineMom_apply (ℓ : Fin 3 → Vec) (i : Fin 9) (μ : Fin 4) :
    lineMom L e κ ℓ i μ = ∑ a, (L i a : ℝ) * ℓ a μ + (e i : ℝ) * (κ * axis μ) := by
  unfold lineMom axis
  congr 2
  fin_cases μ <;> simp

variable {β}

/-! ### The inverse of the matrix -/

theorem gC_symm (a b : Fin 3) : gC L β a b = gC L β b a := by
  have h : (gMat L β).transpose = gMat L β := by
    ext i j
    simp only [Matrix.transpose_apply, gMat, Matrix.of_apply, mul_comm]
  have := congrFun (congrFun (Matrix.adjugate_transpose (gMat L β)) a) b
  rw [h, Matrix.transpose_apply] at this
  rw [gC, gC, this]

theorem gC_mul (hU : gU L β ≠ 0) (a c : Fin 3) :
    ∑ b, gC L β a b * gMat L β b c = if a = c then 1 / 2 else 0 := by
  have h := congrFun (congrFun (Matrix.adjugate_mul (gMat L β)) a) c
  rw [Matrix.mul_apply] at h
  have e : ∑ b, gC L β a b * gMat L β b c =
      (∑ b, (gMat L β).adjugate a b * gMat L β b c) / (2 * gU L β) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by rw [gC]; ring
  rw [e, h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← gU]
  split_ifs
  · field_simp
  · simp

theorem gC_vec (a : Fin 3) : ∑ b, gC L β a b * gVec L e β b = gS L e β a / 2 := by
  rw [gS, Matrix.mulVec, dotProduct, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by
    rw [gC]
    ring

theorem gMat_gS (hU : gU L β ≠ 0) (c : Fin 3) :
    ∑ a, gMat L β c a * gS L e β a = gVec L e β c := by
  have h := congrFun (congrArg (fun M => M.mulVec (gVec L e β))
    (Matrix.mul_adjugate (gMat L β))) c
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul] at h
  have hd : (gMat L β).det = gU L β := rfl
  have e : ∑ a, gMat L β c a * gS L e β a =
      ((gMat L β).mulVec ((gMat L β).adjugate.mulVec (gVec L e β)) c) / gU L β := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by rw [gS]; ring
  rw [e, h, hd]
  field_simp

theorem gVec_gS : ∑ a, gVec L e β a * gS L e β a = gF L e β / gU L β := by
  rw [gF, dotProduct, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by rw [gS]; ring

/-! ### The action -/

/-- The action is a translated quadratic form. -/
theorem action_eq (hU : gU L β ≠ 0) (ℓ : Fin 3 → Vec) :
    action L e β κ ℓ = euclQuad (gMat L β) (ℓ + centre L e β κ) + κ ^ 2 * rad L e β := by
  have h1 : action L e β κ ℓ = euclQuad (gMat L β) ℓ +
      2 * κ * ∑ a, gVec L e β a * ℓ a 1 + κ ^ 2 * ∑ i, β i * (e i : ℝ) ^ 2 := by
    have hr : euclQuad (gMat L β) ℓ + 2 * κ * ∑ a, gVec L e β a * ℓ a 1 +
        κ ^ 2 * ∑ i, β i * (e i : ℝ) ^ 2 = ∑ i, (∑ s, ∑ t, β i * ((L i s : ℝ) * L i t) *
          ∑ μ, ℓ s μ * ℓ t μ + 2 * κ * ∑ a, β i * ((e i : ℝ) * L i a) * ℓ a 1 +
            κ ^ 2 * (β i * (e i : ℝ) ^ 2)) := by
      simp only [euclQuad, gMat, gVec, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_four,
        Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    rw [hr, action]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dotE, lineMom_apply, axis, Fin.sum_univ_three, Fin.sum_univ_four]
    simp
    ring
  have h2 : euclQuad (gMat L β) (ℓ + centre L e β κ) = euclQuad (gMat L β) ℓ +
      2 * κ * ∑ a, gVec L e β a * ℓ a 1 + κ ^ 2 * ∑ a, gVec L e β a * gS L e β a := by
    have hs (a b : Fin 3) : gMat L β a b = gMat L β b a := by
      simp only [gMat, Matrix.of_apply, mul_comm]
    simp only [← gMat_gS L e hU, euclQuad, centre, axis, Fin.sum_univ_three, Fin.sum_univ_four,
      Pi.add_apply]
    simp
    rw [hs 1 0, hs 2 0, hs 2 1]
    ring
  rw [h1, h2, gVec_gS, rad]
  ring

theorem quad_coercive (hA : (gMat L β).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : Fin 3 → Vec, c * ‖ℓ‖ ^ 2 ≤ euclQuad (gMat L β) ℓ := by
  obtain ⟨c, hc, h⟩ := QED.Integration.LoopWick.loopWick_quadratic_coercive hA
  refine ⟨c, hc, fun ℓ => ?_⟩
  have e : euclQuad (gMat L β) ℓ =
      ∑ μ, (fun a => ℓ a μ) ⬝ᵥ (gMat L β).mulVec (fun a => ℓ a μ) := by
    simp only [euclQuad, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have h2 : ‖ℓ‖ ^ 2 ≤ ∑ μ, ‖(fun a => ℓ a μ : Fin 3 → ℝ)‖ ^ 2 := by
    set S := ∑ μ, ‖(fun a => ℓ a μ : Fin 3 → ℝ)‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : ‖ℓ‖ ≤ √S := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => ?_
      refine Real.le_sqrt_of_sq_le (le_trans ?_ (Finset.single_le_sum
        (f := fun μ => ‖(fun a => ℓ a μ : Fin 3 → ℝ)‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ μ)))
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (fun a => ℓ a μ : Fin 3 → ℝ) a) 2
    calc ‖ℓ‖ ^ 2 ≤ √S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = S := Real.sq_sqrt hS0
  rw [e]
  refine (mul_le_mul_of_nonneg_left h2 hc.le).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun μ _ => h _

theorem action_cont : Continuous (action L e β κ) := by
  unfold action dotE lineMom
  fun_prop

/-- **Functions of polynomial growth are integrable against the weight.** -/
theorem growth_integrable (hA : (gMat L β).PosDef) {G : (Fin 3 → Vec) → ℝ}
    (hG : AEStronglyMeasurable G) {C : ℝ} {k : ℕ} (hb : ∀ ℓ, |G ℓ| ≤ C * (1 + ‖ℓ‖) ^ k) :
    Integrable fun ℓ => G ℓ * Real.exp (-action L e β κ ℓ) := by
  obtain ⟨c, hc, hq⟩ := quad_coercive L hA
  have hU : gU L β ≠ 0 := hA.det_pos.ne'
  set s := centre L e β κ
  set R := κ ^ 2 * rad L e β
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hb 0)
  have hdim : (Module.finrank ℝ (Fin 3 → Vec) : ℝ) = 12 := by
    simp [Vec, Module.finrank_pi_fintype]
  have h1 : Integrable fun ℓ : Fin 3 → Vec => (1 + ‖ℓ‖) ^ (-13 : ℝ) :=
    integrable_one_add_norm (by rw [hdim]; norm_num)
  let N := k + 13
  let K := C * (1 + ‖s‖) ^ N * ((N.factorial : ℝ) / c ^ N) * Real.exp (5 * c / 4 - R)
  refine (h1.const_mul K).mono' (hG.mul ((Real.continuous_exp.comp
    (action_cont L e κ).neg).aestronglyMeasurable)) (ae_of_all _ fun ℓ => ?_)
  set y := ‖ℓ + s‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg _
  have w1 : 0 < 1 + ‖ℓ‖ := by positivity
  have a1 : 1 + ‖ℓ‖ ≤ (1 + ‖s‖) * (1 + y) := by
    have : ‖ℓ‖ ≤ y + ‖s‖ := by
      have := norm_sub_le (ℓ + s) s
      rwa [add_sub_cancel_right] at this
    nlinarith [norm_nonneg s, mul_nonneg (norm_nonneg s) hy0]
  have a2 : Real.exp (-action L e β κ ℓ) ≤
      Real.exp (5 * c / 4 - R) * Real.exp (-(c * (1 + y))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [action_eq L e κ hU]
    have := hq (ℓ + s)
    nlinarith [mul_nonneg hc.le (sq_nonneg (y - 1 / 2))]
  have a3 : (1 + y) ^ N * Real.exp (-(c * (1 + y))) ≤ (N.factorial : ℝ) / c ^ N := by
    have h := Real.pow_div_factorial_le_exp (x := c * (1 + y)) (by positivity) N
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    linarith
  have a4 : (1 + ‖ℓ‖) ^ (-13 : ℝ) = ((1 + ‖ℓ‖) ^ 13)⁻¹ := by
    rw [Real.rpow_neg w1.le]
    norm_cast
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), a4, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have a5 : (1 + ‖ℓ‖) ^ N ≤ (1 + ‖s‖) ^ N * (1 + y) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ w1.le a1 N
  have E0 := Real.exp_pos (-action L e β κ ℓ)
  calc |G ℓ| * Real.exp (-action L e β κ ℓ) * (1 + ‖ℓ‖) ^ 13 ≤
        C * (1 + ‖ℓ‖) ^ k * Real.exp (-action L e β κ ℓ) * (1 + ‖ℓ‖) ^ 13 := by
          gcongr
          exact hb ℓ
    _ = C * (1 + ‖ℓ‖) ^ N * Real.exp (-action L e β κ ℓ) := by
          simp only [N, pow_add]
          ring
    _ ≤ C * ((1 + ‖s‖) ^ N * (1 + y) ^ N) *
          (Real.exp (5 * c / 4 - R) * Real.exp (-(c * (1 + y)))) := by gcongr
    _ = C * (1 + ‖s‖) ^ N * Real.exp (5 * c / 4 - R) *
          ((1 + y) ^ N * Real.exp (-(c * (1 + y)))) := by ring
    _ ≤ C * (1 + ‖s‖) ^ N * Real.exp (5 * c / 4 - R) * ((N.factorial : ℝ) / c ^ N) := by gcongr
    _ = K := by simp only [K]; ring

/-- The integral of the weight. -/
theorem integral_action (hA : (gMat L β).PosDef) :
    ∫ ℓ : Fin 3 → Vec, Real.exp (-action L e β κ ℓ) =
      Real.pi ^ 6 * ((gU L β)⁻¹ ^ 2 * Real.exp (-(κ ^ 2 * rad L e β))) := by
  have hU : gU L β ≠ 0 := hA.det_pos.ne'
  have h := ChainProof.SetDModel.sdModel_integral_exp_euclQuad hA (κ ^ 2 * rad L e β)
  have h1 : ∫ ℓ : Fin 3 → Vec, Real.exp (-action L e β κ ℓ) =
      ∫ ℓ : Fin 3 → Vec, Real.exp (-(euclQuad (gMat L β) ℓ + κ ^ 2 * rad L e β)) := by
    simp only [action_eq L e κ hU]
    exact integral_add_right_eq_self
      (fun ℓ => Real.exp (-(euclQuad (gMat L β) ℓ + κ ^ 2 * rad L e β))) (centre L e β κ)
  rw [h1]
  have h2 : ((∫ ℓ : Fin 3 → Vec, Real.exp (-(euclQuad (gMat L β) ℓ + κ ^ 2 * rad L e β)) : ℝ) : ℂ) =
      ∫ ℓ : Fin 3 → Fin 4 → ℝ, Complex.exp (-(euclQuad (gMat L β) ℓ + κ ^ 2 * rad L e β : ℝ)) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_exp, Complex.ofReal_neg]
  rw [h, ← gU] at h2
  have h3 : (Real.pi : ℂ) ^ (2 * 3) * ((gU L β : ℂ) ^ 2)⁻¹ *
      Complex.exp (-((κ ^ 2 * rad L e β : ℝ) : ℂ)) =
        ((Real.pi ^ 6 * ((gU L β)⁻¹ ^ 2 * Real.exp (-(κ ^ 2 * rad L e β))) : ℝ) : ℂ) := by
    push_cast
    rw [inv_pow]
    ring
  rw [h3] at h2
  exact_mod_cast h2

/-! ### Integration by parts -/

/-- The linear part of a component of a line. -/
def lineLin (i : Fin 9) (μ : Fin 4) : (Fin 3 → Vec) →L[ℝ] ℝ :=
  ∑ a, (L i a : ℝ) • ((ContinuousLinearMap.proj μ : Vec →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj a : (Fin 3 → Vec) →L[ℝ] Vec))

theorem lineLin_apply (i : Fin 9) (μ : Fin 4) (ℓ : Fin 3 → Vec) :
    lineLin L i μ ℓ = ∑ a, (L i a : ℝ) * ℓ a μ := by
  simp [lineLin]

theorem lineMom_lin (i : Fin 9) (μ : Fin 4) : (fun ℓ => lineMom L e κ ℓ i μ) =
    fun ℓ => lineLin L i μ ℓ + (e i : ℝ) * (κ * axis μ) := by
  funext ℓ
  rw [lineMom_apply, lineLin_apply]

@[fun_prop]
theorem lineMom_growth (i : Fin 9) (μ : Fin 4) :
    HasTemperateGrowth fun ℓ => lineMom L e κ ℓ i μ := by
  rw [lineMom_lin]
  fun_prop

theorem lineMom_deriv (i : Fin 9) (μ : Fin 4) (ℓ : Fin 3 → Vec) :
    HasFDerivAt (fun ℓ => lineMom L e κ ℓ i μ) (lineLin L i μ) ℓ := by
  rw [lineMom_lin]
  exact (lineLin L i μ).hasFDerivAt.add_const _

variable (β) in
/-- The direction in the loop momenta that is dual to the component `μ` of the line `i`. -/
def dual (i : Fin 9) (μ : Fin 4) : Fin 3 → Vec := fun a ν =>
  if ν = μ then ∑ b, gC L β a b * L i b else 0

theorem lineLin_dual (i j : Fin 9) (μ ν : Fin 4) :
    lineLin L j ν (dual L β i μ) = if ν = μ then cov L β i j else 0 := by
  rw [lineLin_apply]
  unfold dual cov
  split_ifs with h
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [gC_symm L b a]
      ring
  · simp

theorem cov_symm (i j : Fin 9) : cov L β i j = cov L β j i := by
  unfold cov
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [gC_symm L b a]
    ring

/-- The covariances with all lines reproduce the line and its mean. -/
theorem cov_sum (hU : gU L β ≠ 0) (i : Fin 9) (μ : Fin 4) (ℓ : Fin 3 → Vec) :
    2 * ∑ j, β j * (lineMom L e κ ℓ j μ * cov L β i j) =
      lineMom L e κ ℓ i μ - κ * mean L e β i * axis μ := by
  have h1 : ∑ j, β j * (lineMom L e κ ℓ j μ * cov L β i j) =
      ∑ a, (L i a : ℝ) * (∑ c, (∑ b, gC L β a b * gMat L β b c) * ℓ c μ +
        (∑ b, gC L β a b * gVec L e β b) * (κ * axis μ)) := by
    have hr : ∑ a, (L i a : ℝ) * (∑ c, (∑ b, gC L β a b * gMat L β b c) * ℓ c μ +
        (∑ b, gC L β a b * gVec L e β b) * (κ * axis μ)) =
        ∑ j, ∑ a, (L i a : ℝ) * (∑ c, (∑ b, gC L β a b * (β j * ((L j b : ℝ) * L j c))) * ℓ c μ +
          (∑ b, gC L β a b * (β j * ((e j : ℝ) * L j b))) * (κ * axis μ)) := by
      simp only [gMat, gVec, Matrix.of_apply, Fin.sum_univ_three, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_add_distrib, mul_add, add_mul]
    rw [hr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lineMom_apply]
    simp only [cov, Fin.sum_univ_three]
    ring
  rw [h1]
  simp only [gC_mul L hU, gC_vec, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [lineMom_apply, mean, Finset.mul_sum]
  simp only [Fin.sum_univ_three]
  ring

theorem action_deriv (hU : gU L β ≠ 0) (i : Fin 9) (μ : Fin 4) (ℓ : Fin 3 → Vec) :
    ∃ A : (Fin 3 → Vec) →L[ℝ] ℝ, HasFDerivAt (action L e β κ) A ℓ ∧
      A (dual L β i μ) = lineMom L e κ ℓ i μ - κ * mean L e β i * axis μ := by
  have h : HasFDerivAt (action L e β κ) (∑ j, β j • ∑ ν,
      (lineMom L e κ ℓ j ν • lineLin L j ν + lineMom L e κ ℓ j ν • lineLin L j ν)) ℓ := by
    unfold action dotE
    exact HasFDerivAt.fun_sum fun j _ => (HasFDerivAt.fun_sum fun ν _ =>
      (lineMom_deriv L e κ j ν ℓ).mul (lineMom_deriv L e κ j ν ℓ)).const_mul (β j)
  refine ⟨_, h, ?_⟩
  rw [← cov_sum L e κ hU, Finset.mul_sum]
  simp only [sum_apply, smul_apply, add_apply, lineLin_dual, smul_eq_mul, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← two_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem temperate_integrable (hA : (gMat L β).PosDef) {F : (Fin 3 → Vec) → ℝ}
    (hF : HasTemperateGrowth F) : Integrable fun ℓ => F ℓ * Real.exp (-action L e β κ ℓ) := by
  obtain ⟨k, C, h⟩ := hF.2 0
  refine growth_integrable L e κ hA hF.1.continuous.aestronglyMeasurable (C := C) (k := k)
    fun ℓ => ?_
  simpa using h ℓ

/-- **Integration by parts.** A component of a line is replaced by its mean and the derivative in
the dual direction. -/
theorem stein (hA : (gMat L β).PosDef) {F : (Fin 3 → Vec) → ℝ} (hF : HasTemperateGrowth F)
    (i : Fin 9) (μ : Fin 4) :
    ∫ ℓ, lineMom L e κ ℓ i μ * F ℓ * Real.exp (-action L e β κ ℓ) =
      κ * mean L e β i * axis μ * (∫ ℓ, F ℓ * Real.exp (-action L e β κ ℓ)) +
        ∫ ℓ, fderiv ℝ F ℓ (dual L β i μ) * Real.exp (-action L e β κ ℓ) := by
  have hU : gU L β ≠ 0 := hA.det_pos.ne'
  have hFd : Differentiable ℝ F := hF.1.differentiable (by simp)
  have hE (ℓ : Fin 3 → Vec) : ∃ A : (Fin 3 → Vec) →L[ℝ] ℝ,
      HasFDerivAt (fun ℓ => Real.exp (-action L e β κ ℓ)) A ℓ ∧ A (dual L β i μ) =
        -(lineMom L e κ ℓ i μ - κ * mean L e β i * axis μ) * Real.exp (-action L e β κ ℓ) := by
    obtain ⟨A, h1, h2⟩ := action_deriv L e κ hU i μ ℓ
    refine ⟨_, h1.neg.exp, ?_⟩
    rw [smul_apply, neg_apply, h2, smul_eq_mul]
    change Real.exp (-action L e β κ ℓ) * _ = _
    ring
  have hE' (ℓ : Fin 3 → Vec) : fderiv ℝ (fun ℓ => Real.exp (-action L e β κ ℓ)) ℓ (dual L β i μ) =
      -(lineMom L e κ ℓ i μ - κ * mean L e β i * axis μ) * Real.exp (-action L e β κ ℓ) := by
    obtain ⟨A, h1, h2⟩ := hE ℓ
    rw [h1.fderiv, h2]
  have j0 := temperate_integrable L e κ hA hF
  have j1 : Integrable fun ℓ => lineMom L e κ ℓ i μ * F ℓ * Real.exp (-action L e β κ ℓ) :=
    temperate_integrable L e κ hA ((lineMom_growth L e κ i μ).mul hF)
  have j2 : Integrable fun ℓ => fderiv ℝ F ℓ (dual L β i μ) * Real.exp (-action L e β κ ℓ) := by
    obtain ⟨k, C, h⟩ := hF.2 1
    refine growth_integrable L e κ hA
      (measurable_fderiv_apply_const ℝ F _).aestronglyMeasurable
        (C := C * ‖dual L β i μ‖) (k := k) fun ℓ => ?_
    have h' := h ℓ
    rw [norm_iteratedFDeriv_one] at h'
    calc |fderiv ℝ F ℓ (dual L β i μ)| ≤ ‖fderiv ℝ F ℓ‖ * ‖dual L β i μ‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (1 + ‖ℓ‖) ^ k * ‖dual L β i μ‖ := by gcongr
      _ = _ := by ring
  have e1 : (fun ℓ => F ℓ * fderiv ℝ (fun ℓ => Real.exp (-action L e β κ ℓ)) ℓ (dual L β i μ)) =
      fun ℓ => κ * mean L e β i * axis μ * (F ℓ * Real.exp (-action L e β κ ℓ)) -
        lineMom L e κ ℓ i μ * F ℓ * Real.exp (-action L e β κ ℓ) := by
    funext ℓ
    rw [hE']
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := F) (g := fun ℓ => Real.exp (-action L e β κ ℓ)) (v := dual L β i μ) j2
    (by rw [e1]; exact (j0.const_mul _).sub j1) j0 (fun ℓ _ => hFd ℓ)
    (fun ℓ _ => by
      obtain ⟨A, h1, -⟩ := hE ℓ
      exact h1.differentiableAt)
  rw [e1, integral_sub (j0.const_mul _) j1, integral_const_mul] at h
  linarith

end

end QED.FourLoop.QuenchedLoop.Electron
end

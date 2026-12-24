/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetESharp
import QED.ThreeLoopE.SetEOneFix
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# The crossed two-loop block of `f2a` at fixed photon parameters

`block` is the block of the electron lines with the momenta `k₀, k₀ + k₁, k₁`, whose parameters are
`x 0, x 1, x 2`, as an instance of `QED.ThreeLoopE.Sharp.Block`.
-/

@[expose] public section

open MeasureTheory Set Real
open QED.DimReg.DilVal QED.ThreeLoopE.OneFix QED.ThreeLoopE.Sharp

namespace QED.ThreeLoopE.J2aFix

/-- The first Symanzik polynomial of the crossed block. -/
def bU (a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (a + x 0) * (b + x 2) + x 1 * (a + b + x 0 + x 2)

/-- The covariances of the lines, times `bU`. -/
def bN (a b : ℝ) (x : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![b + x 1 + x 2, b + x 2, -x 1], ![b + x 2, a + b + x 0 + x 2, a + x 0],
    ![-x 1, a + x 0, a + x 0 + x 1]]

/-- The derivative of a polynomial in one variable. -/
local macro "deriv" : tactic => `(tactic| repeat' first
  | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _ | apply HasDerivAt.fun_mul
  | apply HasDerivAt.fun_sub | apply HasDerivAt.fun_add | apply HasDerivAt.fun_neg)

variable {a b : ℝ}

theorem bU_pos (ha : 0 < a) (hb : 0 < b) {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) : 0 < bU a b x := by
  have := hx 0; have := hx 1; have := hx 2
  unfold bU; positivity

theorem hasDerivAt_bU (x : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun t => bU a b (Function.update x k t)) (bN a b x k k) (x k) := by
  fin_cases k <;> simp only [bU, bN] <;> simp <;>
    exact HasDerivAt.congr_deriv (f' := _) (by deriv) (by ring)

theorem bU_conv (ha : 0 < a) (hb : 0 < b) {s : ℝ} (hs : 3 / 2 < s) :
    IntegrableOn (fun x => bU a b x ^ (-s)) (orth (Fin 3)) := by
  obtain ⟨m, hm, h1, h2, h3⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ m ≤ a ∧ m ≤ b :=
    ⟨min 1 (min a b), by positivity, by simp, by simp, by simp⟩
  have hp : Integrable (fun x : Fin 3 → ℝ => ∏ i, (1 + x i) ^ (-(2 * s / 3)))
      ((volume : Measure (Fin 3 → ℝ)).restrict (orth (Fin 3))) := by
    rw [orth, volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun i => (integral_shift (by linarith) one_pos).1
  refine Integrable.mono' (hp.const_mul ((m ^ 2) ^ (-s))) (ContinuousOn.aestronglyMeasurable
    (ContinuousOn.rpow_const (by unfold bU; fun_prop) fun x hx =>
      .inl (bU_pos ha hb (mem_orth.1 hx)).ne') measurableSet_orth) ?_
  filter_upwards [ae_restrict_mem measurableSet_orth] with x hx
  have hx := mem_orth.1 hx
  have h4 := hx 0; have h5 := hx 1; have h6 := hx 2
  have hU := bU_pos ha hb hx
  set P := (1 + x 0) * (1 + x 1) * (1 + x 2)
  have hP : 0 < P := by positivity
  set e := 1 + x 0 + x 1 + x 2 + x 0 * x 1 + x 0 * x 2 + x 1 * x 2
  have he : 0 < e := by positivity
  have h7 : m ^ 2 * e ≤ bU a b x := by
    have k0 : m ^ 2 ≤ 1 := pow_le_one₀ hm.le h1
    have k1 : m ^ 2 ≤ a := by nlinarith
    have k2 : m ^ 2 ≤ b := by nlinarith
    have k3 : m ^ 2 ≤ a * b := by nlinarith
    unfold bU
    nlinarith [mul_nonneg (sub_nonneg.2 k1) h6.le, mul_nonneg (sub_nonneg.2 k2) h4.le,
      mul_nonneg (sub_nonneg.2 k1) h5.le, mul_pos hb h5, mul_nonneg (sub_nonneg.2 k0)
      (mul_pos h4 h5).le, mul_nonneg (sub_nonneg.2 k0) (mul_pos h4 h6).le,
      mul_nonneg (sub_nonneg.2 k0) (mul_pos h5 h6).le]
  have h8 : P ^ 2 ≤ e ^ 3 := by
    have i1 : (1 + x 0) * (1 + x 1) ≤ e := by
      simp only [e]; nlinarith [mul_pos h4 h6, mul_pos h5 h6]
    have i2 : (1 + x 0) * (1 + x 2) ≤ e := by
      simp only [e]; nlinarith [mul_pos h4 h5, mul_pos h5 h6]
    have i3 : (1 + x 1) * (1 + x 2) ≤ e := by
      simp only [e]; nlinarith [mul_pos h4 h6, mul_pos h4 h5]
    calc P ^ 2 = ((1 + x 0) * (1 + x 1)) * ((1 + x 0) * (1 + x 2)) * ((1 + x 1) * (1 + x 2)) := by
          simp only [P]; ring
      _ ≤ e * e * e := by gcongr
      _ = e ^ 3 := by ring
  have h9 : P ^ (2 / 3 : ℝ) ≤ e := by
    rw [show (2 / 3 : ℝ) = 2 * (1 / 3) by norm_num, rpow_mul hP.le, rpow_two]
    refine (rpow_le_rpow (by positivity) h8 (by norm_num)).trans_eq ?_
    rw [← rpow_natCast, ← rpow_mul he.le]; norm_num
  rw [norm_of_nonneg (by positivity), finsetProd_rpow _ _ fun i _ => by linarith [hx i]]
  rw [show ∏ i, (1 + x i) = P by simp [Fin.prod_univ_three, P],
    show -(2 * s / 3) = 2 / 3 * -s by ring, rpow_mul hP.le,
    ← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow_of_nonpos (by positivity)
    ((mul_le_mul_of_nonneg_left h9 (by positivity)).trans h7) (by linarith)

/-- **The crossed two-loop block of `f2a`.** -/
noncomputable def block (ha : 0 < a) (hb : 0 < b) : Block 3 where
  U := bU a b
  R i j x := bN a b x i j / bU a b x
  B := 1 + a⁻¹ + b⁻¹
  s₀ := 3 / 2
  U_pos x hx := bU_pos ha hb (mem_orth.1 hx)
  cont_U := by unfold bU; fun_prop
  cont_R i j := by
    refine ContinuousOn.div ?_ (by unfold bU; fun_prop) fun x hx =>
      (bU_pos ha hb (mem_orth.1 hx)).ne'
    fin_cases i <;> fin_cases j <;> simp [bN] <;> fun_prop
  deriv_U x hx k := by
    simpa only [mul_div_cancel₀ _ (bU_pos ha hb (mem_orth.1 hx)).ne'] using hasDerivAt_bU x k
  deriv_R x hx i j k := by
    have h0 := (bU_pos ha hb (mem_orth.1 hx)).ne'
    obtain ⟨c, h1, h2⟩ : ∃ c, HasDerivAt (fun t => bN a b (Function.update x k t) i j) c (x k) ∧
        c * bU a b x - bN a b x i j * bN a b x k k = -(bN a b x i k * bN a b x k j) := by
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp only [bN] <;> simp <;>
        refine ⟨_, by deriv, ?_⟩ <;> simp [bU] <;> ring
    refine (h1.fun_div (hasDerivAt_bU x k) (by simpa using h0)).congr_deriv ?_
    simp only [Function.update_eq_self]
    field_simp
    exact h2
  bound_R x hx i j := by
    have h0 := bU_pos ha hb (mem_orth.1 hx)
    have hx := mem_orth.1 hx
    have h4 := hx 0; have h5 := hx 1; have h6 := hx 2
    have h1 : b + x 1 + x 2 ≤ a⁻¹ * bU a b x := by
      rw [← div_eq_inv_mul, le_div_iff₀ ha, bU]; nlinarith [mul_pos h4 h6, mul_pos h5 h6,
        mul_pos h4 h5, mul_pos hb h5, mul_pos hb h4]
    have h2 : a + x 0 + x 1 ≤ b⁻¹ * bU a b x := by
      rw [← div_eq_inv_mul, le_div_iff₀ hb, bU]; nlinarith [mul_pos h4 h6, mul_pos h5 h6,
        mul_pos h4 h5, mul_pos ha h5, mul_pos ha h6]
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
    constructor <;> fin_cases i <;> fin_cases j <;> simp [bN] <;> nlinarith
  bound_X x hx i j := by
    have h0 := bU_pos ha hb (mem_orth.1 hx)
    have hx := mem_orth.1 hx
    have h4 := hx 0; have h5 := hx 1; have h6 := hx 2
    have h1 : |x i * bN a b x i j| ≤ bU a b x := by
      rw [abs_le]
      have := mul_pos h4 h5; have := mul_pos h4 h6; have := mul_pos h5 h6; have := mul_pos ha hb
      have := mul_pos ha h5; have := mul_pos ha h6; have := mul_pos hb h4; have := mul_pos hb h5
      constructor <;> fin_cases i <;> fin_cases j <;> simp [bN, bU] <;> linarith
    rw [← mul_div_assoc, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    nlinarith [mul_pos (inv_pos.2 ha) h0, mul_pos (inv_pos.2 hb) h0]
  conv s hs := bU_conv ha hb hs

end QED.ThreeLoopE.J2aFix

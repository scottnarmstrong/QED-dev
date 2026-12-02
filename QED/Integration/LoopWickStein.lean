/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Integration.LoopWickGrowth
public import QED.Integration.LoopWickPolynomial
public import QED.Integration.LoopWickSpatial
import QED.Integration.LoopWickLineIBP
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.MvPolynomial

/-! Polynomial integration by parts for a positive definite quadratic denominator. -/

public section

open Complex Matrix MeasureTheory MvPolynomial Filter
open scoped Real Topology

namespace QED.Integration.LoopWick

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem continuous_eval_ofReal_loopWick (P : MvPolynomial ι ℂ) :
    Continuous (fun x : ι → ℝ => eval (fun i => (x i : ℂ)) P) := by
  exact P.continuous_eval.comp (continuous_pi fun i =>
    continuous_ofReal.comp (continuous_apply i))

private theorem norm_eval_ofReal_le_loopWick (P : MvPolynomial ι ℂ) (x : ι → ℝ) :
    ‖eval (fun i => (x i : ℂ)) P‖ ≤ (∑ e ∈ P.support, ‖P.coeff e‖) *
      (max 1 ‖x‖) ^ P.totalDegree :=
  norm_eval_le_loopWick P (le_max_left _ _) fun i =>
    (by simpa only [norm_real] using norm_le_pi_norm x i : ‖(x i : ℂ)‖ ≤ ‖x‖).trans
      (le_max_right _ _)

/-- Absolute convergence of a polynomial against the shifted positive quadratic kernel. -/
theorem integrable_eval_mul_quadratic_cpow_loopWick {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {w s : ℂ} (hw : w ∈ slitPlane) (P : MvPolynomial ι ℂ)
    (hs : ((P.totalDegree : ℝ) + Fintype.card ι) / 2 < s.re) :
    Integrable (fun x : ι → ℝ => eval (fun i => (x i : ℂ)) P *
      (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-s)) :=
  integrable_growth_mul_quadratic_cpow_loopWick hA hw hs
    (continuous_eval_ofReal_loopWick P) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (norm_eval_ofReal_le_loopWick P)

private theorem norm_cast_dot_le_loopWick (c x : ι → ℝ) :
    ‖((c ⬝ᵥ x : ℝ) : ℂ)‖ ≤ (∑ i, ‖c i‖) * max 1 ‖x‖ := by
  rw [norm_real, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans (le_max_right _ _))
    (norm_nonneg _)

private theorem integrable_dot_mul_eval_quadratic_cpow_loopWick {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {w s : ℂ} (hw : w ∈ slitPlane) (P : MvPolynomial ι ℂ)
    (hs : (P.totalDegree : ℝ) + Fintype.card ι + 1 < 2 * s.re) (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ => ((c ⬝ᵥ x : ℝ) : ℂ) * eval (fun i => (x i : ℂ)) P *
      (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-s)) := by
  have hs' : (((P.totalDegree + 1 : ℕ) : ℝ) + Fintype.card ι) / 2 < s.re := by
    push_cast
    linarith
  have hc : Continuous (fun x : ι → ℝ => ((c ⬝ᵥ x : ℝ) : ℂ)) := by
    simp only [dotProduct]
    fun_prop
  refine integrable_growth_mul_quadratic_cpow_loopWick hA hw hs'
    (hc.mul (continuous_eval_ofReal_loopWick P)) (M :=
      (∑ i, ‖c i‖) * (∑ e ∈ P.support, ‖P.coeff e‖)) (by positivity) ?_
  intro x
  rw [norm_mul, pow_succ]
  calc
    _ ≤ ((∑ i, ‖c i‖) * max 1 ‖x‖) *
        ((∑ e ∈ P.support, ‖P.coeff e‖) * (max 1 ‖x‖) ^ P.totalDegree) :=
      mul_le_mul (norm_cast_dot_le_loopWick c x) (norm_eval_ofReal_le_loopWick P x)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem integrable_eval_directional_pderiv_loopWick {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {w s : ℂ} (hw : w ∈ slitPlane) (P : MvPolynomial ι ℂ)
    (hs : (P.totalDegree : ℝ) + Fintype.card ι + 1 < 2 * s.re) (v : ι → ℝ) :
    Integrable (fun x : ι → ℝ =>
      eval (fun i => (x i : ℂ)) (∑ i, (v i : ℂ) • pderiv i P) *
      (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-(s - 1))) := by
  by_cases hp : P.totalDegree = 0
  · simp [loopWick_pderiv_eq_zero_of_degree_zero P hp]
  let R := ∑ i, (v i : ℂ) • pderiv i P
  have hdeg : R.totalDegree ≤ P.totalDegree - 1 := by
    apply totalDegree_finsetSum_le
    exact fun i _ => (totalDegree_smul_le _ _).trans (loopWick_pderiv_totalDegree_le P i)
  have hc : (R.totalDegree : ℝ) ≤ (((P.totalDegree - 1 : ℕ) : ℝ)) := by exact_mod_cast hdeg
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hp), Nat.cast_one] at hc
  change Integrable (fun x : ι → ℝ => eval (fun i => (x i : ℂ)) R *
    (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-(s - 1)))
  apply integrable_eval_mul_quadratic_cpow_loopWick hA hw R
  rw [sub_re, one_re]
  linarith

private theorem hasDerivAt_quadratic_line_loopWick {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (x + u • v) ⬝ᵥ A *ᵥ (x + u • v))
      (2 * ((x + t • v) ⬝ᵥ A *ᵥ v)) t := by
  have hsym : v ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ v := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, hA.eq] using
      dotProduct_transpose_mulVec A v x
  have hq (u : ℝ) : (x + u • v) ⬝ᵥ A *ᵥ (x + u • v) =
      x ⬝ᵥ A *ᵥ x + (2 * (x ⬝ᵥ A *ᵥ v)) * u + (v ⬝ᵥ A *ᵥ v) * u ^ 2 := by
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hsym]
    simp only [smul_eq_mul]
    ring
  simp_rw [hq]
  have h := ((hasDerivAt_id t).const_mul (2 * (x ⬝ᵥ A *ᵥ v))).const_add (x ⬝ᵥ A *ᵥ x)
  convert h.add (((hasDerivAt_id t).pow 2).const_mul (v ⬝ᵥ A *ᵥ v)) using 1
  · funext u
    simp [Pi.add_apply, Pi.pow_apply]
  · simp [add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring

private theorem hasDerivAt_kernel_line_loopWick {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {w s : ℂ} (hw : w ∈ slitPlane) (x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ((((x + u • v) ⬝ᵥ A *ᵥ (x + u • v) : ℝ) : ℂ) + w) ^ (-(s - 1)))
      (-(2 * (s - 1)) * (((x + t • v) ⬝ᵥ A *ᵥ v : ℝ) : ℂ) *
        ((((x + t • v) ⬝ᵥ A *ᵥ (x + t • v) : ℝ) : ℂ) + w) ^ (-s)) t := by
  let q := (x + t • v) ⬝ᵥ A *ᵥ (x + t • v)
  have hq : 0 ≤ q := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (x + t • v)
  have hz : (q : ℂ) + w ∈ slitPlane := by
    rw [mem_slitPlane_iff, add_re, ofReal_re, add_im, ofReal_im, zero_add]
    exact (mem_slitPlane_iff.mp hw).imp (fun h => by linarith) id
  have H := (hasDerivAt_quadratic_line_loopWick hA.isHermitian x v t).ofReal_comp.add_const w
  have H' := (Complex.hasStrictDerivAt_cpow_const (c := -(s - 1)) hz).hasDerivAt.comp t H
  convert H' using 1
  · rfl
  · rw [show -(s - 1) - 1 = -s by ring, ofReal_mul]
    push_cast
    ring

/-- Stein identity for a shifted positive-definite quadratic integral. -/
theorem integral_dot_mul_eval_quadratic_cpow_loopWick {A : Matrix ι ι ℝ}
    [DecidableEq ι] (hA : A.PosDef) {w s : ℂ} (hw : w ∈ slitPlane)
    (P : MvPolynomial ι ℂ) (hs : (P.totalDegree : ℝ) + Fintype.card ι + 1 < 2 * s.re)
    (c : ι → ℝ) :
    ∫ x : ι → ℝ, ((c ⬝ᵥ x : ℝ) : ℂ) * eval (fun i => (x i : ℂ)) P *
        (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-s) =
      (1 / (2 * (s - 1))) * ∫ x : ι → ℝ,
        eval (fun i => (x i : ℂ)) (∑ i, ((A⁻¹ *ᵥ c) i : ℂ) • pderiv i P) *
          (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-(s - 1)) := by
  let v := A⁻¹ *ᵥ c
  have hAv : A *ᵥ v = c := by
    dsimp only [v]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
  by_cases hv : v = 0
  · have hc : c = 0 := by rw [← hAv, hv, mulVec_zero]
    simp [hc]
  have hD : 1 ≤ Fintype.card ι := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    have := Fintype.card_eq_zero_iff.mp hz
    exact hv (Subsingleton.elim _ _)
  have hs' : (P.totalDegree : ℝ) / 2 < (s - 1).re := by
    have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hD
    simp only [sub_re, one_re]
    linarith
  have hnonzero : 2 * (s - 1) ≠ 0 := by
    have hp : (0 : ℝ) ≤ (P.totalDegree : ℝ) / 2 := by positivity
    apply mul_ne_zero (by norm_num)
    exact ne_of_apply_ne Complex.re (by simpa using (hp.trans_lt hs').ne')
  let F (x : ι → ℝ) := eval (fun i => (x i : ℂ)) P *
    (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-(s - 1))
  let J (x : ι → ℝ) := ((c ⬝ᵥ x : ℝ) : ℂ) * eval (fun i => (x i : ℂ)) P *
    (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-s)
  let H (x : ι → ℝ) := eval (fun i => (x i : ℂ)) (∑ i, (v i : ℂ) • pderiv i P) *
    (((x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) + w) ^ (-(s - 1))
  have hJ : Integrable J := integrable_dot_mul_eval_quadratic_cpow_loopWick hA hw P hs c
  have hH : Integrable H := integrable_eval_directional_pderiv_loopWick hA hw P hs v
  have hDeriv (x : ι → ℝ) (t : ℝ) :
      HasDerivAt (fun u : ℝ => F (x + u • v))
        (H (x + t • v) - (2 * (s - 1)) * J (x + t • v)) t := by
    have hP := hasDerivAt_eval_loopWick P (f := fun u i => ((x + u • v) i : ℂ))
      (v := fun i => (v i : ℂ)) (t := t) (fun i => by
        have h := (((hasDerivAt_id t).mul_const (v i)).const_add (x i)).ofReal_comp
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h)
    convert hP.mul (hasDerivAt_kernel_line_loopWick hA hw x v t) using 1
    simp only [H, J, hAv, map_sum, smul_eval]
    rw [dotProduct_comm (x + t • v) c]
    ring
  have hdecay {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) (x : ι → ℝ) :
      Tendsto (fun t : ℝ => F (x + t • v)) l (𝓝 0) :=
    tendsto_growth_mul_quadratic_cpow_of_abs_loopWick hA hw hs'
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_eval_ofReal_le_loopWick P) x hv hl
  have hzero := integral_eq_zero_of_line_decay_loopWick (hH.sub (hJ.const_mul (2 * (s - 1))))
    hDeriv (hdecay tendsto_abs_atBot_atTop) (hdecay tendsto_abs_atTop_atTop)
  change (∫ x, H x - (2 * (s - 1)) * J x) = 0 at hzero
  rw [integral_sub hH (hJ.const_mul _), integral_const_mul, sub_eq_zero] at hzero
  change (∫ x, J x) = (1 / (2 * (s - 1))) * ∫ x, H x
  rw [hzero, one_div, ← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]

private theorem loopWick_neg_kernel (q : ℝ) (w : ℂ) (n : ℕ) :
    ((-(q : ℂ) + w) ^ n)⁻¹ = (-1 : ℂ) ^ n * ((q : ℂ) + -w) ^ (-(n : ℂ)) := by
  rw [show -(q : ℂ) + w = -1 * ((q : ℂ) + -w) by ring, mul_pow, mul_inv, cpow_neg, cpow_natCast,
    ← inv_pow (-1 : ℂ)]
  norm_num

private theorem integral_mul_const_loopWick {X : Type*} [MeasureSpace X]
    (F G : X → ℂ) (c : ℂ) :
    ∫ x, F x * (c * G x) = c * ∫ x, F x * G x := by
  simp only [mul_left_comm (F _) c, integral_const_mul]

/-- P1.4 energy Stein identity. -/
theorem integral_dot_mul_eval_inv_neg_quadratic_pow {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w.im < 0) {n : ℕ} (hn2 : 2 ≤ n)
    (P : MvPolynomial (Fin L) ℂ) (hn : P.totalDegree + L + 1 < 2 * n) (c : Fin L → ℝ) :
    ∫ t : Fin L → ℝ, ((c ⬝ᵥ t : ℝ) : ℂ) * MvPolynomial.eval (fun r => (t r : ℂ)) P *
        ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ n)⁻¹ =
      -(1 / (2 * ((n : ℂ) - 1))) * ∫ t : Fin L → ℝ,
        MvPolynomial.eval (fun r => (t r : ℂ))
            (∑ r, (((A⁻¹ *ᵥ c) r : ℝ) : ℂ) • MvPolynomial.pderiv r P) *
          ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ (n - 1))⁻¹ := by
  have hw' : -w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simpa using hw.ne))
  have hs : (P.totalDegree : ℝ) + Fintype.card (Fin L) + 1 < 2 * (n : ℂ).re := by
    simp only [Fintype.card_fin, natCast_re]
    exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hn' : (((n - 1 : ℕ) : ℂ)) = (n : ℂ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  simp_rw [loopWick_neg_kernel, integral_mul_const_loopWick, hn']
  rw [integral_dot_mul_eval_quadratic_cpow_loopWick hA hw' P hs c]
  have hsign : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 1)) := by
    nth_rw 1 [← Nat.sub_add_cancel hn1, pow_succ]
    ring
  rw [hsign]
  ring

open QED.Integration.Spatial (quadForm)

private theorem loopWick_block_inverse_apply {L K : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) (C : Fin L → Fin K → ℝ) (r : Fin L) (c : Fin K) :
    (((blockDiagonal (fun _ : Fin K => A))⁻¹) *ᵥ fun i => C i.1 i.2) (r, c) =
      (A⁻¹ *ᵥ fun r' => C r' c) r := by
  let B := blockDiagonal (fun _ : Fin K => A)
  let d : Fin L × Fin K → ℝ := fun i => (A⁻¹ *ᵥ fun r' => C r' i.2) i.1
  have hd : B *ᵥ d = fun i => C i.1 i.2 := by
    funext ⟨j, k⟩
    rw [blockDiagonal_mulVec_apply_loopWick]
    change (A *ᵥ (A⁻¹ *ᵥ fun r' => C r' k)) j = _
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
      one_mulVec]
  change (B⁻¹ *ᵥ fun i => C i.1 i.2) (r, c) = d (r, c)
  have hB := posDef_blockDiagonal_loopWick (K := K) hA
  rw [← hd, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.det_pos.ne'),
    one_mulVec]

/-- P1.5 spatial Stein identity. -/
theorem integral_lin_mul_eval_quadForm_add_cpow {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w ∈ slitPlane) {s : ℂ}
    (P : MvPolynomial (Fin L × Fin 3) ℂ)
    (hs : (P.totalDegree : ℝ) + 3 * L + 1 < 2 * s.re) (C : Fin L → Fin 3 → ℝ) :
    ∫ v : Fin L → Fin 3 → ℝ, ((∑ r, ∑ c, C r c * v r c : ℝ) : ℂ) *
        MvPolynomial.eval (fun rc => (v rc.1 rc.2 : ℂ)) P *
        (((quadForm A v : ℝ) : ℂ) + w) ^ (-s) =
      (1 / (2 * (s - 1))) * ∫ v : Fin L → Fin 3 → ℝ,
        MvPolynomial.eval (fun rc => (v rc.1 rc.2 : ℂ))
            (∑ r, ∑ c, (((A⁻¹ *ᵥ fun r' => C r' c) r : ℝ) : ℂ) •
              MvPolynomial.pderiv (r, c) P) *
          (((quadForm A v : ℝ) : ℂ) + w) ^ (-(s - 1)) := by
  let e := MeasurableEquiv.curry (Fin L) (Fin 3) ℝ
  have he : MeasurePreserving e volume volume := measurePreserving_loopWick_curry L 3
  let B := blockDiagonal (fun _ : Fin 3 => A)
  let c : Fin L × Fin 3 → ℝ := fun i => C i.1 i.2
  have hs' : (P.totalDegree : ℝ) + Fintype.card (Fin L × Fin 3) + 1 < 2 * s.re := by
    simpa [Fintype.card_prod, mul_comm 3 (L : ℝ)] using hs
  have h := integral_dot_mul_eval_quadratic_cpow_loopWick
    (posDef_blockDiagonal_loopWick hA) hw P hs' c
  have hq (x : Fin L × Fin 3 → ℝ) : x ⬝ᵥ B *ᵥ x = quadForm A (e x) := by
    rw [quadForm_eq_columns_loopWick, dotProduct_blockDiagonal_loopWick]
    rfl
  have hd (x : Fin L × Fin 3 → ℝ) :
      c ⬝ᵥ x = ∑ r, ∑ k, C r k * e x r k := by
    simp [dotProduct, Fintype.sum_prod_type, c, e]
  have hP : (∑ i, ((B⁻¹ *ᵥ c) i : ℂ) • pderiv i P) =
      ∑ r, ∑ k, (((A⁻¹ *ᵥ fun r' => C r' k) r : ℝ) : ℂ) • pderiv (r, k) P := by
    rw [Fintype.sum_prod_type]
    simp only [B, c, loopWick_block_inverse_apply hA]
  change (∫ x, ((c ⬝ᵥ x : ℝ) : ℂ) * eval (fun i => (x i : ℂ)) P *
      (((x ⬝ᵥ B *ᵥ x : ℝ) : ℂ) + w) ^ (-s)) =
    (1 / (2 * (s - 1))) * ∫ x, eval (fun i => (x i : ℂ))
      (∑ i, ((B⁻¹ *ᵥ c) i : ℂ) • pderiv i P) *
      (((x ⬝ᵥ B *ᵥ x : ℝ) : ℂ) + w) ^ (-(s - 1)) at h
  simp only [hq, hd, hP] at h
  rw [← he.integral_comp', ← he.integral_comp']
  exact h

/-- Both energy Stein integrands are absolutely integrable under the hypotheses of P1.4. -/
theorem integrable_energy_stein_loopWick {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w.im < 0) {n : ℕ} (hn2 : 2 ≤ n)
    (P : MvPolynomial (Fin L) ℂ) (hn : P.totalDegree + L + 1 < 2 * n) (c : Fin L → ℝ) :
    Integrable (fun t : Fin L → ℝ =>
      ((c ⬝ᵥ t : ℝ) : ℂ) * eval (fun r => (t r : ℂ)) P *
        ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ n)⁻¹) ∧
    Integrable (fun t : Fin L → ℝ => eval (fun r => (t r : ℂ))
      (∑ r, (((A⁻¹ *ᵥ c) r : ℝ) : ℂ) • pderiv r P) *
        ((-((t ⬝ᵥ A *ᵥ t : ℝ) : ℂ) + w) ^ (n - 1))⁻¹) := by
  have hw' : -w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simpa using hw.ne))
  have hs : (P.totalDegree : ℝ) + Fintype.card (Fin L) + 1 < 2 * (n : ℂ).re := by
    simp only [Fintype.card_fin, natCast_re]
    exact_mod_cast hn
  have hn' : (((n - 1 : ℕ) : ℂ)) = (n : ℂ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · simpa only [loopWick_neg_kernel, mul_left_comm] using
      (integrable_dot_mul_eval_quadratic_cpow_loopWick hA hw' P hs c).const_mul ((-1 : ℂ) ^ n)
  · simpa only [loopWick_neg_kernel, hn', mul_left_comm] using
      (integrable_eval_directional_pderiv_loopWick hA hw' P hs (A⁻¹ *ᵥ c)).const_mul
        ((-1 : ℂ) ^ (n - 1))

/-- Both spatial Stein integrands are absolutely integrable under the hypotheses of P1.5. -/
theorem integrable_spatial_stein_loopWick {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ}
    (hA : A.PosDef) {w : ℂ} (hw : w ∈ slitPlane) {s : ℂ}
    (P : MvPolynomial (Fin L × Fin 3) ℂ)
    (hs : (P.totalDegree : ℝ) + 3 * L + 1 < 2 * s.re) (C : Fin L → Fin 3 → ℝ) :
    Integrable (fun v : Fin L → Fin 3 → ℝ =>
      ((∑ r, ∑ c, C r c * v r c : ℝ) : ℂ) * eval (fun rc => (v rc.1 rc.2 : ℂ)) P *
        (((quadForm A v : ℝ) : ℂ) + w) ^ (-s)) ∧
    Integrable (fun v : Fin L → Fin 3 → ℝ => eval (fun rc => (v rc.1 rc.2 : ℂ))
      (∑ r, ∑ c, (((A⁻¹ *ᵥ fun r' => C r' c) r : ℝ) : ℂ) • pderiv (r, c) P) *
        (((quadForm A v : ℝ) : ℂ) + w) ^ (-(s - 1))) := by
  let e := MeasurableEquiv.curry (Fin L) (Fin 3) ℝ
  have he : MeasurePreserving e volume volume := measurePreserving_loopWick_curry L 3
  let B := blockDiagonal (fun _ : Fin 3 => A)
  let c : Fin L × Fin 3 → ℝ := fun i => C i.1 i.2
  have hB : B.PosDef := posDef_blockDiagonal_loopWick hA
  have hs' : (P.totalDegree : ℝ) + Fintype.card (Fin L × Fin 3) + 1 < 2 * s.re := by
    simpa [Fintype.card_prod, mul_comm 3 (L : ℝ)] using hs
  have hq (x : Fin L × Fin 3 → ℝ) : x ⬝ᵥ B *ᵥ x = quadForm A (e x) := by
    rw [quadForm_eq_columns_loopWick, dotProduct_blockDiagonal_loopWick]
    rfl
  have hd (x : Fin L × Fin 3 → ℝ) :
      c ⬝ᵥ x = ∑ r, ∑ k, C r k * e x r k := by
    simp [dotProduct, Fintype.sum_prod_type, c, e]
  have hP : (∑ i, ((B⁻¹ *ᵥ c) i : ℂ) • pderiv i P) =
      ∑ r, ∑ k, (((A⁻¹ *ᵥ fun r' => C r' k) r : ℝ) : ℂ) • pderiv (r, k) P := by
    rw [Fintype.sum_prod_type]
    simp only [B, c, loopWick_block_inverse_apply hA]
  constructor
  · apply (he.integrable_comp_emb e.measurableEmbedding).1
    have h := integrable_dot_mul_eval_quadratic_cpow_loopWick hB hw P hs' c
    simp only [hq, hd] at h
    exact h
  · apply (he.integrable_comp_emb e.measurableEmbedding).1
    have h := integrable_eval_directional_pderiv_loopWick hB hw P hs' (B⁻¹ *ᵥ c)
    simp only [hq, hP] at h
    exact h

end QED.Integration.LoopWick

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.GradedProof.LeptonFamilies.Contour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for turning the shifted energy contour to the imaginary axis
-/

@[expose] public section

open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical

namespace QED.PowerCounting

noncomputable section

variable {L : ℕ}

/-- The slopes used to turn the shifted contour have bounded size and positive imaginary part. -/
def EnergySlope (z : ℂ) : Prop := 1 / 4 ≤ z.im ∧ ‖z‖ ≤ 10

/-- The relative rotation rectangle, multiplied by the initial slope, stays in these bounds. -/
theorem energySlope_rect {z : ℂ} (hz : z ∈ rotRect 3) : EnergySlope (zeta * z) := by
  rcases hz with ⟨h₁, h₂, h₃, h₄⟩
  constructor
  · simp only [Complex.mul_im, zeta, add_re, add_im, one_re, one_im, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re, I_im]
    linarith
  · rw [norm_mul]
    have hzeta : ‖zeta‖ ≤ 2 := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      norm_num [zeta]
    have hnorm : ‖z‖ ≤ 5 := by
      apply (Complex.norm_le_abs_re_add_abs_im z).trans
      rw [abs_of_nonneg (by linarith : 0 ≤ z.re), abs_of_nonneg h₃]
      linarith
    nlinarith [norm_nonneg z, norm_nonneg zeta]

/-- In particular the imaginary axis is an allowed slope. -/
theorem energySlope_I : EnergySlope I := by
  norm_num [EnergySlope]

private theorem pole_estimate {z : ℂ} (hz : EnergySlope z) {U b : ℝ}
    (hU : 0 ≤ U - b^2) (t : ℝ) :
    U - b^2 + t^2 / 16 ≤ 80 * ‖pole U b 0 z t‖ := by
  let D := pole U b 0 z t
  have him : 0 ≤ z.im := by linarith [hz.1]
  have him' : z.im ≤ 10 := (Complex.im_le_norm z).trans hz.2
  have hre : |z.re| ≤ 10 := (Complex.abs_re_le_norm z).trans hz.2
  have h₁ : z.im * D.re ≤ 10 * ‖D‖ :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm D) him).trans
      (mul_le_mul_of_nonneg_right him' (norm_nonneg D))
  have h₂ : -(z.re * D.im) ≤ 10 * ‖D‖ := by
    calc
      _ ≤ |z.re * D.im| := neg_le_abs _
      _ = |z.re| * |D.im| := abs_mul _ _
      _ ≤ 10 * ‖D‖ := mul_le_mul hre (Complex.abs_im_le_norm D)
        (abs_nonneg _) (by norm_num)
  have hs : (1/16 : ℝ) ≤ z.re^2 + z.im^2 := by
    nlinarith [hz.1, sq_nonneg z.re]
  have ht : t^2 / 16 ≤ (z.re^2 + z.im^2)*t^2 := by
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg t)]
  have hp : (1/4 : ℝ) * (U-b^2 + t^2/16) ≤
      z.im * (U-b^2 + (z.re^2+z.im^2)*t^2) :=
    mul_le_mul hz.1 (add_le_add le_rfl ht) (by positivity) him
  have he := pole_identity U b 0 z t
  change z.im * D.re - z.re * D.im =
    z.im * (U-b^2 + (z.re^2+z.im^2)*t^2) + z.re * 0 at he
  linarith

/-- The full squared line momentum is bounded by the denominator on each allowed slope. -/
theorem energy_space_bound {z : ℂ} (hz : EnergySlope z) {δ b m : ℝ} {r q : Space}
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hg : δ * (1+‖r‖^2) ≤ sq3 (r+q) + m^2 - b^2)
    {M : ℝ} (hm : m^2 ≤ M^2) (t : ℝ) :
    (1+‖pack t r‖)^2 ≤ (3840 / δ) * ‖denC M 0 (mk (z*t+b) (r+q))‖ := by
  rw [pole_eq, div_mul_eq_mul_div, le_div_iff₀ hδ]
  have hU : 0 ≤ sq3 (r+q) + M^2 - b^2 :=
    (show 0 ≤ δ * (1+‖r‖^2) by positivity).trans (by linarith)
  have ht : δ * t^2 ≤ t^2 := by nlinarith [sq_nonneg t]
  have hd := pole_estimate hz hU t
  have hp := mul_le_mul_of_nonneg_left (pack_upper t r) hδ.le
  nlinarith only [hp, ht, hg, hm, hd, hU, sq_nonneg t]

/-- No line carrying an allowed mass meets its pole during the final rotation. -/
theorem Gap.energy_ne {a : Row L} {q : Vec} {θ : Shift L} {m δ M : ℝ}
    (h : Gap a q θ m δ) (hm : m^2 ≤ M^2) {z : ℂ} (hz : EnergySlope z)
    (τ : Times L) (v : Spaces L) :
    denC M 0 (lc a q (move θ z τ v)) ≠ 0 := by
  rw [move_line]
  intro he
  have hb := energy_space_bound hz h.positive h.small (h.margin v) hm (reading a τ)
  rw [he, norm_zero, mul_zero] at hb
  exact (not_lt_of_ge hb (by positivity)).elim

private theorem energy_linear {z : ℂ} (hz : EnergySlope z) {b m : ℝ} {r q : Space}
    (h : b^2 ≤ sq3 (r+q) + m^2) (t : ℝ) :
    1 + ‖mk (z*t+b) (r+q)‖ ≤ (14+|m|+3*‖q‖) * (1+‖pack t r‖) := by
  have hnorm : ‖z*t+b‖ ≤ 10*|t|+|b| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right hz.2 (abs_nonneg _)) le_rfl
  have hi := components t r
  linarith only [QED.ChainProof.SetALinkV.norm_mk_le (z*t+b) (r+q), hnorm,
    norm_add_le r q, hi.1, hi.2, norm_nonneg (pack t r), offset_bound h,
    mul_nonneg (abs_nonneg m) (norm_nonneg (pack t r)),
    mul_nonneg (norm_nonneg q) (norm_nonneg (pack t r))]

/-- A numerator and list of denominators satisfy the same power count throughout the turn. -/
theorem Gap.energy_bound {a : Row L} {q : Vec} {θ : Shift L} {m δ : ℝ}
    (h : Gap a q θ m δ) {N : CVec → ℂ} {d : ℕ} {C : ℝ} {l : List ℝ}
    (hC : 0 ≤ C) (hN : ∀ w, ‖N w‖ ≤ C * (1+‖w‖)^d) (hd : d ≤ 2*l.length)
    (hl : ∀ M ∈ l, m^2 ≤ M^2) {z : ℂ} (hz : EnergySlope z)
    (τ : Times L) (v : Spaces L) :
    let w := lc a q (move θ z τ v)
    ‖N w * dProdC 0 l w‖ ≤
      prices C (14+|m|+3*‖Fin.tail q‖) d l (fun _ => 3840/δ) *
        ((1+‖pack (reading a τ) (reading a v)‖)^(2*l.length-d))⁻¹ := by
  simp only [move_line]
  have hδ := h.positive
  exact price_bound hC hN hd 0 _ (by positivity)
    (energy_linear hz (show offset a q θ v ^ 2 ≤
      sq3 (reading a v + Fin.tail q) + m^2 by
      linarith only [h.margin v, show 0 ≤ δ * (1+‖reading a v‖^2) by positivity]) _)
    (fun _ => by positivity)
    (fun M hM => energy_space_bound hz hδ h.small (h.margin v) (hl M hM) _)

/-- A spatially dependent continuous real shift gives a continuous contour of any fixed slope. -/
theorem energy_move_cont {θ : Shift L} (hθ : Continuous θ) (z : ℂ) :
    Continuous (fun x : Loops L => move θ z (times x) (spaces x)) := by
  have hs : Continuous (spaces (L:=L)) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j.succ).comp (continuous_apply i)
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun j => ?_) μ
  · simp only [move, mk_zero, times]
    exact (continuous_const.mul (continuous_ofReal.comp
      ((continuous_apply 0).comp (continuous_apply i)))).add
        (continuous_ofReal.comp ((continuous_apply i).comp (hθ.comp hs)))
  · simp only [move, QED.ChainProof.RepsIntBB.mk, Fin.cons_succ, spaces, Fin.tail]
    exact continuous_ofReal.comp ((continuous_apply j.succ).comp (continuous_apply i))

end

end QED.PowerCounting

end

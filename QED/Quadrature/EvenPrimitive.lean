/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TwoLoop.VacuumPolarizationUnitLimit
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The integral with the weight of the vacuum polarization as a solution of a differential equation

With `T = 4 / (1 - v²)` the integral of `rho u * g (4 / (1 - u²))` over `u` in `(0, v)` is `v` times
a function `evenK g T`, because the integrand is even in `u`. If `g` is holomorphic for `Re T > 0`,
`evenK g` is holomorphic there too, also at `T = 4`, where `v = 0`; it solves
`K' = (T + 2) / (3 T²) g - 2 / (T (T - 4)) K` (`hasDerivAt_evenK`).

The solutions of the homogeneous equation are the multiples of `1 / v`. On a path in the half plane
`Im T ≥ 0` around `T = 4`, from a point of `(0, 4)` to a point of `(4, ∞)`, the ratio of the two
values of such a solution is purely imaginary (`exists_homogeneous`). So a real start value of `K`
at a point of `(0, 4)` need not be known: it has no influence on the real part at the end.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open QED.TwoLoop.VPUnit (rho)

namespace QED.Quadrature

noncomputable section

/-- The integrand as a function of `w = v²`. -/
def evenQ (G : ℂ → ℂ) (w : ℂ) : ℂ := w * (1 - w / 3) / (1 - w) * G (4 / (1 - w))

/-- **The integral divided by `v`**, as a function of `T = 4 / (1 - v²)`. -/
def evenK (G : ℂ → ℂ) (T : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, evenQ G ((1 - 4 / T) * (s : ℂ) ^ 2)

variable {G : ℂ → ℂ}

theorem re_div_pos {z : ℂ} (h : 0 < z.re) : 0 < (4 / z).re := by
  have hz : z ≠ 0 := fun e => by simp [e] at h
  rw [Complex.div_re]
  have := Complex.normSq_pos.2 hz
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, zero_div, add_zero]
  positivity

theorem differentiableOn_evenQ (hG : DifferentiableOn ℂ G {z | 0 < z.re}) :
    DifferentiableOn ℂ (evenQ G) {w | w.re < 1} := by
  intro w hw
  have h1 : 0 < (1 - w).re := by simpa using hw
  have hne : 1 - w ≠ 0 := fun e => by simp [e] at h1
  have hd : DifferentiableAt ℂ (fun w : ℂ => 4 / (1 - w)) w :=
    (differentiableAt_const _).div (by fun_prop) hne
  have hg : DifferentiableAt ℂ G (4 / (1 - w)) := hG.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (re_div_pos h1))
  exact ((DifferentiableAt.div (by fun_prop) (by fun_prop) hne).mul
    (hg.comp w hd)).differentiableWithinAt

theorem isOpen_left : IsOpen {w : ℂ | w.re < 1} := isOpen_lt Complex.continuous_re continuous_const

private theorem mul_lt_one' {x t : ℝ} (hx : x < 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) : x * t < 1 := by
  rcases le_total x 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h h0).trans_lt one_pos
  · exact (mul_le_of_le_one_right h h1).trans_lt hx

theorem mem_left {w : ℂ} (hw : w.re < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (w * (s : ℂ) ^ 2).re < 1 := by
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  exact mul_lt_one' hw (sq_nonneg s) (pow_le_one₀ hs.1 hs.2)

/-- The equation in the variable `w`. -/
theorem hasDerivAt_scaled {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q {w | w.re < 1}) {w : ℂ}
    (hw : w.re < 1) : ∃ K' : ℂ, HasDerivAt (fun w => ∫ s in (0 : ℝ)..1, q (w * (s : ℂ) ^ 2)) K' w ∧
      2 * w * K' + ∫ s in (0 : ℝ)..1, q (w * (s : ℂ) ^ 2) = q w := by
  have hqa := hq.analyticOnNhd isOpen_left
  have hdc : ContinuousOn (deriv q) {w | w.re < 1} := hqa.deriv.continuousOn
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_left.mem_nhds hw)
  have hcont : ContinuousOn (fun p : ℂ × ℝ => deriv q (p.1 * (p.2 : ℂ) ^ 2) * (p.2 : ℂ) ^ 2)
      (Metric.closedBall w ε ×ˢ Icc 0 1) :=
    (hdc.comp (by fun_prop) fun p hp => mem_left (hb hp.1) hp.2).mul (by fun_prop)
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall w ε).prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hcq (x : ℂ) (hx : x.re < 1) : ContinuousOn (fun s : ℝ => q (x * (s : ℂ) ^ 2)) (uIcc 0 1) :=
    hu ▸ hq.continuousOn.comp (by fun_prop) fun s hs => mem_left hx hs
  have hcd : ContinuousOn (fun s : ℝ => deriv q (w * (s : ℂ) ^ 2) * (s : ℂ) ^ 2) (uIcc 0 1) :=
    hu ▸ (hdc.comp (by fun_prop) fun s hs => mem_left hw hs).mul (by fun_prop)
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x (s : ℝ) => q (x * (s : ℂ) ^ 2))
    (F' := fun x (s : ℝ) => deriv q (x * (s : ℂ) ^ 2) * (s : ℂ) ^ 2) (x₀ := w) (a := 0) (b := 1)
    (bound := fun _ => C) (Metric.ball_mem_nhds w hε) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨_, hd.2, ?_⟩
    have hint := (hcq w hw).intervalIntegrable (μ := volume)
    have hint' := hcd.intervalIntegrable (μ := volume)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hint'.const_mul _) hint]
    have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s : ℂ) * q (w * (s : ℂ) ^ 2))
        (2 * w * (deriv q (w * (s : ℂ) ^ 2) * (s : ℂ) ^ 2) + q (w * (s : ℂ) ^ 2)) s := by
      intro s hs
      have h2 : HasDerivAt q (deriv q (w * (s : ℂ) ^ 2)) (w * (s : ℂ) ^ 2) :=
        (hqa _ (mem_left hw (hu ▸ hs))).differentiableAt.hasDerivAt
      have h3 : HasDerivAt (fun z : ℂ => w * z ^ 2) (w * (2 * (s : ℂ))) s := by
        simpa using ((hasDerivAt_id (s : ℂ)).fun_pow 2).const_mul w
      have h4 := ((hasDerivAt_id (s : ℂ)).fun_mul (h2.comp (s : ℂ) h3)).comp_ofReal
      refine h4.congr_deriv ?_
      simp only [id, Function.comp]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 ((hint'.const_mul _).add hint)]
    simp
  · filter_upwards [isOpen_left.mem_nhds hw] with x hx
    exact ((hcq x hx).intervalIntegrable (μ := volume)).aestronglyMeasurable_restrict_uIoc
  · exact (hcq w hw).intervalIntegrable
  · exact (hcd.intervalIntegrable (μ := volume)).aestronglyMeasurable_restrict_uIoc
  · refine .of_forall fun s hs x hx => ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact hC (x, s) ⟨Metric.ball_subset_closedBall hx, ⟨hs.1.le, hs.2⟩⟩
  · exact intervalIntegrable_const
  · refine .of_forall fun s hs x hx => ?_
    rw [uIoc_of_le zero_le_one] at hs
    have h2 := (hqa _ (mem_left (hb (Metric.ball_subset_closedBall hx))
      ⟨hs.1.le, hs.2⟩)).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun z : ℂ => z * (s : ℂ) ^ 2) ((s : ℂ) ^ 2) x := by
      simpa using (hasDerivAt_id x).mul_const ((s : ℂ) ^ 2)
    exact h2.comp x h3

/-- **The differential equation of `evenK`.** -/
theorem hasDerivAt_evenK (hG : DifferentiableOn ℂ G {z | 0 < z.re}) {T : ℂ} (hT : 0 < T.re)
    (h4 : T ≠ 4) : HasDerivAt (evenK G)
      ((T + 2) / (3 * T ^ 2) * G T - 2 / (T * (T - 4)) * evenK G T) T := by
  have h0 : T ≠ 0 := fun e => by simp [e] at hT
  have hw : (1 - 4 / T).re < 1 := by
    rw [Complex.sub_re, Complex.one_re]; linarith [re_div_pos hT]
  obtain ⟨K', h1, h2⟩ := hasDerivAt_scaled (differentiableOn_evenQ hG) hw
  have h3 : HasDerivAt (fun T : ℂ => 1 - 4 / T) (4 / T ^ 2) T := by
    have := ((hasDerivAt_const T (4 : ℂ)).fun_div (hasDerivAt_id T) h0).const_sub 1
    refine this.congr_deriv ?_
    simp only [id]; ring
  have h5 := h1.comp T h3
  refine h5.congr_deriv ?_
  have h6 : T - 4 ≠ 0 := sub_ne_zero.2 h4
  change 2 * (1 - 4 / T) * K' + evenK G T = evenQ G (1 - 4 / T) at h2
  have e1 : evenQ G (1 - 4 / T) = (T - 4) * (T + 2) / (6 * T) * G T := by
    rw [evenQ, show 4 / (1 - (1 - 4 / T)) = T by field_simp; ring]
    field_simp
    ring
  rw [e1] at h2
  field_simp at h2 ⊢
  linear_combination h2

/-- `evenK` is differentiable in the half plane, also at `T = 4`. -/
theorem differentiableAt_evenK (hG : DifferentiableOn ℂ G {z | 0 < z.re}) {T : ℂ}
    (hT : 0 < T.re) : DifferentiableAt ℂ (evenK G) T := by
  have h0 : T ≠ 0 := fun e => by simp [e] at hT
  have hw : (1 - 4 / T).re < 1 := by
    rw [Complex.sub_re, Complex.one_re]; linarith [re_div_pos hT]
  obtain ⟨K', h1, -⟩ := hasDerivAt_scaled (differentiableOn_evenQ hG) hw
  have h3 : DifferentiableAt ℂ (fun T : ℂ => 1 - 4 / T) T := by fun_prop (disch := exact h0)
  exact (h1.comp T h3.hasDerivAt).differentiableAt

/-- `evenK` is real at real points if `G` is. -/
theorem evenK_ofReal {g : ℝ → ℝ} (hg : ∀ T : ℝ, 0 < T → G T = g T) {T : ℝ} (hT : 0 < T) :
    evenK G T = ((∫ s in (0 : ℝ)..1, (1 - 4 / T) * s ^ 2 * (1 - (1 - 4 / T) * s ^ 2 / 3) /
      (1 - (1 - 4 / T) * s ^ 2) * g (4 / (1 - (1 - 4 / T) * s ^ 2)) : ℝ) : ℂ) := by
  rw [evenK, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hw : 0 < 1 - (1 - 4 / T) * s ^ 2 := by
    have h2 : 0 < 4 / T := by positivity
    exact sub_pos.2 (mul_lt_one' (by linarith) (sq_nonneg s) (pow_le_one₀ hs.1 hs.2))
  have h := hg (4 / (1 - (1 - 4 / T) * s ^ 2)) (by positivity)
  simp only [evenQ]
  push_cast at h ⊢
  rw [h]

/-- **The integral over the weight** up to `v` is `v` times the function `evenK` at
`T = 4 / (1 - v²)`. -/
theorem integral_rho {g : ℝ → ℝ} (hg : ∀ T : ℝ, 0 < T → G T = g T) {v : ℝ} (hv : 0 < v)
    (hv1 : v < 1) : ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2)) =
      v * (evenK G ((4 / (1 - v ^ 2) : ℝ) : ℂ)).re := by
  have h0 : 0 < 1 - v ^ 2 := by nlinarith
  rw [evenK_ofReal hg (by positivity), Complex.ofReal_re]
  have h1 : 1 - 4 / (4 / (1 - v ^ 2)) = v ^ 2 := by
    rw [div_div_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)]; ring
  have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun u => rho u * g (4 / (1 - u ^ 2))) hv.ne'
  rw [mul_zero, mul_one] at h2
  have h3 : ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2)) =
      v * ∫ s in (0 : ℝ)..1, rho (v * s) * g (4 / (1 - (v * s) ^ 2)) := by
    rw [h2, smul_eq_mul, mul_inv_cancel_left₀ hv.ne']
  rw [h3, h1]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [rho, mul_pow]

/-! ### The homogeneous equation -/

/-- **The solution `1 / v` around `T = 4`.** The branch is the one that is differentiable for
`Im T ≥ 0`. It is `1` at the point `a` of `(0, 4)` and purely imaginary for real `T > 4`. -/
theorem exists_homogeneous {a : ℝ} (ha : 0 < a) (ha4 : a < 4) : ∃ h : ℂ → ℂ, h a = 1 ∧
    (∀ T : ℂ, 0 ≤ T.im → T ≠ 0 → T ≠ 4 → HasDerivAt h (-(2 / (T * (T - 4)) * h T)) T) ∧
      ∀ T : ℝ, 4 < T → (h T).re = 0 := by
  set f : ℂ → ℂ := fun T => (-Complex.I * (1 - 4 / T)) ^ (-(1 / 2) : ℂ) with hf
  have hslit : ∀ T : ℂ, 0 ≤ T.im → T ≠ 0 → T ≠ 4 →
      -Complex.I * (1 - 4 / T) ∈ Complex.slitPlane := by
    intro T h1 h2 h3
    have hn := Complex.normSq_pos.2 h2
    have e1 : (4 / T).im = -(4 * T.im / Complex.normSq T) := by
      rw [Complex.div_im]; simp
    rw [Complex.mem_slitPlane_iff]
    have e2 : (-Complex.I * (1 - 4 / T)).re = -(4 / T).im := by simp
    have e3 : (-Complex.I * (1 - 4 / T)).im = -(1 - (4 / T).re) := by simp
    rw [e2, e3, e1, neg_neg]
    rcases h1.eq_or_lt with h | h
    · right
      intro h4
      have h5 : (4 / T) = 1 := by
        apply Complex.ext
        · rw [Complex.one_re]; linarith
        · rw [e1, ← h]; simp
      exact h3 (by rwa [div_eq_one_iff_eq h2, eq_comm] at h5)
    · left; positivity
  have hne : ∀ T : ℂ, 0 ≤ T.im → T ≠ 0 → T ≠ 4 → f T ≠ 0 := fun T h1 h2 h3 => by
    rw [hf]
    simp only [ne_eq, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (Complex.slitPlane_ne_zero (hslit T h1 h2 h3))
  have hsq : ∀ T : ℂ, 0 ≤ T.im → T ≠ 0 → T ≠ 4 → f T ^ 2 = (-Complex.I * (1 - 4 / T))⁻¹ := by
    intro T h1 h2 h3
    have h4 := Complex.slitPlane_ne_zero (hslit T h1 h2 h3)
    rw [hf, ← Complex.cpow_nat_mul]
    norm_num [Complex.cpow_neg_one]
  have hder : ∀ T : ℂ, 0 ≤ T.im → T ≠ 0 → T ≠ 4 →
      HasDerivAt f (-(2 / (T * (T - 4)) * f T)) T := by
    intro T h1 h2 h3
    have hs := hslit T h1 h2 h3
    have h4 := Complex.slitPlane_ne_zero hs
    have h5 : HasDerivAt (fun T : ℂ => -Complex.I * (1 - 4 / T)) (-Complex.I * (4 / T ^ 2)) T := by
      have := (((hasDerivAt_const T (4 : ℂ)).fun_div (hasDerivAt_id T) h2).const_sub 1).const_mul
        (-Complex.I)
      refine this.congr_deriv ?_
      simp only [id]; ring
    refine (h5.cpow_const (c := (-(1 / 2) : ℂ)) hs).congr_deriv ?_
    rw [Complex.cpow_sub _ _ h4, Complex.cpow_one]
    have h6 : T - 4 ≠ 0 := sub_ne_zero.2 h3
    have h7 : 1 - 4 / T = (T - 4) / T := by field_simp
    change -(1 / 2) * (f T / (-Complex.I * (1 - 4 / T))) * (-Complex.I * (4 / T ^ 2)) = _
    rw [h7]
    field_simp
    ring
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have a4 : (a : ℂ) ≠ 4 := by exact_mod_cast ha4.ne
  have hfa := hne a (by simp) a0 a4
  refine ⟨fun T => f T / f a, div_self hfa, fun T h1 h2 h3 => ?_, fun T hT => ?_⟩
  · refine ((hder T h1 h2 h3).div_const (f a)).congr_deriv ?_
    ring
  · have t0 : (T : ℂ) ≠ 0 := by exact_mod_cast (by linarith : T ≠ 0)
    have t4 : (T : ℂ) ≠ 4 := by exact_mod_cast hT.ne'
    have e1 : (f T / f a) ^ 2 = (((1 - 4 / a) / (1 - 4 / T) : ℝ) : ℂ) := by
      rw [div_pow, hsq T (by simp) t0 t4, hsq a (by simp) a0 a4]
      push_cast
      rw [mul_inv, mul_inv, mul_div_mul_left _ _ (by simp), inv_div_inv]
    have e2 : (1 - 4 / a) / (1 - 4 / T) < 0 := by
      refine div_neg_of_neg_of_pos ?_ ?_
      · rw [sub_neg, lt_div_iff₀ ha]; linarith
      · rw [sub_pos, div_lt_one (by linarith)]; exact hT
    set z := f T / f a
    have e3 := congrArg Complex.re e1
    have e4 := congrArg Complex.im e1
    rw [Complex.ofReal_re, pow_two, Complex.mul_re] at e3
    rw [Complex.ofReal_im, pow_two, Complex.mul_im] at e4
    have e5 : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.1 e5 with h | h
    · exact h
    · exfalso
      rw [h] at e3
      nlinarith [mul_self_nonneg z.re]

end

end QED.Quadrature
end

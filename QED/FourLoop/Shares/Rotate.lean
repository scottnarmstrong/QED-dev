/-
Released under Apache 2.0.
-/
module

public import QED.Integration.ThreeLoopRotation
public import QED.FourLoop.PowerCounting.BendPole
public import QED.FourLoop.Shares.Polar
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the contour `zeta ℝ` to the imaginary axis

A function of the photon energy that is holomorphic on the sector between the line `zeta ℝ` and the
imaginary axis, with decay `(1+|x|)⁻⁵` in four dimensions, has the same four-dimensional integral on
both lines.
-/

@[expose] public section
open MeasureTheory Set Complex Filter Topology
open QED.Integration.ThreeLoop QED.PowerCounting
namespace QED.FourLoop.Shares
noncomputable section

/-- The sector contains the points `zeta z t` for `z` in this rectangle. -/
abbrev sector : Set ℂ := rotRect (21/10)

theorem one_sector : (1:ℂ) ∈ sector := one_mem_rotRect (by norm_num)
theorem two_sector : (1+((2:ℝ):ℂ)*I) ∈ sector := one_add_mem_rotRect (by norm_num) (by norm_num)

theorem zeta_turn : zeta*(1+((2:ℝ):ℂ)*I) = (5/2:ℝ)*I := by
  unfold zeta
  push_cast
  linear_combination I_sq

structure Rotates (G : ℂ → (Fin 3 → ℝ) → ℂ) : Prop where
  diff : ∀ z ∈ sector, ∀ (t : ℝ) y, DifferentiableAt ℂ (fun k => G k y) (zeta*z*t)
  cont : ∀ z ∈ sector, Continuous fun x : Fin 4 → ℝ => G (zeta*z*x 0) (Fin.tail x)
  bound : ∃ C, ∀ z ∈ sector, ∀ x : Fin 4 → ℝ,
    ‖G (zeta*z*x 0) (Fin.tail x)‖ ≤ C * (1+‖x‖)^(-5:ℤ)

variable {G : ℂ → (Fin 3 → ℝ) → ℂ}

theorem decay_four : Integrable fun x : Fin 4 → ℝ => (1+‖x‖)^(-5:ℤ) := by
  have h := integrable_one_add_norm (E:=Fin 4 → ℝ) (μ:=volume) (r:=5) (by simp; norm_num)
  refine h.congr (.of_forall fun x => ?_)
  change (1+‖x‖)^(-(5:ℝ)) = (1+‖x‖)^(-5:ℤ)
  rw [← Real.rpow_intCast]
  norm_num

theorem decay_one : Integrable fun x : Fin 1 → ℝ => (1+‖x‖)^(-5:ℤ) := by
  have h := integrable_one_add_norm (E:=Fin 1 → ℝ) (μ:=volume) (r:=5) (by simp)
  refine h.congr (.of_forall fun x => ?_)
  change (1+‖x‖)^(-(5:ℝ)) = (1+‖x‖)^(-5:ℤ)
  rw [← Real.rpow_intCast]
  norm_num

namespace Rotates
variable (h : Rotates G)
include h

theorem integrable {z : ℂ} (hz : z ∈ sector) :
    Integrable fun x : Fin 4 → ℝ => G (zeta*z*x 0) (Fin.tail x) := by
  obtain ⟨C,hC⟩ := h.bound
  exact (decay_four.const_mul C).mono' (h.cont z hz).aestronglyMeasurable (.of_forall (hC z hz))

theorem line (y : Fin 3 → ℝ) :
    zeta * ∫ t : ℝ, G (zeta*t) y = (5/2:ℝ)*I * ∫ t : ℝ, G ((5/2:ℝ)*I*t) y := by
  obtain ⟨C,hC⟩ := h.bound
  have hc : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 1 one_sector 0)
    simpa using this
  have hr := integral_eq_rotate (n:=1) (f:=fun z τ => G (zeta*z*(τ 0:ℝ)) y) (h:=21/10) (s:=2)
    (fun z τ r _ => by simp only [Pi.smul_apply,smul_eq_mul,ofReal_mul]; congr 1; ring)
    (by norm_num) (g:=fun τ => C*(1+‖τ‖)^(-5:ℤ)) (decay_one.const_mul C)
    (fun z hz τ => ?_) (fun τ z hz => ?_) (fun z hz => ?_) (by norm_num) (by norm_num)
  · have e := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
      (fun t : ℝ => G (zeta*1*t) y)
    have e' := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
      (fun t : ℝ => G (zeta*(1+((2:ℝ):ℂ)*I)*t) y)
    have hr' : (∫ t : ℝ, G (zeta*1*t) y) =
        (1+((2:ℝ):ℂ)*I)^1 * ∫ t : ℝ, G (zeta*(1+((2:ℝ):ℂ)*I)*t) y := by
      rw [← e,← e']
      exact hr
    rw [mul_one,pow_one] at hr'
    rw [hr',← mul_assoc,zeta_turn]
  · have hx := hC z hz (Fin.cons (τ 0) y)
    simp only [Fin.cons_zero,Fin.tail_cons] at hx
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ hc)
    have hn : ‖τ‖ ≤ ‖(Fin.cons (τ 0) y : Fin 4 → ℝ)‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      rw [Subsingleton.elim i 0]
      exact norm_le_pi_norm (Fin.cons (τ 0) y : Fin 4 → ℝ) 0
    have h1 : 0 < 1+‖τ‖ := by positivity
    rw [zpow_neg,zpow_neg]
    refine inv_anti₀ (zpow_pos h1 _) ?_
    exact zpow_le_zpow_left₀ (by norm_num) h1.le (by linarith)
  · have hf : HasDerivAt (fun w : ℂ => zeta*w*(τ 0:ℝ)) (zeta*1*(τ 0:ℝ)) z :=
      ((hasDerivAt_id z).const_mul zeta).mul_const _
    exact DifferentiableAt.comp (g:=fun k => G k y) z (h.diff z hz _ y) hf.differentiableAt
  · have hx : Continuous fun τ : Fin 1 → ℝ => (Fin.cons (τ 0) y : Fin 4 → ℝ) := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using continuous_apply (0 : Fin 1)
      · simpa using continuous_const
    simpa only [Function.comp_def,Fin.cons_zero,Fin.tail_cons] using
      ((h.cont z hz).comp hx).aestronglyMeasurable

/-- **Rotation to the Euclidean contour.** -/
theorem euclid :
    Integrable (fun x : Fin 4 → ℝ => G (I*x 0) (Fin.tail x)) ∧
    zeta * ∫ x : Fin 4 → ℝ, G (zeta*x 0) (Fin.tail x) =
      I * ∫ x : Fin 4 → ℝ, G (I*x 0) (Fin.tail x) := by
  have i1 := h.integrable one_sector
  have i2 := h.integrable two_sector
  simp only [mul_one] at i1
  simp only [zeta_turn] at i2
  -- as integrals over energy and space
  have hs (F : ℝ → (Fin 3 → ℝ) → ℂ) :
      (Integrable (fun x : Fin 4 → ℝ => F (x 0) (Fin.tail x)) ↔
        Integrable (fun p : ℝ × (Fin 3 → ℝ) => F p.1 p.2)) ∧
      ∫ x : Fin 4 → ℝ, F (x 0) (Fin.tail x) = ∫ p : ℝ × (Fin 3 → ℝ), F p.1 p.2 :=
    ⟨split_space.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
        (g:=fun p : ℝ × (Fin 3 → ℝ) => F p.1 p.2),
      split_space.integral_comp' (fun p : ℝ × (Fin 3 → ℝ) => F p.1 p.2)⟩
  have j1 := (hs fun t y => G (zeta*t) y).1.mp i1
  have j2 := (hs fun t y => G ((5/2:ℝ)*I*t) y).1.mp i2
  -- the scaling of the imaginary axis
  let e : ℝ × (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) :=
    (MeasurableEquiv.mulLeft₀ (5/2:ℝ) (by norm_num)).prodCongr (MeasurableEquiv.refl _)
  have j3 : Integrable fun p : ℝ × (Fin 3 → ℝ) => G (I*p.1) p.2 := by
    have hm : Measure.map e volume = ENNReal.ofReal |(5/2:ℝ)⁻¹| •
        (volume : Measure (ℝ × (Fin 3 → ℝ))) := by
      rw [Measure.volume_eq_prod]
      have := Measure.map_prod_map (volume:Measure ℝ) (volume:Measure (Fin 3 → ℝ))
        (measurable_const_mul (5/2:ℝ)) measurable_id
      rw [Real.map_volume_mul_left (by norm_num),Measure.map_id,Measure.prod_smul_left] at this
      exact this.symm
    have hi : Integrable (fun p : ℝ × (Fin 3 → ℝ) => G (I*p.1) p.2) (Measure.map e volume) := by
      rw [integrable_map_equiv]
      refine j2.congr (.of_forall fun p => ?_)
      exact congrArg (fun k => G k p.2)
        (show ((5/2:ℝ):ℂ)*I*p.1 = I*((5/2*p.1:ℝ):ℂ) by push_cast; ring)
    rw [hm] at hi
    refine (integrable_smul_measure ?_ ?_).mp hi
    · simp
    · exact ENNReal.ofReal_ne_top
  refine ⟨(hs fun t y => G (I*t) y).1.mpr j3,?_⟩
  rw [(hs fun t y => G (zeta*t) y).2,(hs fun t y => G (I*t) y).2]
  change zeta * ∫ p, _ ∂(volume.prod volume) = I * ∫ p, _ ∂(volume.prod volume)
  rw [integral_prod_symm _ j1,integral_prod_symm _ j3,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  refine (h.line y).trans ?_
  have hc := Measure.integral_comp_mul_left (fun t : ℝ => G (I*t) y) (5/2)
  have he : (∫ t : ℝ, G ((5/2:ℝ)*I*t) y) = ∫ t : ℝ, G (I*((5/2*t:ℝ):ℂ)) y := by
    refine integral_congr_ae (.of_forall fun t => ?_)
    exact congrArg (fun k => G k y)
      (show ((5/2:ℝ):ℂ)*I*t = I*((5/2*t:ℝ):ℂ) by push_cast; ring)
  rw [he,hc,abs_of_pos (by norm_num),Complex.real_smul]
  push_cast
  ring

end Rotates
end
end QED.FourLoop.Shares
end

/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegDispShellKer.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicPlacements
public import QED.FourLoop.SetOne.CubicShare
public import QED.ChainProof.SetCRegBndAE
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint measurability of the line and its slope, including poles
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)

/-- At a pole of a totalized rational function, continuity of the quotient
would force the numerator to vanish. This keeps the quotient rule valid
for Lean's totalized derivative on the entire parameter space. -/
private theorem quotient {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hn : g x = 0 → f x ≠ 0) (he : ∀ᶠ y in 𝓝[≠] x, g y ≠ 0) :
    deriv (f / g) x = (deriv f x * g x - f x * deriv g x) / (g x) ^ 2 := by
  by_cases h : g x = 0
  · have hd : ¬ DifferentiableAt ℝ (f / g) x := by
      intro d
      have ht := (d.continuousAt.mul hg.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {x}ᶜ))
      apply hn h
      have eq : f x = (f / g) x * g x :=
        tendsto_nhds_unique_of_eventuallyEq
          (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
          (he.mono fun y hy => (div_mul_cancel₀ (f y) hy).symm)
      simpa only [h,mul_zero] using eq
    simp [h,deriv_zero_of_not_differentiableAt hd]
  exact (hf.hasDerivAt.div hg.hasDerivAt h).deriv

private theorem avoid (x c : ℝ) : ∀ᶠ y in 𝓝[≠] x, y + c ≠ 0 := by
  have h : ∀ᶠ y in 𝓝[≠] x, y ≠ -c := by
    by_cases hc : x = -c
    · rw [← hc]; exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin hc
  exact h.mono fun _ hy => fun h₀ => hy (eq_neg_of_add_eq_zero_left h₀)

private def denom (p q T s : ℝ) := (s+p^2)^3 * ((s+max T 4)*(s+q^2)^3)

private theorem measurable_deriv_frac {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf0 : ∀ x, f x = 0 → x = 0) :
    Measurable fun u : ℝ × ℝ => deriv (f / denom p q u.1) u.2 := by
  have hD : Continuous (Function.uncurry (denom p q)) := by
    unfold Function.uncurry denom
    fun_prop
  have h (T s : ℝ) : deriv (f / denom p q T) s =
      (deriv f s * denom p q T s - f s * deriv (denom p q T) s) / (denom p q T s)^2 := by
    refine quotient (hf s) (by unfold denom; fun_prop) ?_ ?_
    · intro hg hs
      rw [hf0 s hs] at hg
      have hT : 0 < max T 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      exact (show 0 < denom p q T 0 by unfold denom; positivity).ne' hg
    · filter_upwards [avoid s (p^2),avoid s (q^2),avoid s (max T 4)] with y h₁ h₂ h₃
      exact mul_ne_zero (pow_ne_zero 3 h₁) (mul_ne_zero h₃ (pow_ne_zero 3 h₂))
  simp_rw [h]
  exact ((((measurable_deriv f).comp measurable_snd).mul hD.measurable).sub
    ((hf.continuous.measurable.comp measurable_snd).mul
      (measurable_deriv_with_param hD))).div (hD.measurable.pow_const 2)

/-- The clipping `max T 4` is immaterial throughout the physical spectral domain. -/
theorem measurable_slope {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    Measurable (fun u : ℝ × ℝ => deriv (line3 1 p q (max u.1 4)) u.2) ∧
    Measurable (fun u : ℝ × ℝ => deriv (fun s => s * line3 1 p q (max u.1 4) s) u.2) := by
  let C := |q^2-p^2|^3
  let f := fun x : ℝ => x^3*C
  have hc : C ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr
    (sub_ne_zero.mpr (pow_lt_pow_left₀ hpq hp.le (by decide : 2 ≠ 0)).ne.symm))
  have hf : Differentiable ℝ f := by unfold f; fun_prop
  have hn (x : ℝ) (hx : f x = 0) : x = 0 :=
    by
      by_contra h
      exact mul_ne_zero (pow_ne_zero 3 h) hc hx
  have e (T : ℝ) : line3 1 p q (max T 4) = f / denom p q T := by
    funext s
    simp only [line3,f,C,Pi.div_apply,denom,one_pow,mul_one,div_pow,div_mul_div_comm]
  constructor
  · simp_rw [e]
    exact measurable_deriv_frac hp (hp.trans hpq) hf hn
  · have e' (T : ℝ) :
        (fun s => s * line3 1 p q (max T 4) s) = (fun s => s * f s) / denom p q T := by
      funext s
      rw [e,Pi.div_apply,Pi.div_apply]
      exact (mul_div_assoc s (f s) _).symm
    simp_rw [e']
    exact measurable_deriv_frac hp (hp.trans hpq) (differentiable_id.mul hf)
      (fun x hx => (mul_eq_zero.mp hx).elim id (hn x))

theorem measurable_seShellVal (m mγ Λ : ℝ) :
    Measurable fun T => seShellVal (line3 m mγ Λ T) m := by
  have hf : StronglyMeasurable fun r : ℝ × ℝ =>
      (1 + r.2) * photonTail (line3 m mγ Λ r.1) (shellArg m r.2) :=
    ((measurable_const.add measurable_snd).mul ((measurable_tail3 m mγ Λ).comp
      (measurable_fst.prodMk ((measurable_shellArg m).comp measurable_snd)))).stronglyMeasurable
  have h := (hf.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  convert h using 1
  funext T
  simp only [seShellVal, intervalIntegral.integral_of_le zero_le_one]

private theorem slope_param (m : ℝ) (R : ℝ → ℝ → ℝ)
    (hP : Measurable fun r : ℝ × ℝ => R r.1 (shellArg m r.2))
    (hT : Measurable fun r : ℝ × ℝ => photonTail (R r.1) (shellArg m r.2)) :
    Measurable fun T => seShellSlope (R T) m := by
  have hf : StronglyMeasurable fun r : ℝ × ℝ =>
      2 * m ^ 2 * r.2 * (1 + r.2) * R r.1 (shellArg m r.2) -
        (1 - r.2) * photonTail (R r.1) (shellArg m r.2) :=
    ((((measurable_const.mul measurable_snd).mul (measurable_const.add measurable_snd)).mul
      hP).sub ((measurable_const.sub measurable_snd).mul hT)).stronglyMeasurable
  have h := (hf.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  simpa only [seShellSlope, intervalIntegral.integral_of_le zero_le_one] using h

private theorem slope_joint (m : ℝ) (R : ℝ → ℝ → ℝ)
    (hP : Measurable fun r : ℝ × ℝ => R r.1 r.2)
    (hT : Measurable fun r : ℝ × ℝ => photonTail (R r.1) r.2) :
    Measurable fun T => seShellSlope (R T) m :=
  slope_param m R
    (hP.comp (measurable_fst.prodMk ((measurable_shellArg m).comp measurable_snd)))
    (hT.comp (measurable_fst.prodMk ((measurable_shellArg m).comp measurable_snd)))

theorem measurable_seShellSlope (m mγ Λ : ℝ) :
    Measurable fun T => seShellSlope (line3 m mγ Λ T) m :=
  slope_joint m (line3 m mγ Λ) (measurable_line3 m mγ Λ) (measurable_tail3 m mγ Λ)

end
end QED.ChainPilot.Cubic
end

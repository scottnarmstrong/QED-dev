/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module


public import QED.FourLoop.SetFourA.Num.BoundHolo
public import QED.FourLoop.SetFourA.Num.BoundPhoton
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import QED.Frozen.ThreeLoop.PiHatTwo

/-!
# Holomorphy of the electron factors and of the vacuum polarization

`decay`, `angleRemainder` and `photonC` are differentiable, in all complex variables together, at
every point where the square root and the logarithm avoid the cut and the denominator has no zero.
-/

@[expose] public section

open Complex Filter Topology

namespace QED.FourLoop.SetFourA.Num.Bound

theorem differentiableAt_decay {Q : ℂ} (h : 1 + Q ^ 2 / 4 ∈ slitPlane) :
    DifferentiableAt ℂ decay Q := by
  unfold decay
  refine DifferentiableAt.sub ?_ (by fun_prop)
  exact DifferentiableAt.cpow (by fun_prop) (by fun_prop) h

/-- The denominator of the angle remainder has no zero on the unit interval. -/
def AngleRegular (z t : ℂ) : Prop :=
  ∀ v ∈ Set.Icc (0 : ℝ) 1, 1 - 2 * t * z * v + z ^ 2 * (v : ℂ) ^ 2 ≠ 0

theorem differentiableAt_angleRemainder {a z t : ℂ} (h : AngleRegular z t) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦ angleRemainder p.1 p.2.1 p.2.2) (a, z, t) := by
  unfold angleRemainder
  refine DifferentiableAt.mul (by fun_prop) ?_
  have ev : ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (a, z, t), AngleRegular p.2.1 p.2.2 :=
    eventually_forall_mem_compact (S := {0}ᶜ) (K := Set.Icc (0 : ℝ) 1)
      (D := fun (p : ℂ × ℂ × ℂ) (v : ℝ) ↦
        1 - 2 * p.2.2 * p.2.1 * v + p.2.1 ^ 2 * (v : ℂ) ^ 2)
      isCompact_Icc isOpen_compl_singleton (by fun_prop) h
  refine differentiableAt_integral_unit (F := fun (p : ℂ × ℂ × ℂ) (v : ℝ) ↦
    (v : ℂ) ^ 2 * (4 * p.2.2 ^ 2 - 1 - 2 * p.2.2 * p.2.1 * v) /
      (1 - 2 * p.2.2 * p.2.1 * v + p.2.1 ^ 2 * (v : ℂ) ^ 2)) (fun v hv ↦ ?_) ?_ ?_
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (h v hv)
  · filter_upwards [ev] with p hp v hv
    have d₁ : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦
        (v : ℂ) ^ 2 * (4 * p.2.2 ^ 2 - 1 - 2 * p.2.2 * p.2.1 * v)) p := by fun_prop
    have d₂ : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ ↦
        1 - 2 * p.2.2 * p.2.1 * v + p.2.1 ^ 2 * (v : ℂ) ^ 2) p := by fun_prop
    have hne : (fun p : ℂ × ℂ × ℂ ↦ 1 - 2 * p.2.2 * p.2.1 * v + p.2.1 ^ 2 * (v : ℂ) ^ 2) p ≠ 0 :=
      hp v hv
    have d := (d₂.fun_inv hne).fun_mul d₁
    refine d.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    exact (div_eq_mul_inv _ _).trans (mul_comm _ _)
  · filter_upwards [ev] with p hp
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hp

theorem differentiableAt_photonC {s : ℂ}
    (h : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 4), 1 + v * s ∈ slitPlane) : DifferentiableAt ℂ photonC s := by
  unfold photonC
  refine DifferentiableAt.const_mul ?_ 2
  have h' : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1 + ((u * (1 - u) : ℝ) : ℂ) * s ∈ slitPlane :=
    fun u hu ↦ h _ (mul_one_sub_mem hu)
  have ev := eventually_forall_mem_compact (x₀ := s) (K := Set.Icc (0 : ℝ) 1)
      (D := fun (s : ℂ) (u : ℝ) ↦ 1 + ((u * (1 - u) : ℝ) : ℂ) * s)
      isCompact_Icc isOpen_slitPlane (by fun_prop) h'
  refine differentiableAt_integral_unit (F := fun (s : ℂ) (u : ℝ) ↦
    ((u * (1 - u) : ℝ) : ℂ) * log (1 + ((u * (1 - u) : ℝ) : ℂ) * s)) (fun u hu ↦ ?_) ?_ ?_
  · exact ContinuousAt.mul (by fun_prop) (ContinuousAt.clog (by fun_prop) (h' u hu))
  · filter_upwards [ev] with p hp v hv
    exact DifferentiableAt.mul (by fun_prop) (DifferentiableAt.clog (by fun_prop) (hp v hv))
  · filter_upwards [ev] with p hp
    exact ContinuousOn.mul (by fun_prop) (ContinuousOn.clog (by fun_prop) hp)

/-- The complex function extends the vacuum polarization. -/
theorem photonC_ofReal {s : ℝ} (hs : 0 ≤ s) : photonC s = (QED.ThreeLoop.piHatTwo s : ℂ) := by
  rw [photonC, QED.ThreeLoop.piHatTwo, ofReal_mul, ← intervalIntegral.integral_ofReal, ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have := mul_nonneg (mul_one_sub_mem hu).1 hs
  rw [ofReal_mul (u * (1 - u)), ofReal_log (by linarith)]
  push_cast
  rfl

end QED.FourLoop.SetFourA.Num.Bound

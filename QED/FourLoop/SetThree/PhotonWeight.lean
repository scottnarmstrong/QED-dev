/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEInterior
public import QED.ThreeLoopE.SetECtDensInt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Photon functions given by a weight in the Schwinger parameter

A photon line is a function of one complex number `z`, the square of its momentum in units of the
electron mass. Here this function is the Laplace transform of a real function `w` of the Schwinger
parameter `a > 0` of the line.

* `photonOf w z = ∫ w(a) exp (-a z) da` over `a > 0`.
* `PhotonWeight c w`: the function `w` is measurable on the half line, and
  `|w a| ≤ C a exp (-c a)` for some `C`. Then `photonOf w` is defined for `Re z > -c`, and it
  decays there like `|z + c| ^ (-2)` in every sector `|z + c| ≤ K Re (z + c)`.
* `photonRegulator ph w`: the product of the weights over the photon parameters `ph`. For equal
  weights `exp (-μ² a) - exp (-M² a)` it is `setERegulator` (`photonRegulator_pair`).
* `photonWeight_pair`: the regulated propagator is given by a weight, with `c = μ²`.
-/

@[expose] public section

open MeasureTheory Set
open QED.ThreeLoopE (ctReg)
open QED.ThreeLoopE.SetEShp (setERegulator)

namespace QED.FourLoop.SetThree

/-- The function of the squared momentum with the weight `w` in the Schwinger parameter. -/
noncomputable def photonOf (w : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ a in Ioi (0 : ℝ), (w a : ℂ) * Complex.exp (-(a * z))

/-- The weight `w` is measurable on the half line and bounded by a multiple of `a exp (-c a)`. -/
structure PhotonWeight (c : ℝ) (w : ℝ → ℝ) : Prop where
  pos : 0 < c
  meas : Measurable ((Ioi (0 : ℝ)).indicator w)
  bound : ∃ C, ∀ a, 0 < a → |w a| ≤ C * (a * Real.exp (-(c * a)))

/-- The product of the weights over the photon parameters `ph`. -/
def photonRegulator {ι : Type*} (ph : Finset ι) (w : ι → ℝ → ℝ) (α : ι → ℝ) : ℝ :=
  ∏ i ∈ ph, w i (α i)

/-- For equal pairs of masses the product of the weights is the regulator of set (e). -/
theorem photonRegulator_pair {ι : Type*} (ph : Finset ι) (m mγ Λ : ℝ) (α : ι → ℝ) :
    photonRegulator ph (fun _ => ctReg (mγ / m) (Λ / m)) α = setERegulator ph m (mγ, Λ) α := rfl

variable {c c' : ℝ} {w w' : ℝ → ℝ}

/-- The constant in the bound can be taken nonnegative. -/
theorem PhotonWeight.exists_bound (h : PhotonWeight c w) :
    ∃ C, 0 ≤ C ∧ ∀ a, 0 < a → |w a| ≤ C * (a * Real.exp (-(c * a))) := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨max C 0, le_max_right _ _, fun a ha => (hC a ha).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The rate of the decay can be made smaller. -/
theorem PhotonWeight.mono (h : PhotonWeight c w) (h0 : 0 < c') (hc : c' ≤ c) :
    PhotonWeight c' w := by
  obtain ⟨C, hC, hb⟩ := h.exists_bound
  refine ⟨h0, h.meas, C, fun a ha => (hb a ha).trans ?_⟩
  gcongr

theorem PhotonWeight.const_mul (h : PhotonWeight c w) (r : ℝ) :
    PhotonWeight c fun a => r * w a := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨h.pos, ?_, |r| * C, fun a ha => ?_⟩
  · convert h.meas.const_mul r using 1
    funext a
    by_cases ha : a ∈ Ioi (0 : ℝ) <;> simp [ha]
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC a ha) (abs_nonneg _)

theorem PhotonWeight.add (h : PhotonWeight c w) (h' : PhotonWeight c w') :
    PhotonWeight c fun a => w a + w' a := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨C', hC'⟩ := h'.bound
  refine ⟨h.pos, ?_, C + C', fun a ha => ?_⟩
  · convert h.meas.add h'.meas using 1
    funext a
    by_cases ha : a ∈ Ioi (0 : ℝ) <;> simp [ha]
  · exact (abs_add_le _ _).trans ((add_le_add (hC a ha) (hC' a ha)).trans_eq (by ring))

/-- **The regulated propagator** has the weight `exp (-μ² a) - exp (-M² a)`. -/
theorem photonWeight_pair {μ M : ℝ} (hμ : 0 < μ) (hM : μ ≤ M) :
    PhotonWeight (μ ^ 2) (ctReg μ M) := by
  have h2 : μ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hμ.le hM 2
  refine ⟨by positivity, ?_, M ^ 2 - μ ^ 2, fun a ha => ?_⟩
  · exact Measurable.indicator (by unfold ctReg; fun_prop) measurableSet_Ioi
  · have h3 := mul_nonneg (sub_nonneg.2 h2) ha.le
    have e : ctReg μ M a =
        Real.exp (-(μ ^ 2 * a)) * (1 - Real.exp (-((M ^ 2 - μ ^ 2) * a))) := by
      rw [ctReg, mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    have h4 : Real.exp (-((M ^ 2 - μ ^ 2) * a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.add_one_le_exp (-((M ^ 2 - μ ^ 2) * a))
    rw [e, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))]
    calc _ ≤ Real.exp (-(μ ^ 2 * a)) * ((M ^ 2 - μ ^ 2) * a) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by ring

end QED.FourLoop.SetThree

end

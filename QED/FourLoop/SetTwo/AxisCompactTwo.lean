/-
Adapted from QED.GradedProof.RPi4DecTwoDens.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original author: Scott Armstrong
-/
module

public import QED.FourLoop.SetTwo.AxisCompactDens
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform second differences for every comparable photon pair
-/

@[expose] public section

open Complex MeasureTheory Set QED.WickModel QED.Graded
open scoped Real
open QED.GradedProof.RPi4 QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
noncomputable section
open scoped Interval

variable {P : Params} {F : Type} [Fintype F] [DecidableEq F]
  {Φ : Lepton.Flavors F} {rep : F → F} {m S c s a b x y : ℝ}

theorem curvature (w : Config P Φ rep m) (hS : 0 < S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2*a →
      ∀ s h : ℝ, s ∈ Icc (-(m^2)) S → s + 2*h ∈ Icc (-(m^2)) S →
        ‖qPair Φ rep P.e a b (s + 2*h) - 2*qPair Φ rep P.e a b (s + h) +
            qPair Φ rep P.e a b s‖ ≤ B * h^2 := by
  set c := 1 + S
  have hc : 0 < c := by positivity
  have hSc : S < 2*c^2 := by nlinarith
  have hm := w.hm
  obtain ⟨B, hB, hΔ⟩ := density w hS hSc
  refine ⟨3*B, by positivity, fun a b ha hab hb2 s h hs hs2 => ?_⟩
  have hs1 : s + h ∈ Icc (-(m^2)) S := by
    constructor <;> linarith [hs.1, hs.2, hs2.1, hs2.2]
  have hreg : ∀ r : ℝ, r ∈ Icc (-(m^2)) S → -(4 * m ^ 2) < r ∧ r < 2 * c ^ 2 :=
    fun r hr => ⟨by nlinarith [hr.1], hr.2.trans_lt hSc⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have z := fun r (hr : r ∈ Icc (-(m^2)) S) => qPair_self_eq_zero Φ rep P w.hm w.mass w.repr w.pv₁ w.pv₂ w.he ha
      (hreg r hr).1
    rw [z _ hs2, z _ hs1, z _ hs]
    simp only [mul_zero, sub_zero, add_zero, norm_zero]
    positivity
  obtain ⟨i2, e2⟩ := qPair_eq_integral Φ rep w.hm w.mass w.repr w.pv₁ w.pv₂ P w.he ha hlt hc
    (hreg _ hs2).1 (hreg _ hs2).2
  obtain ⟨i1, e1⟩ := qPair_eq_integral Φ rep w.hm w.mass w.repr w.pv₁ w.pv₂ P w.he ha hlt hc
    (hreg _ hs1).1 (hreg _ hs1).2
  obtain ⟨i0, e0⟩ := qPair_eq_integral Φ rep w.hm w.mass w.repr w.pv₁ w.pv₂ P w.he ha hlt hc
    (hreg _ hs).1 (hreg _ hs).2
  rw [e2, e1, e0, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub i2 (i1.const_mul 2),
    ← intervalIntegral.integral_add (i2.sub (i1.const_mul 2)) i0]
  -- the pointwise bound on `(a², b²]`
  have ha2 : 0 < a ^ 2 := by positivity
  have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
  set K : ℝ := B / a ^ 2 * h ^ 2
  have hpt : ∀ t ∈ Ι (a ^ 2) (b ^ 2), ‖qDens Φ rep P.e m c (s + 2 * h) t -
      2 * qDens Φ rep P.e m c (s + h) t + qDens Φ rep P.e m c s t‖ ≤ K := fun t ht => by
    rw [uIoc_of_le hab2] at ht
    have ht0 : 0 < t := ha2.trans ht.1
    refine (hΔ s h hs hs2 t ht0).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hB ha2 ht.1.le) (sq_nonneg h)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
  have hlen : |b ^ 2 - a ^ 2| ≤ 3 * a ^ 2 := by
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hK : 0 ≤ K := by positivity
  calc K * |b ^ 2 - a ^ 2| ≤ K * (3 * a ^ 2) := mul_le_mul_of_nonneg_left hlen hK
    _ = 3 * B * h ^ 2 := by simp only [K]; field_simp
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
end

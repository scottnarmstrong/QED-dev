/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.AxisCompactClass
public import QED.FourLoop.SetTwo.RayErrorBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control of the full density including its mass counterterm
-/

@[expose] public section

open Complex MeasureTheory Set QED.WickModel QED.Graded
open scoped Real
open QED.GradedProof.RPi4 QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
noncomputable section

variable {P : Params} {F : Type} [Fintype F] [DecidableEq F]
  {Φ : Lepton.Flavors F} {rep : F → F} {m S c s a b x y : ℝ}

/-- The actual curvature bound on the full subtracted polarization density. -/
theorem density (w : Config P Φ rep m) (hS : 0 < S) (hc : S < 2*c^2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s h : ℝ, s ∈ Icc (-(m^2)) S → s + 2*h ∈ Icc (-(m^2)) S →
      ∀ t : ℝ, 0 < t →
        ‖qDens Φ rep P.e m c (s + 2*h) t - 2*qDens Φ rep P.e m c (s + h) t +
            qDens Φ rep P.e m c s t‖ ≤ B / t * h^2 := by
  have hm := w.hm
  have hp : 0 < m ^ 2 := by positivity
  have ht₀ : -(2*m)^2 < -(2*m^2) := by nlinarith
  have hl : -(2*m^2) < -(m^2) := by linarith
  have hA := regular_vDens_VA Φ w.hm w.mass P.e ht₀ hp hl hS hc 2 3
  have hB := regular_vDens_VB Φ w.hm w.mass P.e ht₀ hp hl hS hc 2 3
  have hC := regular_vDens_VC Φ w.hm w.mass P.e ht₀ hp hl hS hc 2 3
  obtain ⟨B, hB⟩ := (hA.add hB).add hC
  obtain ⟨A, hA0, hM⟩ := dec_massDens_two Φ rep w.hm w.mass w.repr w.pv₁ w.pv₂ P w.he
    (show -(4*m^2) < -(m^2) by linarith) (by linarith : -(m^2) < S) hc
  let k : ℂ := -I / ((c ^ 2 : ℝ) : ℂ)
  refine ⟨‖k‖ * (|B| + A), by positivity, fun s h hs hs2 t ht => ?_⟩
  obtain ⟨_, _, K, hk, hK⟩ := hB t ht
  have hKt : K ≤ |B| / t := (le_div_iff₀ ht).2
    (by rw [mul_comm]; exact hK.trans (le_abs_self _))
  have hv := (hk.two s h hs hs2).trans (mul_le_mul_of_nonneg_right hKt (sq_nonneg h))
  have hsum := norm_add_le_of_le hv (hM s h hs hs2 t ht)
  have hab := mul_le_mul_of_nonneg_left hsum (norm_nonneg k)
  refine le_trans (le_of_eq ?_) (hab.trans_eq (by ring))
  rw [← norm_mul]
  congr 1
  simp only [qDens, decMassDens, k]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
end

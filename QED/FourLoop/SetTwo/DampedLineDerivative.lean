/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DampedLineBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sharp uniform estimates for the radial photon multiplier and its derivative
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}


variable {E : ℝ → ℝ}

theorem d_one (a : ℝ) (hs : 0 < s) :
    HasDerivAt (fun q : ℝ => 1/(q+a^2)) (-(1/(s+a^2))^2) s := by
  have h := ((hasDerivAt_id' s).add_const (a^2)).inv (by positivity)
  simp only [one_mul,inv_pow,div_eq_mul_inv,neg_mul] at h ⊢
  exact h

theorem d_photon (a b : ℝ) (hs : 0 < s) :
    HasDerivAt (photonD a b) (-(photonD a b s) * (1/(s+a^2) + 1/(s+b^2))) s := by
  convert (d_one a hs).sub (d_one b hs) using 1
  · rfl
  unfold photonD
  ring

theorem d_transport (a b : ℝ) (hs : 0 < s) :
    HasDerivAt (transport a b) (photonD a b s ^ 2 * (1-2*(part a s + part b s))) s := by
  convert (hasDerivAt_id' s).mul ((d_photon a b hs).pow 2) using 1
  · rfl
  rw [Pi.pow_apply]
  unfold part
  ring

theorem bound (a b : ℝ) (hs : 0 < s) :
    |transport a b s| ≤ 1/s ∧ |deriv (transport a b) s| ≤ 1/s^2 := by
  obtain ⟨h₀,h₁⟩ := bounds (part_mem a hs) (part_mem b hs)
  rw [← mul_D] at h₀ h₁
  rw [le_div_iff₀ hs,le_div_iff₀ (pow_pos hs _),(d_transport a b hs).deriv]
  constructor
  · rw [transport,abs_of_nonneg (by positivity)]
    convert h₀ using 1
    ring
  · rw [← abs_of_nonneg (sq_nonneg s),← abs_mul]
    convert h₁ using 2
    ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped
end

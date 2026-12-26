/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A denominator estimate stable as the prescription vanishes
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

abbrev Space := Fin 3 → ℝ

def pole (U b ε : ℝ) (z : ℂ) (t : ℝ) := (U:ℂ) - (z*t+b)^2 - ε*I

theorem pole_eq (M ε b : ℝ) (z : ℂ) (t : ℝ) (y : Space) :
    denC M ε (mk (z*t+b) y) = pole (sq3 y + M^2) b ε z t := by
  rw [denC_mk,pole]
  ring

/-- The real shift b costs only b². Taking the imaginary part after
multiplication by the conjugate of z removes the mixed term. -/
theorem pole_identity (U b ε : ℝ) (z : ℂ) (t : ℝ) :
    z.im * (pole U b ε z t).re - z.re * (pole U b ε z t).im =
      z.im * (U - b^2 + (z.re^2 + z.im^2)*t^2) + z.re*ε := by
  simp [pole,pow_two]
  ring

variable {U b ε : ℝ} {z : ℂ}

theorem pole_lower (hz : z ∈ rotRect 1) (t : ℝ) :
    z.im * (U - b^2 + (z.re^2 + z.im^2)*t^2) + z.re*ε ≤ 3 * ‖pole U b ε z t‖ := by
  rw [← pole_identity]
  let d := pole U b ε z t
  have h := Complex.re_le_norm d
  have g := (neg_le_abs d.im).trans (Complex.abs_im_le_norm d)
  have hn := norm_nonneg d
  change z.im * d.re - z.re * d.im ≤ 3 * ‖d‖
  rcases hz with ⟨h₁,h₂,h₃,h₄⟩
  nlinarith

theorem inner_bound (hz : z ∈ rotRect 1) (hε : 0 < ε) (hU : b^2 < U) (t : ℝ) :
    ε ≤ 6 * ‖pole U b ε z t‖ := by
  have h := pole_lower (U:=U) (b:=b) (ε:=ε) hz t
  have h₁ := hz.1
  have h₂ := hz.2.2.1
  have hp : 0 ≤ z.im * (U - b^2 + (z.re^2 + z.im^2)*t^2) :=
    mul_nonneg h₂ (add_nonneg (sub_nonneg.mpr hU.le) (by positivity))
  nlinarith

theorem inner_nz (hz : z ∈ rotRect 1) (hε : 0 < ε) (hU : b^2 < U) (t : ℝ) :
    pole U b ε z t ≠ 0 := by
  intro he
  have h := inner_bound hz hε hU t
  rw [he,norm_zero] at h
  linarith

def zeta : ℂ := 1 + ((1/2:ℝ):ℂ)*I

theorem zeta_mem : zeta ∈ rotRect 1 := by
  exact one_add_mem_rotRect (by norm_num) (by norm_num)

theorem outer_bound (hε : 0 ≤ ε) (U b t : ℝ) :
    U - b^2 + t^2 ≤ 6 * ‖pole U b ε zeta t‖ := by
  have h := pole_lower (U:=U) (b:=b) (ε:=ε) zeta_mem t
  rw [show zeta.re = 1 by simp [zeta],show zeta.im = 1/2 by simp [zeta]] at h
  nlinarith [sq_nonneg t]

end
end QED.PowerCounting
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixCriterion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform value and slope multiplier for the regulated photon difference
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

def part (a q : ℝ) := q / (q+a^2)
def transport (a b q : ℝ) := q * photonD a b q ^ 2

theorem part_mem (a : ℝ) (hs : 0 < s) : part a s ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold part;positivity, (div_le_one (by positivity : 0 < s+a^2)).mpr (by nlinarith)⟩

theorem mul_D (a b s : ℝ) : s * photonD a b s = part a s - part b s := by
  rw [photonD,mul_sub,part,part,mul_one_div,mul_one_div]

theorem bounds {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (u-v)^2 ≤ 1 ∧ |(u-v)^2 * (1-2*(u+v))| ≤ 1 := by
  let w := |u-v|
  have hw : 0 ≤ w := abs_nonneg _
  have h : w ≤ 1 := abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩
  have h' : w ≤ 2-(u+v) := abs_le.mpr ⟨by linarith [hv.2],by linarith [hu.2]⟩
  have he : (u-v)^2 = w^2 := (sq_abs _).symm
  have hs : w^2 ≤ 1 := by nlinarith
  rw [he]
  refine ⟨hs,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [mul_nonneg (sq_nonneg (1-w)) (show 0 ≤ 2*w+1 by linarith),
      mul_le_mul_of_nonneg_left h' (sq_nonneg w)]
  · exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith [hu.1,hv.1])).trans hs
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped
end

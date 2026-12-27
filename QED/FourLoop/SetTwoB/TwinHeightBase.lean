/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareSplice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A single spectral insertion as a damped test with explicit uniform constant
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Height
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

open QED.ChainPilot.Marked.Coil.Panel.Ports
open Single (Envelope Varies)
open Ward.Host.Probe (contract right bend)
variable {S V : ℝ → ℝ} {K c : ℝ}

open Ward Ward.Host
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QED.OrderNine (Regulated)
open SpectralLift (restore)

open Share
open SpectralLift.Damped

def ratio (T s : ℝ) := s / (s+T)

theorem ratio_deriv (ht : 0 < T) (hs : 0 < s) :
    HasDerivAt (ratio T) (T/(s+T)^2) s := by
  refine ((hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const T)
    (by positivity)).congr_deriv ?_
  ring

theorem ratio_slope (ht : 0 < T) (hs : 0 < s) :
    s * |deriv (ratio T) s| ≤ |ratio T s| := by
  rw [(ratio_deriv ht hs).deriv,ratio,abs_of_pos (by positivity),abs_of_pos (by positivity)]
  field_simp
  linarith

theorem ratio_bound (ht : 0 < T) (hs : 0 < s) :
    |ratio T s| ≤ 1/(2*√T) * √s := by
  have hh := Real.sqrt_pos.mpr ht
  have hk := Real.sqrt_pos.mpr hs
  rw [ratio,abs_of_pos (by positivity)]
  have hm : 2 * √T * √s ≤ s + T := by
    nlinarith [sq_nonneg (√T-√s),Real.sq_sqrt hs.le,Real.sq_sqrt ht.le]
  calc
    _ ≤ s / (2*√T*√s) := div_le_div_of_nonneg_left hs.le (by positivity) hm
    _ = _ := by field_simp; rw [Real.sq_sqrt hs.le]

theorem estimate (ht : 0 < T) : Estimate (1/(2*√T)) (ratio T) := by
  refine ⟨by positivity,fun _ hs => (ratio_deriv ht hs).differentiableAt,
    fun _ hs => ratio_bound ht hs,fun s hs => ?_⟩
  exact (ratio_slope ht hs).trans ((ratio_bound ht hs).trans (by
    rw [mul_assoc];exact le_mul_of_one_le_left (by positivity) (by norm_num)))
end
end QED.ChainPilot.Twin.Height
end

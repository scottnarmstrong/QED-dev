/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHeightBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounds independent of either photon cutoff for the actual first line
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

theorem weight_as_insert (hp : Regulated P) (T : ℝ) :
    weight P T = SpectralLift.Damped.insert (lo P) (hi P) (ratio T) := by
  funext s
  rw [SpectralLift.Damped.insert]
  split_ifs with hs
  · rw [weight_eq hp T hs.le,ratio,vpPhotonT,transport,one_pow,mul_one]
    ring
  have hn : P.m^2*s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt hs)
  simp only [weight,Frame.normalize,Host.line,Single.radial,max_eq_right hn,mul_zero,zero_mul]

theorem flat (ht : 0 < T) (a b : ℝ) (hs : 0 < s) :
    let F := SpectralLift.Damped.insert a b (ratio T)
    |F s| ≤ 1/T ∧ s*|deriv F s| ≤ 3/T := by
  dsimp only
  have he : |ratio T s| ≤ s/T := by
    rw [ratio,abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left hs.le ht (by linarith)
  have hd : |deriv (ratio T) s| ≤ 1/T :=
    le_of_mul_le_mul_left ((ratio_slope ht hs).trans (he.trans_eq (by ring))) hs
  obtain ⟨h₁,h₂⟩ := SpectralLift.Damped.bound a b hs
  constructor
  · rw [SpectralLift.Damped.insert,ite_eq_left hs,abs_mul]
    exact (mul_le_mul he h₁ (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  rw [((estimate ht).derivative a b hs).deriv]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hs.le).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hd h₁ (abs_nonneg _) (by positivity))
    (mul_le_mul he h₂ (abs_nonneg _) (by positivity))) hs.le).trans ?_
  field_simp
  linarith
end
end QED.ChainPilot.Twin.Height
end

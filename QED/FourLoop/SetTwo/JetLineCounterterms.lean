/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineLocal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The lower-order charge and mass responses on all simple poles
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}

open Tube.Second (threshold threshold_pos)

open QED.ChainProof.SetCRegDisp (vpPhotonT)
variable {J : (ℝ → ℝ) → ℝ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {M : (ℝ → ℝ) → Ω → ℝ}

open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.TwoLoop.UnitSCLimit
variable {T : ℝ}

def charge (P : Params) := read P interval valueAt
def mass (P : Params) := read P interval massAt

theorem charge_pole (hp : Regulated P) (T : ℝ) :
    charge P (Single.signal P T) = Cubic.charge (lo P) (hi P) T := by
  rw [charge,value_chart.signal hp,Cubic.charge,
    ← QED.ChainProof.SetCRegDisp.integral_ladderSoft_coefficient_eq,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  rfl

theorem mass_pole (hp : Regulated P) (ht : 0 < T) :
    mass P (Single.signal P T) = vpInsertW T (lo P^2) (hi P^2) := by
  have hl : 0 < lo P := div_pos hp.hγ hp.hm
  have hh : 0 < hi P := div_pos hp.hΛ hp.hm
  rw [mass,mass_chart.signal hp,vpInsertW_eq_dressed_deriv hl hh ht,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  let R := vpPhotonT 1 (lo P) (hi P) T
  let s := shellArg 1 x
  have hd : DifferentiableAt ℝ R s :=
    (hasDerivAt_vpPhotonT one_pos hl hh ht (shell_pos hx)).differentiableAt
  have he : HasDerivAt (fun t => t * R t) (1 * R s + s * deriv R s) s :=
    (hasDerivAt_id' s).mul hd.hasDerivAt
  change x*(R s + s * deriv R s) = x * deriv (fun t => t * R t) s
  rw [he.deriv,one_mul]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end

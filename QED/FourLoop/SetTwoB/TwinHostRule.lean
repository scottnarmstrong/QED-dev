/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostRead
public import QED.FourLoop.SetTwo.HostMixRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common linear functional for the metric terms including coincident masses
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

open QED.OrderNine.Campaign
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single (signal)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single

def formula (P : Params) (f : ℂ → ℂ) :=
  Frame.main P f + (crossed P f + crossed P f)

theorem closed (hp : Physical P) : Single.Resolvent.Rule P (formula P) :=
  TraceLine.sum (TraceLine.sum (TraceLine.sum (ruleL hp true) (ruleL hp false))
    (times (TraceLine.sum (TraceLine.sum (TraceLine.sum
      (ruleC hp true) (ruleC hp false)) (ruleS hp true)) (ruleS hp false)) 2))
    (TraceLine.sum (cross_rule hp.toRegulated) (cross_rule hp.toRegulated))

theorem pole (hp : Physical P) (D : Ct) (ht : admits P T) :
    reading P D (signal P T) = formula P (signal P T) := by
  let u (i : ℕ) := T+1/((i:ℝ)+1)
  have hu (i : ℕ) : T < u i := lt_add_of_pos_right _ (by positivity)
  have hl : Tendsto u atTop (𝓝 T) := by
    simpa [u] using (tendsto_const_nhds (x := T)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hn (t : ℝ) : ∀ᶠ i in atTop, t ≠ u i := by
    by_cases h : t = T
    · exact .of_forall fun i => h ▸ (hu i).ne
    filter_upwards [hl.eventually (eventually_ne_nhds (Ne.symm h))] with i hi
    exact hi.symm
  have hc := Single.Resolvent.restrict (functional hp.toRegulated D)
  refine tendsto_nhds_unique (continuous_mass hp.toRegulated ht hc (fun i => (hu i).le) hl)
    ((continuous_mass hp.toRegulated ht (closed hp) (fun i => (hu i).le) hl).congr' ?_)
  filter_upwards [hn (lo P ^ 2),hn (hi P ^ 2)] with i ha hb
  have ht' := (positive hp.toRegulated ht).trans (hu i)
  have he : admits P (u i) := le_trans ht (mul_le_mul_of_nonneg_left (hu i).le (sq_nonneg _))
  rw [formula,cross_pole hp ht' ha hb,single hp.toRegulated D he,main_pole hp ht' ha hb]

def error (P : Params) (D : Ct) := Single.Resolvent.normalize (reading P D) (formula P)

theorem agreement (hp : Physical P) (D : Ct) :
    Single.Resolvent.Vanishes P (error P D) :=
  Single.Resolvent.vanishes hp.toRegulated
    (Single.Resolvent.restrict (functional hp.toRegulated D)) (closed hp) (fun _ => pole hp D)

theorem real_line (hp : Physical P) (f : ℂ → ℂ) :
    formula P f = openTerms (lo P) (hi P) (Frame.normalize P (Single.radial P f)) +
      2 * ∫ y, cross (lo P) (hi P) (Frame.normalize P (Single.radial P f)) y ∂Δ 4 := by
  have hx : crossed P f = read P (Δ 4) (cross (lo P) (hi P)) f := rfl
  rw [formula,SpectralLift.main_radial hp,hx,
    SpectralLift.apply_line hp.toRegulated f (cross_chart _ _),two_mul]
end
end QED.ChainPilot.Twin.Ward.Host
end

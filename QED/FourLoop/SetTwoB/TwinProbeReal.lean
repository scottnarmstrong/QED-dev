/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeSlope
public import QED.FourLoop.SetTwoB.TwinProbeUnits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real integration formulas for both spectator residues
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host.Probe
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

variable {n r s L : ℕ} {C : Plate n r s}
variable {f g : ℂ → ℂ}

open QED.ChainPilot.KS (Physical)
open Photon.Distinct (id₀ id₁)
variable {b : ℝ}

open QED.OrderNine.Campaign
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open Single.Resolvent (floorMass)
variable {d : ℝ}

open Ports.Uniform (Cover)
variable {G H : CVec → ℂ} {c : ℝ}

open Photon (small scale)
variable {a y : ℝ}

theorem sample_ratio (hp : Physical P) (ha : small P ≤ a) (x : Vec) :
    diff P 0 (shifted P x) * sample P a (shifted P x) =
      diff (high P (energy P a)) 0 (shifted P x) := by
  rw [normal hp.toRegulated,with_energy hp.toRegulated ((positive hp.toRegulated).trans_le ha).le,
    mul_assoc]
  congr 1
  have h₁ := (transfer hp.toRegulated le_rfl x).1
  have h₂ := (transfer hp.toRegulated (rising hp).le x).1
  have h₃ := (transfer hp.toRegulated ha x).1
  have hg : (big P:ℂ) - small P ≠ 0 := by exact_mod_cast (sub_pos.mpr (rising hp)).ne'
  unfold jump sample fraction
  push_cast
  field_simp
  ring

def realSample (P : Params) (T a : ℝ) :=
  bareValue (lo P) (Real.sqrt a) (Frame.normalize P (Host.line P T))

theorem ordinate_eq (h : Setup P T) (ha : small P ≤ a) :
    ordinate P T a = realSample P T a := by
  rcases ha.eq_or_lt with rfl|ha
  · have he : sample P (small P) = fun _ => 0 := by funext k; simp [sample]
    have hs : Real.sqrt (small P) = lo P := Real.sqrt_sq (div_nonneg h.hγ.le h.hm.le)
    have hz : apply P T (fun _ => 0) = 0 := by
      simpa using smul h (Allowed.const P 1) 0
    simp only [ordinate,he,hz,realSample,hs,bareValue,Frame.openTerms,Frame.onSimplex,
      Frame.ladder,Frame.self,Frame.corner,cross,sub_self,integral_zero,mul_zero,add_zero]
  have ht := step h (sample_bound h.toRegulated ha.le)
    (G:=diff (high P (energy P a)) 0) (sample_ratio h.toPhysical ha.le)
  have hk := Host.common h.toPhysical (higher h.toRegulated ha) h.cutoff h.mass
  have he := tendsto_nhds_unique ht hk
  rw [Host.reference,energy,mul_div_cancel_left₀ _ h.hm.ne'] at he
  exact he

theorem real_derivative (h : Setup P T) (ha : small P ≤ a) :
    HasDerivWithinAt (realSample P T) (apply P T (secant P a a)) (Set.Ioi a) a :=
  (derivative h ha).congr (fun _ hy => (ordinate_eq h (ha.trans (le_of_lt hy))).symm)
    (ordinate_eq h ha).symm

theorem repeated (h : Setup P T) (ha : small P ≤ a) :
    right (realSample P T) a = apply P T (secant P a a) :=
  (real_derivative h ha).derivWithin (uniqueDiffWithinAt_Ioi a)
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end

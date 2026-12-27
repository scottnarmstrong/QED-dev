/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinProbeRational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A real formula for the full six-diagram kernel with both photon cutoffs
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

theorem below (hp : Physical P) : small P < 4 := by
  have hh : P.mγ/P.m < 2 := (div_lt_iff₀ hp.hm).mpr hp.ht
  exact (pow_lt_pow_left₀ hh (div_nonneg hp.hγ.le hp.hm.le) (by decide : 2 ≠ 0)).trans_eq
    (by norm_num)

def metricValue (P : Params) (T U : ℝ) :=
  contract (small P) (big P) U (realSample P T)

def result (P : Params) (T U : ℝ) :=
  (metricValue P T U + Link.core P T U + Link.core P U T) / 2

theorem metric_limit (hp : Physical P) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    Tendsto (fun u => Soft.reading P (evenQuot (Link.metricAlong P T U) u))
      (𝓝[≠] 0) (𝓝 (metricValue P T U)) := by
  have h : Setup P T := ⟨hp,hb,ht⟩
  have hv := (below hp).le.trans hu
  obtain ⟨hf,he⟩ := combined h le_rfl (rising hp).le hv
  rw [metricValue,← he]
  exact step h hf (G:=metric P U) (second_line hp hv)

/-- Both counterterm allocations are included. No separation hypothesis on either
spectral mass is required, even if one of them equals the squared heavy cutoff. -/
theorem six (hp : Physical P) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    Solitary.symmetric P T U = result P T U :=
  Link.sufficient hp.toRegulated hp.hL ht hu (metric_limit hp hb ht hu)

theorem commute (hp : Physical P) (hb : 2*P.m ≤ P.Λ) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    result P T U = result P U T := by
  rw [← six hp hb ht hu,← six hp hb hu ht,Solitary.symmetric_swap]
end
end QED.ChainPilot.Twin.Ward.Host.Probe
end

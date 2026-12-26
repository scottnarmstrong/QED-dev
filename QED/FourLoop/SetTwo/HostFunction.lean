/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostShell
public import QED.FourLoop.SetTwo.HostStable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The complete fixed II(a) reading is stable under dominated insertion limits
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
open QED.ChainPilot.Dispersion.Continuation (exists_expansion)
open QED.ChainProof.SetANestedAt QED.ChainProof.SetAPauli
open QED.GradedProof.RPi4 QED.ChainProof.SetCRegDisp
open scoped Real
open QED.TwoLoop.UnitVPLink
open Set
variable {a b x : ℝ}
variable {R S : ℝ → ℝ} {A H : ℝ}

variable {g : ℂ → ℂ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}

def hostValue (P : Params) (D : Ct) (f : ℂ → ℂ) :=
  Soft.reading P (response P D f) + Balance.sites P (radial P f) / 2

theorem full_eq (hp : Physical P) (hd : OrderNine.lower P D) (hf : Valid P f) :
    full P = hostValue P D f := by
  rw [full,hostValue,fixedRaw_eq hp hd hf,shell,hf.line_eq hp.toRegulated]

theorem Varies.sites [l.IsCountablyGenerated] {Z : ι → ℝ → ℝ}
    (h : Varies A l Z R) (P : Params) :
    Tendsto (fun i => Balance.sites P (Z i)) l (𝓝 (Balance.sites P R)) := by
  have hd := (h.slope P.m).add ((h.tail (a:=0) le_rfl).div_const 2)
  have hu := hd.sub (h.value P.m)
  exact Tendsto.add (((hd.const_mul _).add (hu.const_mul _)).const_mul _)
    ((hd.const_mul _).const_mul _)

theorem Converges.host [l.IsCountablyGenerated] (h : Converges P B l Y f)
    (hp : Regulated P) (D : Ct) :
    Tendsto (fun i => hostValue P D (Y i)) l (𝓝 (hostValue P D f)) := by
  have hu := Complex.continuous_re.continuousAt.tendsto.comp
    ((stable h hp D).div_const (Unity.divisor P))
  exact (hu.const_mul _).add (((h.varies hp).sites P).div_const _)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end

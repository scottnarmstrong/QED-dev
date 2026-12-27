/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisDiagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The six-diagram kernel with both longitudinal contributions factored
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Axial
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
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

variable {f g : Vec → ℂ} {n a : ℤ} {i j : Id}

open QED.OrderNine.Campaign
def along (P : Params) (T U u : ℝ) :=
  after P T U (curveMomentum P.m u) (restMomentum P.m)

theorem same_near (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), along P T U u = atTransfer P T U u := by
  filter_upwards [external_near hp] with u h
  exact (same hp ht hu h.1 h.2).2.symm

theorem reverse : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)).neg
  · filter_upwards [self_mem_nhdsWithin] with t hh
    exact neg_ne_zero.mpr (show t ≠ (0:ℝ) from hh)

theorem same_even (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    evenQuot (along P T U) =ᶠ[𝓝[≠] 0] evenQuot (atTransfer P T U) := by
  have hh := same_near hp ht hu
  filter_upwards [hh,reverse.eventually hh] with u ha hb
  rw [evenQuot,evenQuot,ha,hb]

def read (P : Params) (T U u : ℝ) :=
  (Soft.reading P (evenQuot (along P T U) u) +
    Solitary.localPart P T U + Solitary.localPart P U T) / 2

theorem physical_kernel (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    Tendsto (read P T U) (𝓝[≠] 0) (𝓝 (Solitary.symmetric P T U)) := by
  refine (reduced hp ht hu).congr' ?_
  filter_upwards [same_even hp ht hu] with u hh
  rw [read,realAt,hh]
end
end QED.ChainPilot.Twin.Ward.Axial
end

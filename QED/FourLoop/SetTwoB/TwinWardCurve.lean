/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardLong
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The double contraction disappears at every nearby nonzero transfer
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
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

open Photon.Distinct
open QED.ChainProof.SetECtLine (lineProd)
variable {u : ℝ}

theorem along_zero (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ),
      Integrable (doubleAt P T U (curveMomentum P.m u) (restMomentum P.m)) ∧
      (∫ x, doubleAt P T U (curveMomentum P.m u) (restMomentum P.m) x) = 0 := by
  filter_upwards [nhdsWithin_le_nhds (Unity.nearby hp),
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one),
    self_mem_nhdsWithin] with u hb hu' hn
  obtain ⟨ha,hb',-, -,hq⟩ :=
    QED.ChainProof.SetCRegDisp.isPairQ_curve' hp.hm hu' (show u ≠ 0 from hn)
  exact double_zero hp ht hu hb.1 hb' ha hq
end
end QED.ChainPilot.Twin.Ward
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeFeed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# All 207 marked feeds in II(c) and II(b) carry a single host momentum
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.PowerCounting.Detour QED.ChainProof.SetALinkV
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger
variable {H : Host} {p' p : Vec}

theorem checkIIc : ∀ n, ((hostsIIc n).all fun H => decide (First H)) = true
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 7 => by decide +kernel
  | 8 => by decide +kernel
  | 9 => by decide +kernel
  | 0 | 1 | 2 | 3 | _ + 10 => rfl

theorem checkIIb : ∀ n, ((hostsIIb n).all fun H => decide (First H)) = true
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 7 => by decide +kernel
  | 8 => by decide +kernel
  | 9 => by decide +kernel
  | 0 | 1 | 2 | 3 | _ + 10 => rfl
end
end QED.ChainPilot.Marked.Coil.Tube
end

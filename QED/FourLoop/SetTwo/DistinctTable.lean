/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DistinctExchange
public import QED.FourLoop.SetTwo.UniformExchange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two resolved photon lines on the same six two-loop open hosts
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open Tube (oneLoop)
open QED.ChainPilot.Mixed (basis Ends)
open QED.OrderNine.Campaign
variable {r : ℕ} {p' p : Vec} {S : Outer r}

open QFT.Corner (one_has)
open QED.ChainProof.SetALinkV QED.ChainProof.SetANest QED.PowerCounting.Detour
open QED.OrderNine.Campaign.Ledger
variable {N : ℕ} {H : Host}
variable {q : ℂ} {u : ℝ} {i : Fin 6}
open Ports
variable {n a : ℕ}

def expand (C : Plate n a 1) : Outer 2 where
  m := n
  b := a
  w := 4
  s := 2
  rule := C.rule
  probe := C.probe
  start := ![.inl C.a,.inr (0,1),.inl (C.other 0).2.1,.inr (1,1)]
  stop := ![.inr (0,0),.inl C.b,.inr (1,0),.inl (C.other 0).2.2]
  electron := C.row
  light := ![-basis (.inl C.j),-basis (.inl C.j),
    -basis (.inl (C.other 0).1),-basis (.inl (C.other 0).1)]
  feed := ![basis (.inl C.j),basis (.inl (C.other 0).1)]

def id₀ : Fin 6 → Fin 12 := ![9,10,3,0,5,6]
def id₁ : Fin 6 → Fin 12 := ![8,11,2,1,4,7]

theorem menu : ∀ i, pair i = expand (bare (id₀ i)) := by
  apply certified
  decide +kernel

theorem both : ∀ i, (bare (id₀ i)).j = 0 ∧ (bare (id₁ i)).j = 1 ∧
    (bare (id₀ i)).row = (bare (id₁ i)).row ∧ (bare (id₀ i)).rule = (bare (id₁ i)).rule := by
  decide +kernel
end
end QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.MarkedFrameReal
public import QED.FourLoop.SetTwo.OneMarkDifference
public import QED.FourLoop.SetOne.InsertCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A purely real test for a physical II(a) interval
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Cubic (ladder_site self_site corner_site)
open QED.ChainProof.SetCUnitM QED.ChainProof.SetCRegDisp
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.Integration.TwoLoop
open QED.TwoLoop.UnitLGraphTrace QED.TwoLoop.UnitLGraphReduce
open QED.Integration.ChengWu
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
noncomputable section
variable {P : Params} {C A B W H E v a b s t r u x y z : ℝ}
variable {R S : ℝ → ℝ} {f g : ℂ → ℂ}
variable {n : ℕ}

open QED.TwoLoop.UnitSCReduce
variable {D K : ℝ}

open QED.TwoLoop.UnitLGraph QED.TwoLoop.UnitSCGraph
variable {w : Fin 4 → ℝ} {q : Fin 5 → ℝ}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.TwoLoop.UnitSCLimit

open QFT.Corner (result)
open QED.ChainPilot.Insert (testValue)
open QED.OrderNine.Campaign QED.OrderNine.Campaign.Ledger

def distance (P X : Params) := host X (line X) - testValue P X

def Control (ρ : ℝ) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Cutoffs P fun X => |distance P X| < η + ρ

variable {ρ : ℝ} {σ : Scheme}

theorem control : ScalarBand full result ρ ↔ Control ρ := by
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (Cutoffs.zip (h P he hm _ (half_pos hη)) (Insert.ordered he hm (half_pos hη))
      (K:=fun X => |full X - testValue P X| < η + ρ) (by
        intro X _ _ hx hy
        have ht := hy.2
        rw [abs_sub_comm] at ht
        exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hx ht).trans_eq (by ring))))
      (KS.physical he hm)
    intro X _ _ hx hy
    rwa [distance,← real_response hy.1]
  intro h P he hm η hη
  apply Cutoffs.zip (Cutoffs.zip (h P he hm _ (half_pos hη)) (KS.physical he hm)
    (K:=fun X => |full X - testValue P X| < η/2 + ρ) (by
      intro X _ _ hx hy
      rw [real_response hy.1]
      exact hx)) (Insert.ordered he hm (half_pos hη))
  intro X _ _ hx hy
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hx hy.2).trans_eq (by ring))

theorem criterion (hg : Sends σ) : Band (contribution σ) result ρ ↔ Control ρ :=
  (approximate hg).trans control

theorem done (hg : Sends σ) (h : Control 0) : Block (contribution σ) result :=
  (Single.exact hg).mpr (control.mpr h)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.Frame
end

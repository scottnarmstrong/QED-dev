/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Results.NineteenBase
public import QED.FourLoop.Roster.RosterComplete
public import QED.FourLoop.PowerCounting.OriginProof
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Remove exactly the proved nineteen, preserving the full error radius
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainPilot QED.ChainPilot.KS
open QED.ChainPilot.Marked.Coil.Panel.Ports.Balance
namespace QED.OrderNine.Nineteen
noncomputable section
open Campaign Campaign.Ledger
variable {s : Scheme} {P : Params} {A r : ℝ}

local instance : AddCommMonoid Amplitude := by
  letI : AddCommMonoid Vertex := inferInstance
  letI : AddCommMonoid (Momentum → ℝ → Vertex) := inferInstance
  infer_instance

def remaining : Finset Job := ({Job.IIc} : Finset Job)ᶜ.erase Job.unassigned
def residual (s : Scheme) := ∑ j ∈ remaining, routed (lookup roster) s j

theorem ledger (s : Scheme) :
    Campaign.balance (lookup roster) s {.IIc} = residual s := by
  have h : Job.unassigned ∈ ({Job.IIc} : Finset Job)ᶜ := by simp
  rw [Campaign.balance,←Finset.add_sum_erase _ _ h,retained,unassigned_zero Ledger.exhaustive,zero_add]
  rfl

theorem account (s : Scheme) : total = amplitude s + residual s := by
  simpa only [Finset.sum_singleton,ledger,amplitude,contribution] using
    Campaign.account (lookup roster) s {.IIc}

theorem covered (hs : Sends s) : Resolved (lookup roster) s {.IIc} (fun _ => Same.value) := by
  intro j hj
  rw [Finset.mem_singleton] at hj
  subst j
  exact physical hs

theorem window (hs : Sends s) :
    Window A r ↔ Band (residual s) (A - coefficient) r := by
  rw [window_iff_balance _ _ _ _ (covered hs),ledger,and_iff_right QED.PowerCounting.Origin.supply,
    subtotal,Finset.sum_singleton,coefficient]

theorem exact (hs : Sends s) : Target A ↔ Block (residual s) (A - coefficient) := by
  rw [Target,window hs,Band.exact_iff]

theorem nineteen :
    total = amplitude scheme + residual scheme ∧
    Block (amplitude scheme) coefficient ∧
    (-0.057250004757986 < coefficient ∧ coefficient < -0.057250004757984) ∧
    (∀ A r, Window A r ↔ Band (residual scheme) (A - coefficient) r) ∧
    (∀ A, Target A ↔ Block (residual scheme) (A - coefficient)) :=
  ⟨account _,closed sends,interval,fun _ _ => window sends,fun _ => exact sends⟩
end
end QED.OrderNine.Nineteen
end

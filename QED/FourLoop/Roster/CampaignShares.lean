/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignSplit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer counterterm shares without altering the signed sum
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration Real
namespace QED.OrderNine
noncomputable section

namespace Campaign



/-- Changes may depend on masses and the original counterterm data. -/
abbrev Change := Params → Ct → Ct
def keep : Change := fun _ D => D
def alter (Y : Amplitude) (c : Change) : Amplitude := fun P D => Y P (c P D)

def move (a b : Job) (Y : Amplitude) (j : Job) : Amplitude :=
  (if j=b then Y else 0) - (if j=a then Y else 0)

theorem zero_cost (a b : Job) (Y : Amplitude) : ∑ j, move a b Y j = 0 := by
  simp [move,Finset.sum_sub_distrib]

/-- A sequence of actual coefficient substitutions. The intended choices
split the order-four polarization, the marked three-loop vertex and the
open amplitude in that order. A stage may be the identity. -/
structure Scheme where
  inner : Change := keep
  spectator : Change := keep
  afterA : Change := keep
  afterC : Change := keep
  afterIII : Change := keep
  afterBox : Change := keep
  pure : Change := keep

variable (index : Classifier Job) (s : Scheme)

def routed (j : Job) : Amplitude :=
  let base := raw index
  let lo := base .V
  base j
    + move .Id .Ic (base .Id - alter (base .Id) s.inner) j
    + move .III .IIb (base .III - alter (base .III) s.spectator) j
    + move .V .IIa (lo - alter lo s.afterA) j
    + move .V .IIc (alter lo s.afterA - alter lo s.afterC) j
    + move .V .III (alter lo s.afterC - alter lo s.afterIII) j
    + move .V .IVc (alter lo s.afterIII - alter lo s.afterBox) j
    + move .V .IVd (alter lo s.afterBox - alter lo s.pure) j

theorem routed_sum : ∑ j, routed index s j = Mixed.others := by
  simp only [routed,Finset.sum_add_distrib,zero_cost,add_zero,raw_sum]

theorem original : total = knownPart + ∑ j, routed index s j := by rw [routed_sum,split_two]

theorem retained : routed index s .unassigned = raw index .unassigned := by
  simp [routed,move]

theorem without_changes : routed index {} = raw index := by
  funext j
  simp [routed,move,show ∀ Y, alter Y keep = Y from fun _ => rfl]

theorem inner_remainder : routed index s .Id = alter (raw index .Id) s.inner := by
  simp [routed,move]

theorem bare_open : routed index s .V = alter (raw index .V) s.pure := by
  simp [routed,move]

theorem charge_pair : routed index s .IIb =
    raw index .IIb + (raw index .III - alter (raw index .III) s.spectator) := by
  simp [routed,move]

theorem two_loop_insertion : routed index s .IIa =
    raw index .IIa + (raw index .V - alter (raw index .V) s.afterA) := by
  simp [routed,move]

theorem same_line : routed index s .IIc =
    raw index .IIc + (alter (raw index .V) s.afterA - alter (raw index .V) s.afterC) := by
  simp [routed,move]

end Campaign

end
end QED.OrderNine
end

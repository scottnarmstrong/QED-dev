/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedReadings
public import QED.FourLoop.Roster.ProbeEstimate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 46 open lines selected by the lower-order subtraction
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


namespace Lines

abbrev Sr := Row 1 0 6
abbrev Gr := Row 1 1 7

def parents : Finset ℕ := {3,4,6,7,11,12,13,20,22,23,24,26,28,29,31,32,33,34,35,36,37,39,41,42,43,47,48,49,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70}

def chart : List ℕ :=
  [0,1,6,8,4,7,3,9,2,5,6,6,6,7,5,8,5,6,7,8,12,13,11,14,10,13,13,15,17,16,17,17,18,19,28,28,
   28,29,27,30,31,37,38,32,33,36,41,46,20,21,23,22,26,27,29,28,31,34,43,42,44,45,24,35,39,
   40,25,30,37,38,33,32,32,33,33,33,27,34,34,34,28,29,34,39,35,35,40,30,36,36,31,37,37,37,
   38,39,40,41,41,41,43,43,42,43,45,41,42,43,46,45,46,47,48,49,49,48,48,49,51,52,50,51,52,
   51,52,57,57,57,59,59,58,59,68,60,61,62,53,55,56,54,58,59,57,64,63,69,70,67,66,65,68,61,
   61,62,60,61,62,62,62,60,61,71,71,63,64,63,64,64,63,72,72,72,71,57,58,59,65,65,63,69,70,
   67,67,66,65,67,66,65,67,64,68,68,68,69,69,70,69,20,20,20,21,22,22,22,20,22,23,23,21,24,
   24,25,25,26,26,42,42,44,44,47,47,50,50,53,53,53,54,54,54,55,55,53,56,56,56,55,56,55,54,
   58,58,71,72,60,60,71,66,66,72,70,70,73]

def owner (r : Gr) : ℕ := chart[r.2.serial]?.getD 0

def pick (J : Finset ℕ) (r : Gr) : Bool := decide (owner r ∈ J)
def selected := (rows Gamma.table).filter (pick parents)
def edgeRows := selected.filter plain
def contactRows := selected.filter (fun r => !(plain r))
def loopRows := (mainRows Gamma.table).filter (fun r => !(pick parents r))

def allGamma : List Gr :=
  (List.range 8).flatMap fun n => (Gamma.table.rows n).map (Sigma.mk n)


theorem aligned :
    allGamma.map owner = Probe.Seven.trials.map (fun t => t.query.serial) ∧
    allGamma.map (fun r => Probe.output r.2) = Probe.children Gamma.table := by
  constructor
  · decide +kernel
  simp only [allGamma,Probe.children,List.map_flatMap,List.map_map,Function.comp_def]

theorem counts :
    parents.card = 46 ∧ selected.length = 144 ∧ edgeRows.length = 133 ∧
    contactRows.length = 11 ∧ (loopRows.map (fun r => r.2.serial)).Perm [161,162,169,170,171,172] := by
  decide +kernel

theorem sourceIds : ∀ r ∈ mainRows Sigma.table, r.2.serial ∈ parents := by decide +kernel

end Lines
end
end QED.OrderNine.Campaign.Source.Reduction
end

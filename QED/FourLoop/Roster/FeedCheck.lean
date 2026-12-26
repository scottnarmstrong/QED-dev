/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedItems
public import QED.FourLoop.Roster.SourceSigmaTwo
public import QED.FourLoop.Roster.SourcePiTwo
public import QED.FourLoop.Roster.SourceGammaTwo
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite check of every inherited term and of all multiplicities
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


def outputs (T : Table nf na k) := (extraRows T).map (Item.id ∘ generated)

def needed (m : ℕ) (U : Table nf na l) :=
  ((rows U).flatMap (expanded m)).map Item.id

structure Match (m : ℕ) (T : Table nf na k) (U : Table nf na l) : Prop where
  high : ∀ r ∈ extraRows T, High r
  low : ∀ r ∈ rows U, Low r
  exact_count : (outputs T ++ outputs T).Perm (needed m U)
  grade : k ≤ 7 ∧ l ≤ 7
  drop : U.Clears 1
  complete : U.Complete


theorem sigma : Match 2 Sigma.table SigmaTwo.table := by
  refine ⟨?_,?_,?_,?_,?_,SigmaTwo.complete⟩ <;> decide +kernel

theorem pi : Match 2 Pi.table PiTwo.table := by
  refine ⟨?_,?_,?_,?_,?_,PiTwo.complete⟩ <;> decide +kernel

theorem gamma : Match 3 Gamma.table GammaTwo.table := by
  refine ⟨?_,?_,?_,?_,?_,GammaTwo.complete⟩ <;> decide +kernel

def count (T : Table nf na k) :=
  ((mainRows T).length,(extraRows T).length,(rows T).length)

theorem inventory :
    count Sigma.table = (46,24,70) ∧ count Pi.table = (39,21,60) ∧
    count Gamma.table = (139,57,196) ∧ 46+39+139=224 ∧ 24+21+57=102 := by decide +kernel

end
end QED.OrderNine.Campaign.Source.Reduction
end

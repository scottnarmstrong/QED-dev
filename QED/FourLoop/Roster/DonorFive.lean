/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.DonorBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The complete list of open rows affected by a level-two substitution
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.OpenCatalogue QED.OpenCatalogue.Routing
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Donor
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}

private theorem row117 : group ![1,1,7] = [⟨kS4,repS4,fun _ => 2⟩] := by
  exact single _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row126 : group ![1,2,6] = [] := by
  apply List.length_eq_zero_iff.mp
  decide +kernel

private theorem row162 : group ![1,6,2] = [] := by
  apply List.length_eq_zero_iff.mp
  decide +kernel

private theorem row171 : group ![1,7,1] = [⟨kS3,repS3,fun _ => 2⟩] := by
  exact single _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row216 : group ![2,1,6] = [] := by
  apply List.length_eq_zero_iff.mp
  decide +kernel

private theorem row261 : group ![2,6,1] = [] := by
  apply List.length_eq_zero_iff.mp
  decide +kernel

private theorem row612 : group ![6,1,2] = [] := by
  apply List.length_eq_zero_iff.mp
  decide +kernel

private theorem row621 : group ![6,2,1] = [] := by
  apply List.length_eq_zero_iff.mp
  decide +kernel

private theorem row711 : group ![7,1,1] = [⟨kS2,repS2,fun _ => 2⟩] := by
  exact single _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row1116 : group ![1,1,1,6] = [] := by
  apply List.length_eq_zero_iff.mp
  decide +kernel

private theorem row1161 : group ![1,1,6,1] = [⟨kS1,repS1,fun _ => 2⟩] := by
  exact single _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row1611 : group ![1,6,1,1] = [⟨kS0,repS0,fun _ => 2⟩] := by
  exact single _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem row6111 : group ![6,1,1,1] = [] := by
  apply List.length_eq_zero_iff.mp
  decide +kernel

theorem charges : chosen 3 =
    [⟨kS4,repS4,fun _ => 2⟩, ⟨kS3,repS3,fun _ => 2⟩, ⟨kS2,repS2,fun _ => 2⟩] := by
  have h : keep 3 = [![1,1,7],![1,2,6],![1,6,2],![1,7,1],![2,1,6],![2,6,1],![6,1,2],![6,2,1],![7,1,1]] := by
    decide +kernel
  simp only [chosen,h,List.flatMap_cons,List.flatMap_nil,row117,row126,row162,row171,row216,row261,row612,row621,row711]
  rfl

theorem lines : chosen 4 =
    [⟨kS1,repS1,fun _ => 2⟩, ⟨kS0,repS0,fun _ => 2⟩] := by
  have h : keep 4 = [![1,1,1,6],![1,1,6,1],![1,6,1,1],![6,1,1,1]] := by
    decide +kernel
  simp only [chosen,h,List.flatMap_cons,List.flatMap_nil,row1116,row1161,row1611,row6111]
  rfl
end
end QED.OrderNine.Campaign.Donor
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.DonorRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Identify the five surviving entries with the T1 counterterm classes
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

def scaled (P : Params) (D : Ct) := ctParamsLevel P (flavors P) D 2

def row (R : Params) (p' p : Momentum) (μ i j : Fin 4) (k : Fin 5) :=
  contractionValue₂ R (sCls k).rep (fun _ => p') (fun _ => p) (fun _ => p'-p)
    (fun _ => i) (fun _ => j) (fun _ => μ)

theorem five_eq (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4) :
    five P D p' p μ i j = ∑ k, row (scaled P D) p' p μ i j k := by
  have hmom : (fun _ : Fin 1 => p') 0 = (fun _ : Fin 1 => p) 0 + (fun _ : Fin 1 => p'-p) 0 := by
    simp
  simp only [five,picked,charges,lines,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Routing.original]
  rw [contractionValue_eq_ctLevel P _ D _ cycle_repS4,repS4_eq,
    value_relabelK _ hmom repD1At1_isOnePI,
    contractionValue_eq_ctLevel P _ D _ cycle_repS3,repS3_eq,
    value_relabelK _ hmom repD1At2_isOnePI,
    contractionValue_eq_ctLevel P _ D _ cycle_repS2,repS2_eq,
    value_relabelK _ hmom repD1At3_isOnePI,
    contractionValue_eq_ctLevel P _ D _ cycle_repS1,repS1_eq,
    value_relabelK _ hmom repD2In_isOnePI,
    contractionValue_eq_ctLevel P _ D _ cycle_repS0,repS0_eq,
    value_relabelK _ hmom repD2Out_isOnePI]
  rw [Fin.sum_univ_five]
  change (row (scaled P D) p' p μ i j 4 + (row (scaled P D) p' p μ i j 3 +
    row (scaled P D) p' p μ i j 2)) +
    (row (scaled P D) p' p μ i j 1 + row (scaled P D) p' p μ i j 0) = _
  abel
end
end QED.OrderNine.Campaign.Donor
end

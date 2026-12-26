/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SpectatorForms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Balanced sum of bubble and photon counterterm placements
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.GradedProof.VP2 QED.OrderNine.VertexReduction
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Spectator
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}
open Ledger QED.Graded

def atPoint (P : Params) (D : Ct) (p' p : Momentum) : Vertex :=
  fun μ => (1/I) • ∑ k : Fin 5,
    (-cbVal P (flavors P) D p' p μ k + ∑ s, cdVal P (flavors P) D p' p μ s k)

theorem chunk_eq (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4) :
    chunk P p' p μ i j D = atPoint P (offset P D) p' p μ i j := by
  rw [chunk,targets,List.map_append,List.sum_append,Charge.unroll]
  simp only [List.map_map,Function.comp_def,← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange,bubble_eq,slot_eq,atPoint,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Matrix.add_apply,Matrix.neg_apply,Finset.sum_add_distrib]

def borrowed : Amplitude := fun P D p' p ε => atPoint {P with ε} (offset P D) p' p

theorem exact_sub (ho : Only D E) (P : Params) :
    raw (lookup roster) .III P D - raw (lookup roster) .III P E =
      borrowed P D - borrowed P E := by
  funext p' p ε μ
  ext i j
  have he := change P p' p μ i j ho ε
  rw [chunk_eq,chunk_eq] at he
  exact he
end
end QED.OrderNine.Campaign.Spectator
end

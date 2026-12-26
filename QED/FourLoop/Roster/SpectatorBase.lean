/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.RegradeSplit
public import QED.FourLoop.Roster.SoftPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The only III rows affected by changing level one on the open line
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

def touches (r : RepC N) := decide (∃ t, r.grad t = 1 ∧ r.kinds t.1 ≠ .photonCt)

def picked (n : ℕ) := (Charge.byJob .III n).filter touches

theorem large (h : 7 ≤ N) : picked N = [] := by
  rw [picked,List.filter_eq_nil_iff]
  intro r hr h
  obtain ⟨t,ht,_⟩ := of_decide_eq_true h
  have hu := Charge.large_ct r.grad t
  rw [(Charge.good hr).2] at hu
  omega

def up (κ : Fin N → Wick.VertexKind) : Grading κ :=
  fun t => if κ t.1 = .photonCt then 0 else 1

def bubble : Fin 5 → Core :=
  ![⟨_,⟨_,repCB0,up _⟩,isOnePI_repCB0⟩,
    ⟨_,⟨_,repCB1,up _⟩,isOnePI_repCB1⟩,
    ⟨_,⟨_,repCB2,up _⟩,isOnePI_repCB2⟩,
    ⟨_,⟨_,repCB3,up _⟩,isOnePI_repCB3⟩,
    ⟨_,⟨_,repCB4,up _⟩,isOnePI_repCB4⟩]

def slot (s : Fin 2) : Fin 5 → Core :=
  ![⟨_,⟨_,repCD0 s,up _⟩,isOnePI_repCD0 s⟩,
    ⟨_,⟨_,repCD1 s,up _⟩,isOnePI_repCD1 s⟩,
    ⟨_,⟨_,repCD2 s,up _⟩,isOnePI_repCD2 s⟩,
    ⟨_,⟨_,repCD3 s,up _⟩,isOnePI_repCD3 s⟩,
    ⟨_,⟨_,repCD4 s,up _⟩,isOnePI_repCD4 s⟩]

def targets : List Core :=
  (List.finRange 5).map bubble ++
  ((List.finRange 5).flatMap fun i => (List.finRange 2).map fun s => slot s i)

def bills (n : ℕ) : List Core := targets.filter fun v => v.size == n

theorem fifteen : targets.length = 15 := by decide +kernel
end
end QED.OrderNine.Campaign.Spectator
end

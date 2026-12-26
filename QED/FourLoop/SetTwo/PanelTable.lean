/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PanelOuter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Verify a rectangular table against every occurrence in the signed ledger
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Marked.Coil.Panel
open Mixed (Piece Id Duo Cell FieldsAt Ends indices extractCell Colors Match on)
open QED.Graded OrderNine

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {H : Host} {X : Data C H} {gr : Graded.Grading κ}
open Complex MeasureTheory Filter Topology
open QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open QED.PowerCounting QED.PowerCounting.Detour QED.PowerCounting.Frame
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV QED.TwoLoop
open Mixed (Linear Col basis realize)
noncomputable section
variable {P : Params} {D : Ct} {p' p : Momentum} {L : ℕ}
open OrderNine.Campaign OrderNine.Campaign.Ledger
open Tube (oneLoop)
variable {r : ℕ}
variable {j : Job} {f : ℕ → List Host}
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
variable {S : ι → Outer r} {A : β → Fin r → Piece} {g : ℕ → List (ι × β)}
variable {U : Device} {t : Ends}

def entry (S : ι → Outer r) (A : β → Fin r → Piece) (u : ι × β) : Picture :=
  ⟨r,S u.1,A u.2⟩

def keys (g : ℕ → List (ι × β)) := (List.range 10).flatMap g

structure Layout (f : ℕ → List Host) (S : ι → Outer r)
    (A : β → Fin r → Piece) (g : ℕ → List (ι × β)) : Prop where
  check : ∀ n, (f n).map picture = (g n).map (entry S A)
  nodup : (keys g).Nodup
  size : (keys g).length = Fintype.card (ι × β)

theorem Layout.full (h : Layout f S A g) : (keys g).toFinset = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h.nodup,h.size])

theorem Layout.covers (h : Layout f S A g) (i : ι) (a : β) :
    ∃ n, ∃ H ∈ f n, picture H = entry S A (i,a) := by
  have h' : (i,a) ∈ (keys g).toFinset := by rw [h.full]; exact Finset.mem_univ _
  obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h')
  refine ⟨n,List.mem_map.mp ?_⟩
  rw [h.check]
  exact List.mem_map_of_mem hn

theorem Layout.sum (h : Layout f S A g) (v : Picture → ℂ) :
    (∑ n ∈ Finset.range 10, ((f n).map fun H => v (picture H)).sum) =
    ∑ i, ∑ a, v (entry S A (i,a)) := by
  have he (n : ℕ) : (f n).map (fun H => v (picture H)) =
      (g n).map (fun u => v (entry S A u)) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map v) (h.check n)
  have hs := Fintype.sum_prod_type (fun u => v (entry S A u))
  rw [← hs,← h.full,List.sum_toFinset _ h.nodup]
  rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  simp only [keys,List.flatMap_def,List.map_flatten,List.sum_flatten,
    List.map_map,Function.comp_def,he]
end
end QED.ChainPilot.Marked.Coil.Panel
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripCertified
public import QED.FourLoop.Roster.StripSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every marked survivor is an absolutely convergent energy-first integral
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction Ledger
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


variable {P X : Params} {D : Ct} {r : RepC N}

theorem lookup_core (hn : N < 10) (hr : r ∈ survivors roster N) (hc : marked r = true) :
    ∃ z ∈ basis, code (reduced r) = z.key := by
  have ha : identify r ∈ (requests N).map (ref basisAt) := by
    rw [← verified N hn]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,hc⟩)
  obtain ⟨q,hq,he⟩ := List.mem_map.mp ha
  have hv : q ∈ wanted :=
    match_all.mem_iff.mp (List.mem_flatMap.mpr ⟨N,List.mem_range.mpr hn,hq⟩)
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hv
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hq
  refine ⟨basisAt i,?_,congrArg Prod.fst he.symm⟩
  rw [← read]
  exact List.mem_map_of_mem hi

theorem regular (hp : Conditions P D) (hn : N < 10) (hr : r ∈ survivors roster N)
    (hc : marked r = true) (hu : Constant (OrderNine.flavors P) D r.rep r.grad)
    (p' p : Momentum) (μ a b : Fin 4) : OK r P D p' p μ a b := by
  obtain ⟨z,hz,he⟩ := lookup_core hn hr hc
  have hi := (surviving roster hn hr).1.1
  have hx : OK (reduced r) P D p' p μ a b :=
    reg_same (r:=reduced r) (z:=z) ((irreducible _).mpr hi) he (certified hp hz p' p μ a b)
  exact (reduction P (OrderNine.flavors P) D (fun _ => a) (fun _ => b) (fun _ => μ)
    hi hu (by simp) (pOut:=fun _ => p') (pIn:=fun _ => p) (kIn:=fun _ => p'-p)).2 hx

theorem at_positive_epsilon (hd : through X D)
    (h₁ : 1 + X.c₁ + X.c₂ = 0) (h₂ : X.m ^ 2 + X.c₁ * X.M₁ ^ 2 + X.c₂ * X.M₂ ^ 2 = 0)
    {ε : ℝ} (hε : 0 < ε) (hn : N < 10) (hr : r ∈ survivors roster N)
    (hc : marked r = true) (p' p : Momentum) (μ a b : Fin 4) :
    OK r {X with ε} D p' p μ a b := by
  have h := (surviving roster hn hr).1
  have hp : Conditions {X with ε} D := ⟨hε,h₁,h₂,fun f => hd.1 f 0 (by decide)⟩
  exact regular hp hn hr hc (ninth hd h.1 h.2.le (OrderNine.flavors {X with ε}))
    p' p μ a b

theorem assigned_bridge {E : Campaign.Entry N} (hn : 4 ≤ N) (ht : N < 10)
    (he : E ∈ roster.rows N) (hc : marked E.row = true) :
    ∃ z ∈ basis, code (reduced E.row) = z.key ∧
      Bridge E (share (labels E.row.grad) (BaseValue z)) := by
  have hr : E.row ∈ survivors roster N :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem he))
  obtain ⟨z,hz,hs⟩ := lookup_core ht hr hc
  exact ⟨z,hz,hs,reuse (serves hz) hn hs⟩

end
end QED.OrderNine.Campaign.Charge
end

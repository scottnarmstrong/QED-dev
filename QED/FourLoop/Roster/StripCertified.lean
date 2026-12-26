/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripUse
public import QED.FourLoop.Roster.StripLower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All retained charge inputs converge, including the 143 shared graphs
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


open QED.ThreeLoop QED.Graded QED.Numerical.Level

local instance (C : Contraction 1 1 κ) : Decidable (IsOpenLineOnly C) := by
  unfold IsOpenLineOnly
  infer_instance

theorem small_grades :
    ∀ z ∈ basis, z.grade = 7 ∨ z.grade = 5 ∨ IsOpenLineOnly z.row.rep := by decide +kernel

variable {P : Params} {D : Ct}

theorem Conditions.clear (hp : Conditions P D) : Conditions P (cleared D 2) := by
  exact ⟨hp.pos,hp.zero,hp.second,fun f => by
    simpa [cleared,replaceAt,Counterterms.withLevel] using hp.ct f⟩

theorem gamma (hp : Conditions P D) {e : Source.Entry 1 1 7 N} (he : e.discard = false)
    {pOut pIn kIn : Fin 1 → Momentum} (hm : pOut 0 = pIn 0 + kIn 0)
    (αOut βIn μ : Fin 1 → Fin 4) :
    VertexReduction.Regular P (OrderNine.flavors P) D e.rep e.grad pOut pIn kIn αOut βIn μ :=
  seven _ _ _ hp hm e.irreducible e.degree (Source.even_iff.mp (e.parity.mp he))

theorem all_charge_inputs (hp : Conditions P D) {e : Source.Entry 1 1 7 N}
    (he : e ∈ Source.Gamma.table.inputs N)
    (p' p : Momentum) (μ a b : Fin 4) :
    VertexReduction.Regular P (OrderNine.flavors P) (cleared D 2) e.rep e.grad
      ![p'] ![p] ![p'-p] ![a] ![b] ![μ] := by
  have hh := (List.mem_filter.mp (List.mem_filter.mp he).1).2
  exact gamma hp.clear (e:=e) (by simpa using hh) (by simp) _ _ _

theorem certified (hp : Conditions P D) {z : Core} (hz : z ∈ basis)
    (p' p : Momentum) (μ a b : Fin 4) :
    OK z.row P D p' p μ a b := by
  rcases small_grades z hz with h|h|h
  · obtain ⟨y,hy,hk,_⟩ := same_term P D p' p μ a b z hz h
    refine reg_same (r:=z.row) (z:=y) z.valid hk ?_
    obtain ⟨n,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    have hh := (List.mem_filter.mp (List.mem_filter.mp he).1).2
    exact gamma hp (e:=e) (by simpa using hh) (by simp) _ _ _
  · exact five _ _ _ hp (by simp) z.valid h
  · exact ChainProof.SetELink.jointEnergyFirstIntegrable_openLine_graded P _ D z.row.grad
      hp.pos h z.valid.1 z.valid.2.1 _ _ _ _ _ _ _

def BaseValue (z : Core) : Response := fun P D p' p μ a b => term P D p' p μ a b z.row

theorem serves {z : Core} (hz : z ∈ basis) : Serves z (BaseValue z) :=
  ⟨fun hp p' p μ a b => ⟨certified (conditions hp) hz p' p μ a b,rfl⟩⟩

end
end QED.OrderNine.Campaign.Charge
end

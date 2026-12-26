/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All 143 three-loop targets are already in the charge list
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



def gammaInputs :=
  (List.range 8).flatMap fun n => (((Source.Gamma.table.inputs n).map ofSource).filter
    (fun z => !marked z.row))

theorem reused :
    (basis.filter (fun z => z.grade == 7)).map Core.key = gammaInputs.map Core.key := by
  decide +kernel

theorem demand : gammaInputs.length = 143 := by
  simpa only [List.length_map,sizes.2.1] using (congrArg List.length reused).symm

theorem clean (z : Core) (hz : z ∈ gammaInputs) :
    z.grade = 7 ∧ marked z.row = false := by
  obtain ⟨n,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨hh,he⟩ := List.mem_filter.mp hz
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hh
  exact ⟨r.degree,by simpa using he⟩

theorem same_term (P : Params) (D : Ct) (p' p : Momentum) (μ a b : Fin 4)
    (z : Core) (hz : z ∈ basis) (hk : z.grade = 7) :
    ∃ y ∈ gammaInputs, z.key = y.key ∧
      term P D p' p μ a b z.row = term P D p' p μ a b y.row := by
  have hh : z.key ∈ (basis.filter (fun z => z.grade == 7)).map Core.key :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,by simp [hk]⟩)
  rw [reused] at hh
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hh
  exact ⟨y,hy,he.symm,same P D p' p μ a b z.valid y he.symm⟩

end
end QED.OrderNine.Campaign.Charge
end

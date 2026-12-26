/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.ProbeParents
public import QED.FourLoop.Roster.ProbeSeven
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterterm charge sources grouped before any cancellations
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open Layout QED.ChainProof.SetCLink
namespace Probe

variable {k n : ℕ}

namespace Seven

theorem unique {κ : Fin n → Wick.VertexKind} {C : Contraction 1 1 κ}
    {g : Graded.Grading κ} (hi : IsOnePI C) (hg : Graded.gradedOrder κ g = 7) :
    ∃! x, x ∈ trials.zip (children Gamma.table) ∧ x.2.key = signature C g := by
  apply paired.by_child
  rw [outputs]
  obtain ⟨ht,hm⟩ := Gamma.complete C g hi hg
  exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),hm⟩

variable (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (f : F) (p' p : Fin 4 → ℝ)

theorem self :
    Graded.selfEnergyPart P Φ D f 3 p =
      ∑ i ∈ serials Sigma.table, selfTerm P Φ D f p Sigma.table i :=
  self_part (k:=3) P Φ D f p Sigma.table Sigma.complete

theorem vertex (μ : Fin 4) :
    Graded.vertexPart P Φ D f 3 p' p μ =
      ∑ i ∈ serials Sigma.table, childTerm P Φ D f p' p μ trials (children Gamma.table) i :=
  vertex_part (k:=3) (S:=Sigma.table) (T:=Gamma.table) P Φ D f p' p μ Gamma.complete paired

end Seven

end Probe
end Campaign.Source

end
end QED.OrderNine
end

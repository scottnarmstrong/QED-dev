/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripParity
public import QED.FourLoop.Roster.StripChains
public import QED.Frozen.ThreeLoop.JointEnergyFirstIntegrableSetA
public import QED.Frozen.ThreeLoop.JointEnergyFirstIntegrableSetC
public import QED.Frozen.ThreeLoop.JointEnergyFirstIntegrableSetD
public import QED.Frozen.VPChain.JointEnergyFirstIntegrableVertexChainTwo
public import QED.Frozen.Graded.JointEnergyFirstIntegrableConnectedPartFive
public import QED.TotalProof.Cover
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute integrability for the surviving grade-seven vertex at all momenta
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


open QED.ThreeLoop QED.Graded QED.GradedProof.RPi4

/-- No upper bound on ε and no photon or electron mass inequalities are needed here. -/
structure Conditions (P : Params) (D : Ct) : Prop where
  pos : 0 < P.ε
  zero : 1 + P.c₁ + P.c₂ = 0
  second : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0
  ct : ∀ f, D.d₁ f 0 = D.d₁ (leptonRep f) 0 ∧ D.d₂ f 0 = D.d₂ (leptonRep f) 0 ∧
      D.dm f 0 = D.dm (leptonRep f) 0

variable {P : Params} {D : Ct}

theorem conditions (hp : ChainPilot.Mixed.PositiveData P D) : Conditions P D :=
  ⟨hp.he,hp.phys.ha,hp.phys.hb,hp.ct⟩

theorem Conditions.first (hp : Conditions P D) (b : Fields) (hb : leptonRep b = b) :
    ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = b), (OrderNine.flavors P).coeff f = 0 :=
  leptonFlavors_blockPV₁ P noHeavy hp.zero (fun j => j.elim0) b hb

theorem Conditions.square (hp : Conditions P D) (b : Fields) (hb : leptonRep b = b) :
    ∑ f ∈ Finset.univ.filter (fun f => leptonRep f = b),
      (OrderNine.flavors P).coeff f * (OrderNine.flavors P).mass f ^ 2 = 0 :=
  leptonFlavors_blockPV₂ P noHeavy hp.second (fun j => j.elim0) b hb

variable {pOut pIn kIn : Fin 1 → Momentum} (αOut βIn μ : Fin 1 → Fin 4)

theorem seven (hp : Conditions P D) (hm : pOut 0 = pIn 0 + kIn 0)
    (hi : IsOnePI C) (hg : gradedOrder κ g = 7) (he : ¬ HasOddCycle C) :
    VertexReduction.Regular P (OrderNine.flavors P) D C g pOut pIn kIn αOut βIn μ := by
  rcases QED.TotalProof.isOnePI_seven_cover C g hg hi (parity he) with h|h|h|h|h
  · exact jointEnergyFirstIntegrable_setA P _ D leptonRep hp.pos leptonRep_idem
      hp.first hp.square hp.ct g hg C h pOut pIn kIn hm αOut βIn μ
  · unfold VertexReduction.Regular density
    rw [chain_amplitude P D h hg]
    exact VPChain.jointEnergyFirstIntegrable_vertexChain_two (update P D) hp.pos
      hp.zero hp.second C h hm αOut βIn μ
  · exact jointEnergyFirstIntegrable_setC P _ D leptonRep hp.pos leptonRep_idem
      hp.first hp.square hp.ct g hg C hi h pOut pIn kIn hm αOut βIn μ
  · exact jointEnergyFirstIntegrable_setD P _ D leptonRep hp.pos leptonRep_idem
      hp.first hp.square hp.ct g hg C hi h pOut pIn kIn hm αOut βIn μ
  · exact ChainProof.SetELink.jointEnergyFirstIntegrable_openLine_graded P _ D g hp.pos
      h hi.1 hi.2.1 pOut pIn kIn αOut βIn μ _

theorem five (hp : Conditions P D) (hm : pOut 0 = pIn 0 + kIn 0)
    (hi : IsOnePI C) (hg : gradedOrder κ g = 5) :
    VertexReduction.Regular P (OrderNine.flavors P) D C g pOut pIn kIn αOut βIn μ :=
  jointEnergyFirstIntegrable_connectedPart_five P _ D leptonRep hp.pos leptonRep_idem
    hp.first hp.square hp.ct g hg C ⟨hi.1,hi.2.1⟩ pOut pIn kIn hm αOut βIn μ

end
end QED.OrderNine.Campaign.Charge
end

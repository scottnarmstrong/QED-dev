/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixAmplitude
public import QED.FourLoop.SetOne.MixAll

/-!
# The prescribed mixed Wick sum equals the routed joint integrals
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop
theorem signed_routed (P : Params) (D : Ct) (p' p : Momentum) (t : Ends)
    (R : RepC N) (hr : Routed R A B) :
    signed P D p' p t.2.2 t.1 t.2.1 R =
      jointEnergyFirstIntegral (L A B) (raw P D A B p' p t) := by
  obtain ⟨X,h,ha,hi⟩ := hr
  exact h.value ha hi P D p' p t

theorem wick (P : Params) (D : Ct) (p' p : Momentum) (t : Ends) :
    selected P D p' p P.ε t.2.2 t.1 t.2.1 = (1/I) * ∑ j : Label,
      jointEnergyFirstIntegral (L (left j) (right j))
        (raw P D (left j) (right j) p' p t) := by
  refine eval table covered P D p' p _ _ _ _ ?_
  exact fun n E hE => signed_routed P D p' p t E.row (routed n E hE)

end QED.ChainPilot.Mixed
end

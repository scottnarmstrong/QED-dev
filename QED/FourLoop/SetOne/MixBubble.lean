/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixCell
public import QED.FourLoop.SetOne.TripleAmplitude

/-!
# The unrenormalized one-loop polarization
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

open QED.ChainProof.SetANest QED.TwoLoop.Enumeration
open QED.GradedProof.SE2 (fv4 k_gC k_ggf)
variable (P : Params) (D : Ct) (k : Momentum)

open Spectral.Path

theorem inner_bubble (q : Fin 1 → Momentum) (a : Duo) :
    inner P D .bubble k q a =
      (1/I) * vacuumPolarizationIntegrand P P.ε (-k) (q 0) a.1 a.2 := by
  rw [inner_eq (A:=.bubble) P D k q a rfl rfl, bubble_eq,
    Fintype.sum_sum_type,show (Finset.univ : Finset (Fin 0 × Fin 3)) = ∅ by simp,
    Finset.sum_empty,add_zero]
  have hc : (-1:ℂ) * (1/I) * norm Piece.bubble.d = (1/I) * (-1 * norm4) := by
    rw [mul_comm (-1:ℂ),mul_assoc]
    rfl
  rw [hc,mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  unfold spins closedLoop
  erw [sum_pi_null,loop2,Fin.prod_univ_zero,mul_one]
  rw [trace_rotate4 (electronPropagator _ _ _),sq (I * _)]
  rfl

end QED.ChainPilot.Mixed
end

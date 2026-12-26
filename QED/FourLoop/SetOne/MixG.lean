/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixCell
public import QED.ChainProof.SetANestLGU
public import QED.ChainProof.SetANestLGW

/-!
# Matching the two current counterterms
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

theorem inner_G0 (q : Fin 1 → Momentum) (a : Duo) :
    inner P D .G0 k q a = -1 * (1/I) *
      guInner P (flavors P) D k (q 0) a.1 a.2 := by
  rw [inner_eq (A:=.G0) P D k q a rfl rfl, guInner,
    regulatedAmplitude_of_oneLoop (flavors P) P D oneLoop_repG0 (fvK k_gC 0)]
  conv_rhs => rw [← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  obtain ⟨m0,m1⟩ := g0Mom_apply (-k) (q 0)
  rw [g0_amplitude,m0,m1]
  unfold spins
  erw [sum_pi_null,loop2,Fin.prod_univ_zero,mul_one]
  rfl

theorem inner_G1 (q : Fin 1 → Momentum) (a : Duo) :
    inner P D .G1 k q a = -1 * (1/I) *
      gwInner P (flavors P) D k (q 0) a.1 a.2 := by
  rw [inner_eq (A:=.G1) P D k q a rfl rfl, gwInner,
    regulatedAmplitude_of_oneLoop (flavors P) P D oneLoop_repG1 (fvK k_gC 0)]
  conv_rhs => rw [← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  obtain ⟨m0,m1⟩ := g1Mom_apply (-k) (q 0 + -k)
  rw [g1_amplitude,m0,m1,add_sub_cancel_right]
  unfold spins
  erw [sum_pi_null,loop2,Fin.prod_univ_zero,mul_one]
  conv_rhs => arg 2;rw [trace_rotate4,trace_rotate4]
  rw [mul_comm (factor _ _ _ _) (factor _ _ _ _)]
  rfl

end QED.ChainPilot.Mixed
end

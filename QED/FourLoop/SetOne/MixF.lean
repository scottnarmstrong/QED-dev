/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixCell
public import QED.ChainProof.SetANestLFA
public import QED.ChainProof.SetANestLFB

/-!
# Matching the two electron counterterms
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

theorem inner_F0 (q : Fin 1 → Momentum) (a : Duo) :
    inner P D .F0 k q a = -1 * (1/I) *
      faInner P (flavors P) D k (q 0) a.1 a.2 := by
  rw [inner_eq (A:=.F0) P D k q a rfl rfl, faInner,
    regulatedAmplitude_of_oneLoop (flavors P) P D oneLoop_repF0 (fvK k_ggf 0)]
  conv_rhs => rw [← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  obtain ⟨m0,m1,m2⟩ := f0Mom_apply (-k) (q 0)
  rw [f0_amplitude,m0,m1,m2,add_comm (-k)]
  unfold spins
  erw [sum_pi_null,loop3,Fin.prod_univ_zero,mul_one]
  rw [mul_right_comm (factor _ _ _ _) (factor _ _ _ _) (factor _ _ _ _)]
  rfl

theorem inner_F1 (q : Fin 1 → Momentum) (a : Duo) :
    inner P D .F1 k q a = -1 * (1/I) *
      fbInner P (flavors P) D k (q 0) a.1 a.2 := by
  rw [inner_eq (A:=.F1) P D k q a rfl rfl, fbInner,
    regulatedAmplitude_of_oneLoop (flavors P) P D oneLoop_repF1 (fvK k_ggf 0)]
  conv_rhs => rw [← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  obtain ⟨m0,m1,m2⟩ := f1Mom_apply (-k) (q 0 + k)
  rw [f1_amplitude,m0,m1,m2,show -k + (q 0 + k) = q 0 by abel]
  unfold spins
  erw [sum_pi_null,loop3,Fin.prod_univ_zero,mul_one]
  rfl

end QED.ChainPilot.Mixed
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixCell
public import QED.ChainProof.SetANestVA
public import QED.ChainProof.SetANestVB
public import QED.ChainProof.SetANestVC

/-!
# Matching the three two-loop polarizations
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

theorem four_gauge (e y z : ℂ) :
    (I*e*(I*e)*(I*e)*(I*e)) * (1/I)^4 * y * ((1/I)*z) =
    (I*e)^4 * (1/I)^5 * (z*y) := by ring

theorem inner_VA (he : P.ε ≠ 0) (q : Fin 2 → Momentum) (a : Duo) :
    inner P D .VA k q a = -1 * (1/I) *
      vSumF (flavors P) P.e aVA baseVA cVA P.mγ P.Λ P.ε (-k) q a.1 a.2 := by
  rw [inner_eq (A:=.VA) P D k q a rfl rfl, v3a_vSumF_eq P (flavors P) D he,
    regulatedAmplitude_of_oneLoop (flavors P) P D oneLoop_repVA (fv4 0)]
  conv_rhs => rw [← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  obtain ⟨m0,m1,m2,m3,m4⟩ := vaMom_apply (-k) q
  rw [va_amplitude,m0,m1,m2,m3,m4]
  unfold spins
  erw [sum_pi_one,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  erw [loop4,Fin.prod_univ_one]
  exact four_gauge P.e _ _

theorem inner_VB (he : P.ε ≠ 0) (q : Fin 2 → Momentum) (a : Duo) :
    inner P D .VB k q a = -1 * (1/I) *
      vSumF (flavors P) P.e aVB baseVB cVB P.mγ P.Λ P.ε (-k) q a.1 a.2 := by
  rw [inner_eq (A:=.VB) P D k q a rfl rfl, v3b_vSumF_eq P (flavors P) D he,
    regulatedAmplitude_of_oneLoop (flavors P) P D oneLoop_repVB (fv4 0)]
  conv_rhs => rw [← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  obtain ⟨m0,m1,m2,m3,m4⟩ := vbMom_apply (-k) q
  rw [vb_amplitude,m0,m1,m2,m3,m4,sub_neg_eq_add]
  unfold spins
  erw [sum_pi_one,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  erw [loop4,Fin.prod_univ_one]
  exact four_gauge P.e _ _

theorem inner_VC (he : P.ε ≠ 0) (q : Fin 2 → Momentum) (a : Duo) :
    inner P D .VC k q a = -1 * (1/I) *
      vSumF (flavors P) P.e aVC baseVC cVC P.mγ P.Λ P.ε (-k) q a.1 a.2 := by
  rw [inner_eq (A:=.VC) P D k q a rfl rfl, v3c_vSumF_eq P (flavors P) D he,
    regulatedAmplitude_of_oneLoop (flavors P) P D oneLoop_repVC (fv4 0)]
  conv_rhs => rw [← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  obtain ⟨m0,m1,m2,m3,m4⟩ := vcMom_apply (-k) q
  rw [vc_amplitude,m0,m1,m2,m3,m4]
  unfold spins
  erw [sum_pi_one,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  erw [loop4,Fin.prod_univ_one]
  exact four_gauge P.e _ _

end QED.ChainPilot.Mixed
end

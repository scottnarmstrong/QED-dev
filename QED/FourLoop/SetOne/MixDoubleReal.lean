/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixSingleReal

/-!
# Matching each two-loop analytic continuation on the real axis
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

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


def exchangeC (P : Params) :=
  -1*(1/I)*norm 2 * ((I*P.e)^4 * (1/I)^5)

theorem photon_row (P : Params) (c z : ℂ)
    {a : Fin 3 → ℂ} {b : Id → Id → ℝ → ℂ} {g : Id → Id → ℂ}
    (h : ∀ f, a f = z * ∑ u, ∑ v, g u v * b u v (P.mass f)) :
    c * (∑ f, (P.loopCoeff f:ℂ) * a f) = c * z * ∑ u, ∑ v, g u v * pv P (b u v) := by
  rw [mul_assoc]
  congr 1
  simp only [h,pv,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun f _ => by ring

variable (P : Params) (D : Ct)

theorem real_VA (a : Duo) :
    realLeg P D .VA a =
      fun k q => exchangeC P * realPart (Diagram.a.doubleC P a) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,exchangeC,realPart,Diagram.doubleC,fourC]
  apply photon_row
  intro i
  unfold spins
  erw [sum_pi_one,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  erw [loop4,Fin.prod_univ_one]
  simp only [Diagram.points,Diagram.photon,Diagram.shift,Matrix.cons_val,Function.comp_apply,
    sub_zero,← cv_sub,pairC,epC_cv,phC_cv,← Matrix.mul_assoc]
  exact four_gauge P.e _ _

theorem real_VB (a : Duo) :
    realLeg P D .VB a =
      fun k q => exchangeC P * realPart (Diagram.b.doubleC P a) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,exchangeC,realPart,Diagram.doubleC,fourC]
  apply photon_row
  intro i
  unfold spins
  erw [sum_pi_one,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  erw [loop4,Fin.prod_univ_one]
  simp only [Diagram.points,Diagram.photon,Diagram.shift,Matrix.cons_val,Function.comp_apply,
    ← cv_sub,← cv_add,pairC,epC_cv,phC_cv,← Matrix.mul_assoc]
  exact four_gauge P.e _ _

theorem real_VC (a : Duo) :
    realLeg P D .VC a =
      fun k q => exchangeC P * realPart (Diagram.c.doubleC P a) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,exchangeC,realPart,Diagram.doubleC,fourC]
  apply photon_row
  intro i
  unfold spins
  erw [sum_pi_one,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  erw [loop4,Fin.prod_univ_one]
  simp only [Diagram.points,Diagram.photon,Diagram.shift,Matrix.cons_val,Function.comp_apply,
    ← cv_sub,pairC,epC_cv,phC_cv,← Matrix.mul_assoc]
  exact four_gauge P.e _ _

end

end QED.ChainPilot.Mixed
end

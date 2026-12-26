/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixAnalytic

/-!
# Mass-independent counterterms in the one-loop analytic continuation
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


def gaugeC (P : Params) (e' : ℝ) := -1*(1/I)*norm 1 *
    (I*P.e * (I*e') * (1/I)^2)

def currentC (P : Params) (D : Ct) := gaugeC P (P.e^2 * D.d₁ (.inl 0) 0 * P.e)
def fermionC (P : Params) := -1*(1/I)*norm 1 *
    (I*P.e*(I*P.e) * (-I) * (1/I)^3)

def kineticC (P : Params) (D : Ct) : Extra :=
  some (P.e^2 * D.d₂ (.inl 0) 0,P.e^2 * D.dm (.inl 0) 0)

theorem scale_row (P : Params) (c z : ℂ) {a : Fin 3 → ℂ} {b : ℝ → ℂ}
    (h : ∀ f, a f = z * b (P.mass f)) :
    c * (∑ f, (P.loopCoeff f:ℂ) * a f) = c * z * pv P b := by
  rw [mul_assoc,pv,Finset.mul_sum (a:=z)]
  congr 1
  exact Finset.sum_congr rfl fun f _ => by rw [h];ring

variable (h : PositiveData P D)

theorem real_bubble (P : Params) (D : Ct) (a : Duo) :
    realLeg P D .bubble a = fun k q => gaugeC P P.e *
      realPart (oneC P a.swap none false) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,gaugeC,realPart,oneC,twoC]
  apply scale_row
  intro i
  unfold spins
  erw [sum_pi_null,loop2,Fin.prod_univ_zero,mul_one]
  simp only [pairC,extraC,Matrix.mul_one,Function.comp_apply,Bool.false_eq_true,
    ↓reduceIte,← cv_neg,← cv_add,epC_cv,Matrix.mul_assoc]

  simp only [← Matrix.mul_assoc]
  conv_rhs => arg 2; rw [trace_rotate4,trace_rotate4]
  rfl

include h in
theorem real_G0 (a : Duo) :
    realLeg P D .G0 a = fun k q => currentC P D *
      realPart (oneC P a.swap none false) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,currentC,gaugeC,realPart,oneC,twoC]
  apply scale_row
  intro i
  unfold spins
  erw [sum_pi_null,loop2,Fin.prod_univ_zero,mul_one]
  simp only [pairC,extraC,Matrix.mul_one,Function.comp_apply,Bool.false_eq_true,
    ↓reduceIte,← cv_neg,← cv_add,epC_cv,Matrix.mul_assoc]
  have h1 : D.d₁ (.inl i) 0 = D.d₁ (.inl 0) 0 := (h.ct (.inl i)).1
  rw [← h1]
  simp only [← Matrix.mul_assoc]
  conv_rhs => arg 2; rw [trace_rotate4,trace_rotate4]
  rfl

include h in
theorem real_G1 (a : Duo) :
    realLeg P D .G1 a = fun k q => currentC P D *
      realPart (oneC P a.swap none false) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,currentC,gaugeC,realPart,oneC,twoC]
  apply scale_row
  intro i
  unfold spins
  erw [sum_pi_null,loop2,Fin.prod_univ_zero,mul_one]
  simp only [pairC,extraC,Matrix.mul_one,Function.comp_apply,Bool.false_eq_true,
    ↓reduceIte,← cv_neg,← cv_add,epC_cv,Matrix.mul_assoc]
  have h1 : D.d₁ (.inl i) 0 = D.d₁ (.inl 0) 0 := (h.ct (.inl i)).1
  rw [← h1]
  simp only [← Matrix.mul_assoc]
  conv_rhs => arg 2; rw [trace_rotate4,trace_rotate4]
  rw [mul_comm (factor _ _ _ _) (factor _ _ _ _)]
  rfl

include h in
theorem real_F0 (a : Duo) :
    realLeg P D .F0 a = fun k q => fermionC P *
      realPart (oneC P a.swap (kineticC P D) false) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,fermionC,realPart,oneC,twoC]
  apply scale_row
  intro i
  unfold spins
  erw [sum_pi_null,loop3,Fin.prod_univ_zero,mul_one]
  simp only [pairC,kineticC,extraC,kin_cv,Function.comp_apply,Bool.false_eq_true,
    ↓reduceIte,← cv_neg,← cv_add,epC_cv,Matrix.mul_assoc]
  have h2 : D.d₂ (.inl i) 0 = D.d₂ (.inl 0) 0 := (h.ct (.inl i)).2.1
  have hm : D.dm (.inl i) 0 = D.dm (.inl 0) 0 := (h.ct (.inl i)).2.2
  rw [← h2,← hm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_rotate6,mul_right_comm (factor _ _ _ _) (factor _ _ _ _) (factor _ _ _ _)]
  simp only [Matrix.mul_assoc]
  rfl

include h in
theorem real_F1 (a : Duo) :
    realLeg P D .F1 a = fun k q => fermionC P *
      realPart (oneC P a (kineticC P D) true) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,fermionC,realPart,oneC,twoC]
  apply scale_row
  intro i
  unfold spins
  erw [sum_pi_null,loop3,Fin.prod_univ_zero,mul_one]
  simp only [pairC,kineticC,extraC,kin_cv,Function.comp_apply,↓reduceIte,
    ← cv_add,epC_cv,Matrix.mul_assoc]
  have h2 : D.d₂ (.inl i) 0 = D.d₂ (.inl 0) 0 := (h.ct (.inl i)).2.1
  have hm : D.dm (.inl i) 0 = D.dm (.inl 0) 0 := (h.ct (.inl i)).2.2
  rw [← h2,← hm]
  rfl

end

end QED.ChainPilot.Mixed
end

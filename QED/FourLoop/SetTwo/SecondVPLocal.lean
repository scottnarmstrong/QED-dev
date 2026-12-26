/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPGrowth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Local trace formulas under just the uniformity of the fermion coefficients
-/

@[expose] public section
open QED.WickModel MeasureTheory Filter Topology Complex
open QED.ChainProof.RepsIntBB QED.Dirac QED.OrderNine
open QED.ChainPilot.Mixed QED.TwoLoop QED.TwoLoop.Bridge
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Marked.Coil.Tube.Second
noncomputable section
open QED.ChainPilot.Energy (Mom)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {P : Params} {D : Ct} {m M : ℝ}
variable {Y : Type} {S R : Radius Y} {q : Y → Mom} {ε : Y → ℝ}
open QED.PowerCounting (Vec Space pack zeta)
open QED.ChainProof.RepsIntBB (mk)
variable {V : ℝ} {x : Y → Vec}
variable {z : Y → ℂ} {u : Space} {k : Y → Mom}
variable {d : ℕ} {w : Y → E d}
open QED.PowerCounting.Frame
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink

open QED.GradedProof.VP2
variable (h : QED.PowerCounting.Uniform (flavors P) D 2)

include h in
theorem actual_G0 (a : Duo) :
    realLeg P D .G0 a = fun k q => currentC P D *
      Mixed.realPart (oneC P a.swap none false) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,currentC,gaugeC,Mixed.realPart,oneC,twoC]
  apply scale_row
  intro i
  unfold spins
  erw [sum_pi_null,loop2,Fin.prod_univ_zero,mul_one]
  simp only [pairC,extraC,Matrix.mul_one,Function.comp_apply,Bool.false_eq_true,
    ↓reduceIte,← cv_neg,← cv_add,epC_cv,Matrix.mul_assoc]
  have h1 : D.d₁ (.inl i) 0 = D.d₁ (.inl 0) 0 := (h (.inl i) 0 (by decide)).1
  rw [← h1]
  simp only [← Matrix.mul_assoc]
  conv_rhs => arg 2; rw [trace_rotate4,trace_rotate4]
  rfl

include h in
theorem actual_G1 (a : Duo) :
    realLeg P D .G1 a = fun k q => currentC P D *
      Mixed.realPart (oneC P a.swap none false) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,currentC,gaugeC,Mixed.realPart,oneC,twoC]
  apply scale_row
  intro i
  unfold spins
  erw [sum_pi_null,loop2,Fin.prod_univ_zero,mul_one]
  simp only [pairC,extraC,Matrix.mul_one,Function.comp_apply,Bool.false_eq_true,
    ↓reduceIte,← cv_neg,← cv_add,epC_cv,Matrix.mul_assoc]
  have h1 : D.d₁ (.inl i) 0 = D.d₁ (.inl 0) 0 := (h (.inl i) 0 (by decide)).1
  rw [← h1]
  simp only [← Matrix.mul_assoc]
  conv_rhs => arg 2; rw [trace_rotate4,trace_rotate4]
  rw [mul_comm (Mixed.factor _ _ _ _) (Mixed.factor _ _ _ _)]
  rfl

include h in
theorem actual_F0 (a : Duo) :
    realLeg P D .F0 a = fun k q => fermionC P *
      Mixed.realPart (oneC P a.swap (kineticC P D) false) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,fermionC,Mixed.realPart,oneC,twoC]
  apply scale_row
  intro i
  unfold spins
  erw [sum_pi_null,loop3,Fin.prod_univ_zero,mul_one]
  simp only [pairC,kineticC,extraC,kin_cv,Function.comp_apply,Bool.false_eq_true,
    ↓reduceIte,← cv_neg,← cv_add,epC_cv,Matrix.mul_assoc]
  have h2 : D.d₂ (.inl i) 0 = D.d₂ (.inl 0) 0 := (h (.inl i) 0 (by decide)).2.1
  have hm : D.dm (.inl i) 0 = D.dm (.inl 0) 0 := (h (.inl i) 0 (by decide)).2.2
  rw [← h2,← hm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_rotate6,mul_right_comm (Mixed.factor _ _ _ _) (Mixed.factor _ _ _ _) (Mixed.factor _ _ _ _)]
  simp only [Matrix.mul_assoc]
  rfl

include h in
theorem actual_F1 (a : Duo) :
    realLeg P D .F1 a = fun k q => fermionC P *
      Mixed.realPart (oneC P a (kineticC P D) true) k q := by
  funext k q
  rw [realLeg,row_eq _ _ _ _ _ rfl rfl,fermionC,Mixed.realPart,oneC,twoC]
  apply scale_row
  intro i
  unfold spins
  erw [sum_pi_null,loop3,Fin.prod_univ_zero,mul_one]
  simp only [pairC,kineticC,extraC,kin_cv,Function.comp_apply,↓reduceIte,
    ← cv_add,epC_cv,Matrix.mul_assoc]
  have h2 : D.d₂ (.inl i) 0 = D.d₂ (.inl 0) 0 := (h (.inl i) 0 (by decide)).2.1
  have hm : D.dm (.inl i) 0 = D.dm (.inl 0) 0 := (h (.inl i) 0 (by decide)).2.2
  rw [← h2,← hm]
  rfl

end
end QED.ChainPilot.Marked.Coil.Tube.Second
end

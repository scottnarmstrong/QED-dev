/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.CoilProduct
public import QED.ChainProof.RepsIntBBRot
public import QED.ChainProof.RepsIntBBJoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Subtract at positive mass to retain Pauli–Villars decay on the shifted contour
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}

open QED.WickModel.VacuumPolarizationLimit

def diff (P : Params) (f : Fin 3) : ℂ := (P.mass f:ℂ)^2 - (P.m:ℂ)^2
def numerator (P : Params) (A B : CVec) (a : Duo) :=
  traceT0 A B a.1 a.2 + (P.m:ℂ)^2 * traceT2 a.1 a.2

theorem mass_min (hp : Regulated P) (f : Fin 3) : P.m ≤ P.mass f := by
  fin_cases f
  · exact le_rfl
  · exact hp.h₁.le
  · exact hp.h₂.le

def Safe (P : Params) (ε : ℝ) (k : CVec) := ∀ f, denC (P.mass f) ε k ≠ 0

theorem den_change (P : Params) (ε : ℝ) (k : CVec) (f : Fin 3) :
    denC P.m ε k + diff P f = denC (P.mass f) ε k := by
  unfold diff denC
  ring

theorem sum_diff (h : Regulated P) : (∑ f, (P.loopCoeff f : ℂ) * diff P f) = 0 := by
  have h₁ : (∑ f, (P.loopCoeff f : ℂ)) = 0 := by exact_mod_cast sum_loopCoeff h.ha
  have h₂ : (∑ f, (P.loopCoeff f : ℂ) * (P.mass f:ℂ)^2) = 0 := by
    exact_mod_cast sum_loopCoeff_mul_mass_sq h.hb
  simp only [diff,mul_sub,Finset.sum_sub_distrib,h₂]
  rw [← Finset.sum_mul,h₁,zero_mul,sub_zero]

variable {A B : CVec}
def rem (P : Params) (ε : ℝ) (A B : CVec) (a : Duo) (f : Fin 3) :=
  pvR (numerator P A B a) (traceT2 a.1 a.2) (diff P f)
    (denC P.m ε A)⁻¹ (denC P.m ε B)⁻¹ (denC (P.mass f) ε A)⁻¹ (denC (P.mass f) ε B)⁻¹

theorem remove (hA : Safe P ε A) (hB : Safe P ε B) (a : Duo) (f : Fin 3) :
    Matrix.trace (epC (P.mass f) ε A * QED.Dirac.gamma a.1 * epC (P.mass f) ε B * QED.Dirac.gamma a.2) =
    numerator P A B a * ((denC P.m ε A)⁻¹ * (denC P.m ε B)⁻¹) +
      diff P f * (traceT2 a.1 a.2 * ((denC P.m ε A)⁻¹ * (denC P.m ε B)⁻¹) -
        numerator P A B a * ((denC P.m ε A)⁻¹^2 * (denC P.m ε B)⁻¹ +
          (denC P.m ε A)⁻¹ * (denC P.m ε B)⁻¹^2)) +
      (diff P f)^2 * rem P ε A B a f := by
  have hh := pv_identity (numerator P A B a) (traceT2 a.1 a.2) (denC P.m ε A) (denC P.m ε B)
    (diff P f) (hA 0) (hB 0) (by rw [den_change]; exact hA f) (by rw [den_change]; exact hB f)
  have he : numerator P A B a + diff P f * traceT2 a.1 a.2 =
      traceT0 A B a.1 a.2 + (P.mass f:ℂ)^2 * traceT2 a.1 a.2 := by
    unfold numerator diff
    ring
  rw [he,den_change,den_change] at hh
  rw [trace_epC_eq]
  exact hh

theorem cancellation (hp : Regulated P) (k q : CVec) (hA : Safe P ε (q+k))
    (hB : Safe P ε q) (a : Duo) :
    vpC {P with ε} k q a.1 a.2 =
      vpConst P * ∑ f, (P.loopCoeff f:ℂ) * (diff P f)^2 * rem P ε (q+k) q a f := by
  change vpConst P * (∑ f, (P.loopCoeff f:ℂ) * Matrix.trace
    (epC (P.mass f) ε (q+k) * QED.Dirac.gamma a.1 * epC (P.mass f) ε q * QED.Dirac.gamma a.2)) = _
  have h₁ : (∑ f, (P.loopCoeff f : ℂ)) = 0 := by exact_mod_cast sum_loopCoeff hp.ha
  simp only [remove hA hB a,mul_add,Finset.sum_add_distrib]
  have hi (u : ℂ) : ∑ f, (P.loopCoeff f:ℂ) * (diff P f * u) = 0 := by
    simp only [← mul_assoc,← Finset.sum_mul,sum_diff hp,zero_mul]
  rw [hi,← Finset.sum_mul,h₁,zero_mul]
  simp only [mul_zero,zero_add,mul_assoc]
end
end QED.ChainPilot.Marked.Coil.Tube
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SecondVPAllowed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniformly labeled formulas for all nine entries of the two-loop polarization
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
open QED.PowerCounting.Frame (Continues prescriptionAt axis_entire axis_inv)
open QED.ChainProof.SetALinkV
open QED.ChainProof.SetCLink
variable {k' l : Mom} {e : ℝ}

def leg (P : Params) (D : Ct) (a : Duo) : (A : Piece) → Clegs A.d
  | .tree g _ => contactC P D g a
  | .bubble => fun k q => gaugeC P P.e * oneC P a.swap none false k q
  | .G0 | .G1 => fun k q => currentC P D * oneC P a.swap none false k q
  | .F0 => fun k q => fermionC P * oneC P a.swap (kineticC P D) false k q
  | .F1 => fun k q => fermionC P * oneC P a (kineticC P D) true k q
  | .VA => fun k q => exchangeC P * Diagram.a.doubleC P a k q
  | .VB => fun k q => exchangeC P * Diagram.b.doubleC P a k q
  | .VC => fun k q => exchangeC P * Diagram.c.doubleC P a k q

theorem unrotated (hd : QED.PowerCounting.Uniform (flavors P) D 2) (a : Duo) (A : Piece) :
    realLeg P D A a = Mixed.realPart (leg P D a A) := by
  cases A with
  | tree g j => exact contact_real P D g j a
  | bubble => exact real_bubble P D a
  | G0 => exact actual_G0 hd a
  | G1 => exact actual_G1 hd a
  | F0 => exact actual_F0 hd a
  | F1 => exact actual_F1 hd a
  | VA => exact real_VA P D a
  | VB => exact real_VB P D a
  | VC => exact real_VC P D a

def entry (P : Params) (D : Ct) (A : Piece) (a : Duo) (e : ℝ) (k : Mom) (x : E A.d) :=
  I * leg {P with ε:=e} D a A k (zero A.d x)

theorem major (h : Range P ε k) (D : Ct) (a : Duo) (A : Piece) (w : Y → E A.d) :
    Resolved w (fun j => entry P D A a (ε j) (k j) (w j)) := by
  apply Resolved.mul
  cases A with
  | bubble => exact (single h w a.swap none false).mul (gaugeC P P.e)
  | G0 | G1 => exact (single h w a.swap none false).mul (currentC P D)
  | F0 => exact (single h w a.swap (kineticC P D) false).mul (fermionC P)
  | F1 => exact (single h w a (kineticC P D) true).mul (fermionC P)
  | VA => exact (double h w .a a).mul (exchangeC P)
  | VB => exact (double h w .b a).mul (exchangeC P)
  | VC => exact (double h w .c a).mul (exchangeC P)
  | tree g i =>
    obtain ⟨z,u,V,_,hz,hv,hk⟩ := h.plane
    have hc : Continuous (fun b => contactC P D g a (mk b u) Fin.elim0) := by
      have hh (i : Id) : Continuous (fun b => mk b u i) :=
        (continuous_apply i).comp (mk_diff u).continuous
      unfold contactC dotC
      fun_prop
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) V).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨fun _ => C,?_,fun j => ?_⟩
    · change Integrable (fun _ : E 0 => C)
      rw [volume_pi,Measure.pi_of_empty (x:=Fin.elim0)]
      exact integrable_const _
    · change ‖contactC P D g a (k j) Fin.elim0‖ ≤ C
      rw [hk]
      exact hC (z j) (by simpa using hv j)
end
end QED.ChainPilot.Marked.Coil.Tube.Second
end

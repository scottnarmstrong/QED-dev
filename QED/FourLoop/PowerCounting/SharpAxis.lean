/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.SharpNetwork
public import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuing the conjugate through the reflected complex parameter
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.RealForm
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {g : Grading κ} {po pi : Fin nf → Vec} {q : Fin na → Vec}
open Plane
open QED.GradedProof.SE2Real
open scoped ComplexConjugate

def turn (f : ℂ → ℂ) (z : ℂ) := conj (f (-conj z))

theorem entire_turn {f : ℂ → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ (turn f) := by
  intro x
  have hh : Differentiable ℂ (fun z => f (-z)) := h.comp differentiable_id.neg
  simpa only [starRingEnd_self_apply] using! (hh (conj x)).conj_conj

theorem reflected {f : ℝ → ℂ} {x : ℂ} (h : Continues f x) :
    Continues (fun t => conj (f (-t))) (conj x) := by
  obtain ⟨u,v,hu,hv,he,hx,hn⟩ := h
  refine ⟨_,_,entire_turn hu,entire_turn hv,fun t => ⟨?_,?_⟩,?_,?_⟩
  · simp only [turn,conj_ofReal,← ofReal_neg,(he _).1,map_mul]
  · simpa only [turn,conj_ofReal,← ofReal_neg,map_ne_zero] using (he (-t)).2
  · simp only [turn,conj_I,neg_neg,hx,map_mul]
  · simpa only [turn,conj_I,neg_neg,map_ne_zero] using hn

def bar (w : Line C → CVec) := fun i j => conj (w i j)

theorem bar_slice (w : Line C → CVec) (t : ℝ) : sliced (bar w) (-t) = sliced w t := by
  funext i j
  simp [sliced,bar,Frame.axis]

theorem den_bar (m : ℝ) (u : CVec) :
    denC m 0 (fun j => conj (u j)) = conj (denC m 0 u) := by
  simp [denC,dotC]

theorem bar_safe {F : Type} {Φ : Lepton.Flavors F} {w : Line C → CVec} (h : Safe P Φ w) :
    Safe P Φ (bar w) := by
  intro i m hm
  rw [show bar w i = fun j => conj (w i j) from rfl,den_bar]
  exact (map_ne_zero _).mpr (h i m hm)

variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (pIn : Fin nf → Vec) (qIn : Fin na → Vec) (w : Line C → CVec)

theorem complex (hc : External C) (hs : Shared Φ D g C) (hw : Safe P Φ w) (e : Pins nf na) :
    (-1:ℂ)^(n C+1) * amplitude P Φ D g pIn qIn w e =
      ∑ b, mirror e b * conj (amplitude P Φ D g pIn qIn (bar w) b) := by
  refine ((Continues.const _).mul
    (axis_amplitude P Φ D g pIn qIn w (d:=-1) (by norm_num) hs hw e)).unique
      (Continues.sum _ fun b _ => (Continues.const _).mul
        (reflected (axis_amplitude P Φ D g pIn qIn (bar w) one_ne_zero hs (bar_safe hw) b))) ?_
  intro t
  simp only [bar_slice,prescriptionAt,neg_sq,one_mul,neg_one_mul]
  exact real {P with ε := 1+t^2} Φ D g pIn qIn (sliced w t) hc e

end
end QED.PowerCounting.RealForm
end

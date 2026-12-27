/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardSpine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Factor the paired contractions out of the six diagram integrands
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Photon.Distinct
open QED.ChainProof.SetECtLine (lineProd)
variable {u : ℝ}

abbrev Tensor := Id → Id → ℂ

def link (F G : Tensor) (q : Quad) := F q.1 q.2.1 * G q.2.2.1 q.2.2.2

def series (m : ℝ) (p' p : Vec) (k l : CVec) (F G : Tensor) (μ : Id) :=
  ∑ q : Quad, link F G q • ordered m p' p k l
    (gamma q.1) (gamma q.2.1) (gamma q.2.2.1) (gamma q.2.2.2) (gamma μ)

def currentFactor (P : Params) :=
  QED.ChainPilot.Mixed.norm 2 * vertexFactor P * (1/I * Photon.alpha P)^2

def body (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (T U : ℝ) (x : E 2) (i : Fin 6) :=
  let C := bare (id₀ i)
  Photon.Distinct.first C P D p' p t 0 (mainLine P 2 x) * twin P C (T,U) x

theorem term (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (T U : ℝ)
    (x : E 2) (i : Fin 6) :
    let w := mainLine P 2 x
    body P D p' p t T U x i =
      currentFactor P * (radial P T (w 0) * radial P U (w 1)) *
        ∑ q : Quad, link (transverse (w 0)) (transverse (w 1)) q *
          spine P p' p w q t.2.2 i t.1 t.2.1 := by
  intro w
  obtain ⟨hj,hk,_⟩ := diagram_data i
  rw [body,Photon.Distinct.first,twin,hj,hk,← (arrange i).sum_comp,Finset.mul_sum,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  obtain ⟨ha,hb,hc,hd⟩ := pair_at i q
  simp only [spine_entry,ha,hb,hc,hd,singly,currentFactor,link,radial,w,Uniform.fraction]
  ring

theorem six_eq (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (T U : ℝ) (x : E 2) :
    let w := mainLine P 2 x
    ∑ i, body P D p' p t T U x i =
      currentFactor P * (radial P T (w 0) * radial P U (w 1)) *
        series P.m p' p (w 0) (w 1) (transverse (w 0)) (transverse (w 1)) t.2.2 t.1 t.2.1 := by
  intro w
  simp only [term,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [series,← spine_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  rfl
end
end QED.ChainPilot.Twin.Ward
end

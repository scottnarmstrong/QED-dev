/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardPath
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The six routed spin products, with all constants retained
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

def spine (P : Params) (p' p : Vec) (w : CLoops 2) (q : Quad) (μ : Id) (i : Fin 6) :=
  lineProd 4 (colors (gamma q.1) (gamma q.2.1) (gamma q.2.2.1) (gamma q.2.2.2) (gamma μ) i)
    (route (S P.m (cv p + w 0)) (S P.m (cv p' + w 0))
      (S P.m (cv p + w 1)) (S P.m (cv p' + w 1))
      (S P.m (cv p + w 1 + w 0)) (S P.m (cv p' + w 1 + w 0)) i)

def vertexFactor (P : Params) := (I * P.e)^5 * (1/I)^4

theorem spine_entry (P : Params) (D : Ct) (p' p : Vec) (w : CLoops 2) (q : Quad)
    (t : Ends) (i : Fin 6) :
    (bare (id₀ i)).spin P D p' p t 0 w (arrange i q) =
      vertexFactor P * spine P p' p w q t.2.2 i t.1 t.2.1 := by
  have hf (v : CVec) : (Matrix.of fun a b => (1/I) * epC P.m 0 v a b) =
      ((1/I)*(1:ℂ)) • S P.m v := by rw [mul_one]; rfl
  simp only [Plate.spin,Function.comp_apply,Unity.node_gauge,hf]
  rw [Unity.factors _ _ _ _ _ (fun _ => 1),Finset.prod_const_one,mul_one,
      colors_eq,travels]
  rfl

def ordered (m : ℝ) (p' p : Vec) (k l : CVec) (x X y Y g : Mat) :=
  six x X y Y g (S m (cv p+k)) (S m (cv p'+k)) (S m (cv p+l)) (S m (cv p'+l))
    (S m (cv p+l+k)) (S m (cv p'+l+k))

theorem summed (x X y Y g a A b B c C : Mat) :
    (∑ i, lineProd 4 (colors x X y Y g i) (route a A b B c C i)) =
      six x X y Y g a A b B c C := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change Y*B*X*C*y*A*g*a*x + (X*A*Y*C*y*A*g*a*x +
    (Y*B*X*C*g*c*y*a*x + (X*A*Y*C*g*c*y*a*x +
    (Y*B*g*b*X*c*y*a*x + X*A*g*a*Y*c*y*a*x)))) = _
  unfold six three
  abel

theorem spine_sum (P : Params) (p' p : Vec) (w : CLoops 2) (q : Quad) (μ : Id) :
    (∑ i, spine P p' p w q μ i) = ordered P.m p' p (w 0) (w 1)
      (gamma q.1) (gamma q.2.1) (gamma q.2.2.1) (gamma q.2.2.2) (gamma μ) :=
  summed ..
end
end QED.ChainPilot.Twin.Ward
end

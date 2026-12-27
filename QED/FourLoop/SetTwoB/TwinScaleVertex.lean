/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinScaleProject
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transfer the one-loop Pauli normalization to the surviving metric vertex
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Link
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

open Tube (turn strip)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

def simple (P : Params) (T u : ℝ) :=
  single P T (curveMomentum P.m u) (restMomentum P.m)

theorem scaled_vertex (hp : Regulated P) (ht : 4 ≤ T) (hb : band P p' p)
    (h : Axial.External P.m p' p) :
    pauliNum P.m p' p (bridge P T p' p) =
      zeta * coupling P * single P T p' p := by
  have hm := Gives.project (F:=fun x : E 1 => fun μ => zeta • value P T p' p (x 0) μ)
    (average hp ht hb) P.m p' p
  rw [← hm.2]
  simp only [pauliNum_smul,project hp hb h]
  erw [integral_const_mul,integral_const_mul,
    (volume_preserving_funUnique (Fin 1) Vec).integral_comp' (Axial.vertex P T p' p)]
  rw [Axial.single,mul_assoc]

theorem vertex_near (hp : Regulated P) (ht : 4 ≤ T) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ),
      pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
        (bridge P T (curveMomentum P.m u) (restMomentum P.m)) =
      zeta * coupling P * simple P T u := by
  filter_upwards [external_near hp] with u h
  exact scaled_vertex hp ht h.1 h.2

theorem vertex_limit (hp : Regulated P) (ht : 4 ≤ T) :
    Tendsto (fun u => zeta * coupling P * evenQuot (simple P T) u) (𝓝[≠] 0)
      (𝓝 (Unity.divisor P * Local.cg P T)) := by
  have hh := limit hp ht
  unfold PiecePauli at hh
  refine hh.congr' ?_
  have h := vertex_near hp ht
  filter_upwards [h,Axial.reverse.eventually h] with u ha hb
  rw [evenQuot,ha,hb,evenQuot]
  ring
end
end QED.ChainPilot.Twin.Ward.Link
end

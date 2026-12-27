/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostControl
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounds for a full power of momentum squared on a metric photon
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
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
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

open Single (Test Acts Converges bridge sampled sampled_mem probe cost away_ne)
open Ports.Uniform (Cover)

theorem bigger (D : Ct) (t : Ends) (hc : Drive.Sound C) (hp : Regulated P) :
    Drive.Controlled P (fun p' p ε w =>
      first C P D p' p t ε w * bridge P (dotC (w C.j) (w C.j))) := by
  have ha : Factor.Valid P (unitFactor P C.j) :=
    ⟨one_pos,by simp [unitFactor],fun _ => photon_at hp _ _ _ (photon_bounds hp).1,le_rfl,
      Growth.const 1⟩
  have h : Growth 2 (fun k => bridge P (dotC k k)) :=
    ((Growth.const _).up (by decide : 0 ≤ 2)).add Growth.square
  refine (controlled D t hc hp h ha).congr hp fun p' p ε w _ => ?_
  simp [Factor.eval,unitFactor,dProdC]

def amplified (C : Plate n r s) (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (x : E (s+1)) :=
  first C P D p' p t 0 (mainLine P (s+1) x) * bridge P (sampled P C.j x)

theorem split (hp : Regulated P) (C : Plate n r s) (D : Ct) (p' p : Vec) (t : Ends) (f : ℂ → ℂ) :
    test C P D p' p t f = fun x => amplified C P D p' p t x * probe P C.j f x := by
  funext x
  have hv := away_ne hp (sampled_mem hp C.j x)
  simp only [amplified,probe,test,Single.weight,mul_assoc,mul_div_cancel₀ _ hv]
  rfl

theorem integrable (hp : Regulated P) (hc : Drive.Sound C) (D : Ct) (t : Ends)
    (hb : band P p' p) : Integrable (amplified C P D p' p t) :=
  ((bigger D t hc hp).scale hb).integrable (ε:=0) le_rfl

theorem host (hp : Regulated P) (hc : Drive.Sound C) (D : Ct) (t : Ends) (B : ℝ) :
    Cover (Test P B) (fun u f => value C P D (curveMomentum P.m u) (restMomentum P.m) t f) := by
  have h := (bigger D t hc hp).vary (Unity.at_curve P.m) (Unity.at_rest P.m)
    (by rw [curveMomentum_zero]; exact Unity.rest_band hp)
  have hi := Uniform.integrate (A:=Test P B) (ψ:=probe P C.j) h (fun _ ht => ht.probe_ok hp C.j)
  refine (hi.scalar (zeta^(s+1))).congr ?_
  intro v f _
  rw [value,split hp]
  rfl
end
end QED.ChainPilot.Twin.Ward.Host
end

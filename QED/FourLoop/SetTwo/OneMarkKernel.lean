/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Apply a uniformly bounded family of polarization tests under the contour integral
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}

def sampled (P : Params) (j : Fin L) (x : E L) :=
  dotC (mainLine P L x j) (mainLine P L x j)

theorem sampled_mem (hp : Regulated P) (j : Fin L) (x : E L) : sampled P j x ∈ zone P := by
  obtain ⟨z,u,hz,hu⟩ := Tube.Second.photon_strip hp (x j)
  change dotC (Tube.turn (-delta P) (x j)) (Tube.turn (-delta P) (x j)) ∈ _
  rw [hu]
  exact inside (Tube.Second.threshold_pos hp) hz u

theorem cont_sampled (P : Params) (j : Fin L) : Continuous (sampled P j) :=
  differentiable_dotC.continuous.comp ((Tube.turn_cont _).comp (continuous_apply j))

def probe (P : Params) (j : Fin L) (f : ℂ → ℂ) (x : E L) :=
  f (sampled P j x) / Photon.alpha P / bridge P (sampled P j x)

theorem Test.probe_ok (h : Test P B f) (hp : Regulated P) (j : Fin L) :
    Continuous (probe P j f) ∧ ∀ x, ‖probe P j f x‖ ≤ cost P B := by
  have ha : Continuous (fun x => f (sampled P j x)) :=
    h.cont.comp_continuous (cont_sampled P j) (sampled_mem hp j)
  exact ⟨(ha.div_const _).div (continuous_const.add (cont_sampled P j))
      (fun x => away_ne hp (sampled_mem hp j x)),fun x => h.estimate hp (sampled_mem hp j x)⟩

def amplified (C : Plate n r s) (P : Params) (D : Ct) (p' p : Vec) (t : Ends) (x : E (s+1)) :=
  C.first P D p' p t 0 (mainLine P (s+1) x) * bridge P (sampled P C.j x)

theorem split (hp : Regulated P) (C : Plate n r s) (D : Ct) (p' p : Vec) (t : Ends) (f : ℂ → ℂ) :
    test C P D p' p t f = fun x => amplified C P D p' p t x * probe P C.j f x := by
  funext x
  have hv := away_ne hp (sampled_mem hp C.j x)
  simp only [amplified,probe,test,weight,mul_assoc,mul_div_cancel₀ _ hv]
  rfl

theorem integrable (hp : Regulated P) (hc : Drive.Sound C) (D : Ct) (t : Ends)
    (hb : band P p' p) : Integrable (amplified C P D p' p t) :=
  ((controlled D t hc hp).scale hb).integrable (ε:=0) le_rfl

theorem host (hp : Regulated P) (hc : Drive.Sound C) (D : Ct) (t : Ends) (B : ℝ) :
    Cover (Test P B) (fun u f => value C P D (curveMomentum P.m u) (restMomentum P.m) t f) := by
  have h := (controlled D t hc hp).vary (Unity.at_curve P.m) (Unity.at_rest P.m)
    (by rw [curveMomentum_zero]; exact Unity.rest_band hp)
  have hi := Uniform.integrate (A:=Test P B) (ψ:=probe P C.j) h (fun _ ht => ht.probe_ok hp C.j)
  refine (hi.scalar (zeta^(s+1))).congr ?_
  intro v f _
  rw [value,split hp]
  rfl
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end

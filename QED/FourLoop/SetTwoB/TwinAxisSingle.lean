/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisCollapse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact surviving factor from one marked longitudinal photon
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Axial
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

variable {f g : Vec → ℂ} {n a : ℤ} {i j : Id}

def tail (P : Params) (T : ℝ) := ∫ x, radial P T (shifted P x)

def vertex (P : Params) (U : ℝ) (p' p : Vec) (x : Vec) :=
  metric P U (shifted P x) * pauliNum P.m p' p (remaining P.m p' p (shifted P x))

def single (P : Params) (U : ℝ) (p' p : Vec) := ∫ x, vertex P U p' p x

theorem vertex_int (hp : Regulated P) (hu : 4 ≤ U) (hb : band P p' p) :
    Integrable (vertex P U p' p) := by
  let F (x : Vec) (μ : Id) := metric P U (shifted P x) •
    remaining P.m p' p (shifted P x) μ
  have h (μ : Id) : ∃ M, Gives (fun x => F x μ) M := by
    have hl := Cost.electron hp hb.2
    have hr := Cost.electron hp hb.1
    exact (((hl.right (gamma μ)).mul hr).contracted.smul (metric_weight hp hu).size).gives
      (by decide)
  choose M hM using h
  have hi := (Gives.project (F:=F) hM P.m p' p).1
  unfold vertex
  simpa only [F,pauliNum_smul] using hi

theorem zero_skew (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p) :
    Average (fun x => pauliNum P.m p' p (scaled P T U (skew P.m p' p) x)) 0 := by
  have h := Gives.project (F:=scaled P T U (skew P.m p' p)) (M:=fun _ => 0)
    (skew_zero hp ht hu hb) P.m p' p
  have hz : pauliNum P.m p' p (fun _ => 0) = 0 := by simp [pauliNum_eq_sum_idx]
  rw [hz] at h
  exact h

theorem mixed_mean (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p)
    (h : External P.m p' p) :
    Average (mixed P T U p' p) (tail P T * single P U p' p) := by
  have ht' : Average (fun x => radial P T (shifted P x)) (tail P T) :=
    ⟨(weight hp ht).size.int (by decide),rfl⟩
  have hu' : Average (vertex P U p' p) (single P U p' p) := ⟨vertex_int hp hu hb,rfl⟩
  have he := ((ht'.prod hu').add (tip_zero hp ht hu hb h)).add (zero_skew hp ht hu hb)
  rw [add_zero,add_zero] at he
  refine he.eq ?_
  intro x
  let k := mainLine P 2 x 0
  let l := mainLine P 2 x 1
  change radial P T k * radial P U l *
    pauliNum P.m p' p (fun μ => dotC l l • joined P.m p' p k l μ) = _
  rw [pauliNum_smul,pointwise h (shift_clear hp hb.1 x) (shift_clear hp hb.2 x),
    projected,projected]
  change _ = radial P T k * (metric P U l * pauliNum P.m p' p (remaining P.m p' p l)) + _ + _
  simp only [metric,k,l]
  ring
end
end QED.ChainPilot.Twin.Ward.Axial
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisSingle
public import QED.FourLoop.SetTwoB.TwinWardReduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separate the two-metric vertex from the two mixed terms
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

def pair (m : ℝ) (p' p : Vec) (k l : CVec) :=
  coupled m p' p k l Ports.eta Ports.eta

theorem metric_pair (m : ℝ) (p' p : Vec) (k l : CVec) :
    coupled m p' p k l (pureG k) (pureG l) =
      fun μ => (dotC k k * dotC l l) • pair m p' p k l μ := by
  funext μ
  simp only [pair,coupled,Finset.smul_sum,smul_smul,link,pureG]
  exact Finset.sum_congr rfl fun q _ => by rw [mul_mul_mul_comm]

theorem pauli_sub (m : ℝ) (p' p : Vec) (V W : Id → Mat) :
    pauliNum m p' p (fun μ => V μ - W μ) =
      pauliNum m p' p V - pauliNum m p' p W := by
  simp only [pauliNum_eq_sum_idx,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

def twice (P : Params) (T U : ℝ) (p' p : Vec) (x : E 2) :=
  let k := mainLine P 2 x 0
  let l := mainLine P 2 x 1
  metric P T k * metric P U l * pauliNum P.m p' p (pair P.m p' p k l)

theorem subtract (P : Params) (T U : ℝ) (p' p : Vec) (x : E 2) :
    fewer P T U p' p x = constant P * twice P T U p' p x -
      (constant P) * mixed P T U p' p x - constant P * mixed P U T p' p (perm x) := by
  dsimp only [fewer,twice,mixed]
  rw [(perm_at P x).1,(perm_at P x).2]
  unfold keep
  rw [pauli_sub,pauli_sub,metric_pair,pauliNum_smul]
  unfold metric
  ring

theorem swap_mean (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p)
    (h : External P.m p' p) :
    Average (fun x => mixed P U T p' p (perm x)) (tail P U * single P T p' p) := by
  have he := mixed_mean hp hu ht hb h
  exact ⟨perm_measure.integrable_comp_of_integrable he.1,
    (perm_measure.integral_comp' _).trans he.2⟩

def metricAt (P : Params) (T U : ℝ) (p' p : Vec) :=
  ∫ x, constant P * twice P T U p' p x

def after (P : Params) (T U : ℝ) (p' p : Vec) :=
  metricAt P T U p' p - constant P * (tail P T * single P U p' p)
    - constant P * (tail P U * single P T p' p)

theorem same (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p)
    (h : External P.m p' p) :
    Integrable (fun x => constant P * twice P T U p' p x) ∧
    (∫ x, fewer P T U p' p x) = after P T U p' p := by
  have hd := double_zero hp ht hu hb h.right h.left h.transfer
  have hi := (Ward.integral hp ht hu hb hd Campaign.Source.Reduction.off).1
  have ha := (mixed_mean hp ht hu hb h).left (constant P)
  have hh := (swap_mean hp ht hu hb h).left (constant P)
  have he : (fun x => constant P * twice P T U p' p x) = fun x => fewer P T U p' p x +
      (constant P) * mixed P U T p' p (perm x) + constant P * mixed P T U p' p x := by
    funext x
    rw [subtract]
    ring
  rw [he]
  refine ⟨(hi.add hh.1).add ha.1,?_⟩
  erw [after,metricAt,he,integral_add (hi.add hh.1) ha.1,integral_add hi hh.1,hh.2,ha.2]
  ring
end
end QED.ChainPilot.Twin.Ward.Axial
end

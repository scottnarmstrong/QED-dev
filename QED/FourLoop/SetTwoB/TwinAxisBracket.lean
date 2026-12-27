/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisCost
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A free first moment between two shifted electron chains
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

theorem zero_sum {α : Type*} [MeasureSpace α] {ι : Type*} [Fintype ι]
    {F : ι → α → ℂ} (h : ∀ i, Average (F i) 0) :
    Average (fun x => ∑ i, F i x) 0 := by
  simpa only [Finset.sum_const_zero] using Average.sum (z:=fun _ => 0) h

variable {L R : Vec → Mat}
theorem bracket (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U)
    (hl : Cost n L) (hr : Cost a R) (hn : n+a ≤ 1) :
    Gives (fun x : E 2 => (radial P T (shifted P (x 0)) * metric P U (shifted P (x 1))) •
      (L (x 1) * slashC (shifted P (x 0)) * R (x 1))) 0 := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,Finset.mul_sum,
    Finset.sum_mul]
  apply zero_sum
  intro b
  apply zero_sum
  intro c
  let g (x : Vec) := metric P U (shifted P x) * (L x i c * R x b j)
  have hi : Integrable g :=
    ((metric_weight hp hu).size.mul ((hl i c).mul (hr b j))).int (by omega)
  have ha : Average (first P T c b) 0 := first_zero hp ht c b
  have hb : Average g (∫ x, g x) := ⟨hi,rfl⟩
  have h := ha.prod hb
  rw [zero_mul] at h
  exact h.eq fun x => by dsimp [first,g];ring

def skew (m : ℝ) (p' p : Vec) (k l : CVec) (μ : Id) :=
  let B := S m (cv p' + l)
  let b := S m (cv p + l)
  wrap (B * slashC k * (B * gamma μ * b)) + wrap (B * gamma μ * b * slashC k * b)

theorem skew_zero (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p)
    (μ : Id) : Gives (fun x => scaled P T U (skew P.m p' p) x μ) 0 := by
  have ha := Cost.electron hp hb.1
  have hc := Cost.electron hp hb.2
  have he := (hc.right (gamma μ)).mul ha
  have h := (bracket hp ht hu hc he (by decide)).wrap.add
    (bracket hp ht hu he ha (by decide)).wrap
  have hz : wrap 0 = 0 := by simp [wrap]
  rw [hz,add_zero] at h
  refine h.eq fun x => ?_
  simp only [scaled,skew,wrap_scale,smul_add]
  rfl
end
end QED.ChainPilot.Twin.Ward.Axial
end

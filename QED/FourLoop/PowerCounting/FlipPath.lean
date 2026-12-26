/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.CutFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A constant light-front component and two spin representatives
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.SpinFlip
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
open Matrix QED.Dirac QED.OneLoop
open QED.ChainProof
open QED.TwoLoop.PauliZero (restMomentum)
variable {m t e : ℝ} {V : OrderNine.Vertex} {F : ℂ × ℂ}

def outgoing (m t : ℝ) : Vec := ![m*(1+t^2/2),m*t,0,m*(t^2/2)]
def incoming (m t : ℝ) : Vec := outgoing m (-t)
def outSpin (t : ℝ) : Fin 4 → ℂ := ![1,0,1,-t]
def inSpin (t : ℝ) : Fin 4 → ℂ := ![0,1,-t,1]
def otherSpin (t : ℝ) : Fin 4 → ℂ := ![1,t,1,0]

theorem rest_out (m : ℝ) : outgoing m 0 = restMomentum m := by
  simp [outgoing,restMomentum]

theorem rest_in (m : ℝ) : incoming m 0 = restMomentum m := by
  simp [incoming,rest_out]

theorem outgoing_dot (m t : ℝ) : dot (outgoing m t) (outgoing m t) = -m^2 := by
  simp [outgoing,dot_eq]
  ring

theorem transfer (m t : ℝ) :
    outgoing m t - incoming m t = ![0,2*m*t,0,0] := by
  funext i
  fin_cases i <;> simp [outgoing,incoming]
  ring

theorem square (m t : ℝ) :
    dot (outgoing m t - incoming m t) (outgoing m t - incoming m t) = 4*m^2*t^2 := by
  rw [transfer]
  simp [dot_eq]
  ring

theorem positive (hm : 0 < m) (t : ℝ) : 0 < outgoing m t 0 := by
  change 0 < m*(1+t^2/2)
  positivity

theorem pair (hm : 0 < m) (ht : t ≠ 0) :
    QED.ChainProof.IsPairQ m (outgoing m t) (incoming m t) :=
  ⟨outgoing_dot _ _,outgoing_dot _ _,positive hm _,positive hm _,by rw [square]; positivity⟩

theorem out_row (m t : ℝ) :
    outSpin t ᵥ* slash (outgoing m t) = -((m:ℂ) • outSpin t) := by
  funext i
  fin_cases i <;> simp [outSpin,outgoing,vecMul,dotProduct,slash,Fin.sum_univ_four,gamma,
    Minkowski.lower,Minkowski.metric] <;> ring

theorem in_column (m t : ℝ) :
    slash (incoming m t) *ᵥ inSpin t = -((m:ℂ) • inSpin t) := by
  funext i
  fin_cases i <;> simp [inSpin,incoming,outgoing,mulVec,dotProduct,slash,Fin.sum_univ_four,
    gamma,Minkowski.lower,Minkowski.metric] <;> ring

theorem other_column (m t : ℝ) :
    slash (incoming m t) *ᵥ otherSpin t = -((m:ℂ) • otherSpin t) := by
  funext i
  fin_cases i <;> simp [otherSpin,incoming,outgoing,mulVec,dotProduct,slash,Fin.sum_univ_four,
    gamma,Minkowski.lower,Minkowski.metric] <;> ring

end
end QED.PowerCounting.SpinFlip
end

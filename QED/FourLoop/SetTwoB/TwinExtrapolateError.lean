/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolateBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cancelling both Taylor coefficients with three positive steps
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Nodes.Taylor
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Share (one)
open Difference (Range)
variable {h : ℝ}

variable {f g : ℝ → ℝ} {d k u v w ε : ℝ}

def extrap (h : ℝ) (f : ℝ → ℝ) := (8*f h - 6*f (2*h) + f (4*h))/3

theorem cancel (u v w h : ℝ) :
    8*poly u v w h - 6*poly u v w (2*h) + poly u v w (4*h) = 3*u := by
  unfold poly
  ring

theorem Expansion.error (hf : Expansion C f) (hh : 0 ≤ h) :
    |extrap h f - f 0| ≤ 40*C*h^3 := by
  obtain ⟨v,w,_,_,he⟩ := hf.data
  let E := fun h => f h - poly (f 0) v w h
  have hE : extrap h f - f 0 = (8*E h - 6*E (2*h) + E (4*h))/3 := by
    have hc := cancel (f 0) v w h
    dsimp only [E,extrap]
    linarith
  rw [hE,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3),div_le_iff₀ (by norm_num)]
  refine (abs_add_le ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (by norm_num : (0:ℝ) < 6)]
  dsimp only [E]
  linarith [he h hh,he (2*h) (by positivity),he (4*h) (by positivity)]
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolateProduct
public import QED.FourLoop.SetTwoB.TwinExtrapolateRadial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The same extrapolation controls the logarithmic radial derivative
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

def derivative (A B T s h : ℝ) :=
  let F := product A B T h s
  2*F - s*(F*pole A 1 h s) - s*(F*pole B 1 h s) -
    s*(F*pole A 2 h s) - s*(F*pole B 2 h s) - s*(F*pole T (rate B T) h s)

theorem derivative_eq (r : Range A B) (ht : 4 ≤ T) (hh : 0 ≤ h) (hs : 0 < s) :
    s * deriv (product A B T h) s = derivative A B T s h :=
  (radial r ht hh hs).1

theorem derivative_expansion (r : Range A B) (ht : 4 ≤ T) (hs : 0 < s) :
    Expansion (202*(five * product A B T 0 s)) (derivative A B T s) := by
  have hk : (1:ℝ) ∈ Icc (0:ℝ) 3 := ⟨by norm_num,by norm_num⟩
  have hl : (2:ℝ) ∈ Icc (0:ℝ) 3 := ⟨by norm_num,by norm_num⟩
  have hu : 0 < T := by linarith
  have h := expansion r ht hs
  have a := ((h.mul 2).sub (h.extra r.pos hs hk)).sub (h.extra r.upper hs hk)
  have b := ((a.sub (h.extra r.pos hs hl)).sub (h.extra r.upper hs hl)).sub
    (h.extra hu hs (rate_range B T))
  exact b.weaken (by rw [abs_of_pos (show (0:ℝ)<2 by norm_num)];exact le_of_eq (by ring))
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end

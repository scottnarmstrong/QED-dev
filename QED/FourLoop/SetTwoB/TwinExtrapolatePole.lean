/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolateStep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An expansion through any shifted pole, with no small denominator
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

theorem scaled (hx : 0 < x) (hs : 0 < s) (k : ℝ) (f : ℝ → ℝ) :
    (fun h => f h * pole x k h s) =
      fun h => one x s * (f h/(1+(k*x/(s+x))*h)) := by
  funext h
  have he : s+(1+k*h)*x = (s+x)*(1+(k*x/(s+x))*h) := by
    field_simp
    ring
  rw [pole,one,one,he,mul_inv]
  ring

theorem Expansion.step (hf : Expansion C f) (hx : 0 < x) (hs : 0 < s)
    (hk : k ∈ Icc (0:ℝ) 3) :
    Expansion (40*C*one x s) (fun h => f h * pole x k h s) := by
  have hd : k*x/(s+x) ∈ Icc (0:ℝ) 3 := by
    have := hk.1
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith [hk.2])⟩
  rw [scaled hx hs]
  have hz := (hf.divide hd).mul (one x s)
  rw [abs_of_pos (Share.one_pos hx hs.le),mul_comm] at hz
  exact hz

theorem Expansion.extra (hf : Expansion C f) (hx : 0 < x) (hs : 0 < s)
    (hk : k ∈ Icc (0:ℝ) 3) :
    Expansion (40*C) (fun h => s*(f h * pole x k h s)) := by
  refine ((hf.step hx hs hk).mul s).weaken ?_
  rw [abs_of_pos hs,mul_left_comm]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) hf.nn) (Share.one_times hx hs.le)
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end

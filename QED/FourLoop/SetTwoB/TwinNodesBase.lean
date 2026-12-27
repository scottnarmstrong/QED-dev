/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFormsPair
public import QED.FourLoop.SetTwoB.TwinDifferenceDrift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separating five rational poles by relative shifts
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Nodes
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Share (one)
open Difference (Range)
variable {h : ℝ}

def Step (h : ℝ) := h ∈ Ioc (0:ℝ) (1/8)
def End (A B x : ℝ) := x = A ∨ x = B

def left (x h : ℝ) := (1+h)*x
def right (x h : ℝ) := (1+2*h)*x
def rate (B T : ℝ) := if T < B then (0 : ℝ) else 3
def center (B T h : ℝ) := (1+rate B T*h)*T

theorem Step.pos (d : Step h) : 0 < h := d.1

theorem End.bounds (d : Range A B) (e : End A B x) : A ≤ x ∧ x ≤ B := by
  rcases e with rfl|rfl
  · exact ⟨le_rfl,d.gap.le⟩
  exact ⟨d.gap.le,le_rfl⟩

theorem End.pos (d : Range A B) (e : End A B x) : 0 < x :=
  d.pos.trans_le (e.bounds d).1

theorem rate_range (B T : ℝ) : 0 ≤ rate B T ∧ rate B T ≤ 3 := by
  unfold rate
  split <;> norm_num

theorem raised (d : Step h) (hx : 0 < x) :
    x ≤ left x h ∧ left x h ≤ right x h ∧ right x h ≤ 2*x := by
  unfold left right
  exact ⟨by nlinarith [d.pos],by nlinarith [d.pos],by nlinarith [d.2]⟩

theorem center_ge (d : Step h) (ht : 4 ≤ T) (B : ℝ) : T ≤ center B T h := by
  have := d.pos
  have := (rate_range B T).1
  have h0 : 0 < T := by linarith
  rw [center,add_mul,one_mul]
  exact le_add_of_nonneg_right (by positivity)
end
end QED.ChainPilot.Twin.Line.Nodes
end

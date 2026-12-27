/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinNodesBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lower bounds on all three gaps in the divided differences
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

theorem separated (r : Range A B) (d : Step h) (e : End A B x) (f : End A B y) :
    h*x ≤ |right y h - left x h| ∧ h*y ≤ |right y h - left x h| := by
  have ha := r.pos
  have hb := r.upper
  have hr := r.low
  have hk := r.high
  have hp := d.pos
  have hq := d.2
  unfold left right
  rcases e with rfl|rfl <;> rcases f with rfl|rfl
  · constructor <;> apply le_trans _ (le_abs_self _) <;> linarith
  · constructor <;> apply le_trans _ (le_abs_self _) <;> nlinarith
  · constructor <;> apply le_trans _ (neg_le_abs _) <;> nlinarith
  constructor <;> apply le_trans _ (le_abs_self _) <;> linarith

theorem apart (r : Range A B) (d : Step h) (ht : 4 ≤ T) (e : End A B x) :
    h*x ≤ |center B T h - left x h| ∧ h*x ≤ |center B T h - right x h| := by
  have ha := r.pos
  have hb := r.upper
  have hr := r.low
  have hk := r.high
  have hp := d.pos
  have hq := d.2
  rcases e with rfl|rfl
  · have he := center_ge d ht B
    unfold left right
    constructor <;> apply le_trans _ (le_abs_self _) <;> nlinarith
  unfold center rate left right
  split
  · constructor <;> apply le_trans _ (neg_le_abs _) <;> nlinarith
  constructor <;> apply le_trans _ (le_abs_self _) <;> nlinarith

structure Gaps (A B T h x y : ℝ) : Prop where
  range : Range A B
  step : Step h
  heavy : 4 ≤ T
  first : End A B x
  last : End A B y
end
end QED.ChainPilot.Twin.Line.Nodes
end

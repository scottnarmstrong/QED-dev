/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinNodesCost
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Four triple products give a separated approximation with controlled cost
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

def approx (A B T h : ℝ) :=
  (((triple B T h B B).sub (triple B T h A B)).sub (triple B T h B A)).add
    (triple B T h A A)

def raw (A B T h s : ℝ) :=
  (B*one (left B h) s - A*one (left A h) s) *
    (B*one (right B h) s - A*one (right A h) s) * one (center B T h) s

structure Panel (A B T h : ℝ) : Prop where
  range : Range A B
  step : Step h
  heavy : 4 ≤ T

theorem Panel.ll (d : Panel A B T h) : Gaps A B T h A A :=
  ⟨d.range,d.step,d.heavy,.inl rfl,.inl rfl⟩

theorem Panel.lh (d : Panel A B T h) : Gaps A B T h A B :=
  ⟨d.range,d.step,d.heavy,.inl rfl,.inr rfl⟩

theorem Panel.hl (d : Panel A B T h) : Gaps A B T h B A :=
  ⟨d.range,d.step,d.heavy,.inr rfl,.inl rfl⟩

theorem Panel.hh (d : Panel A B T h) : Gaps A B T h B B :=
  ⟨d.range,d.step,d.heavy,.inr rfl,.inr rfl⟩

theorem Panel.valid (d : Panel A B T h) : (approx A B T h).valid :=
  ⟨⟨⟨d.hh.valid,d.lh.valid⟩,d.hl.valid⟩,d.ll.valid⟩

theorem Panel.cost (d : Panel A B T h) : (approx A B T h).cost ≤ 8/h^2 := by
  rw [approx,Form.cost,Form.cost_sub,Form.cost_sub]
  exact (add_le_add (add_le_add (add_le_add d.hh.cost d.lh.cost)
    d.hl.cost) d.ll.cost).trans_eq (by ring)

theorem Panel.line (d : Panel A B T h) (hs : 0 < s) :
    (approx A B T h).line s = raw A B T h s := by
  rw [approx,Form.line,Pi.add_apply,Form.line_sub,Pi.sub_apply,Form.line_sub,Pi.sub_apply,
    d.hh.line hs,d.lh.line hs,d.hl.line hs,d.ll.line hs,raw]
  ring
end
end QED.ChainPilot.Twin.Line.Nodes
end

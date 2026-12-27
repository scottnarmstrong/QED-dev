/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinNodesGaps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite expression for each separated triple product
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

def coeff (x y l r t : ℝ) := x*y/((r-l)*(t-l))

def triple (B T h x y : ℝ) :=
  let l := left x h
  let r := right y h
  let t := center B T h
  ((atom l t).scale (coeff x y l r t)).add
    ((atom r t).scale (coeff y x r l t))

theorem Gaps.nodes (g : Gaps A B T h x y) :
    0 < left x h ∧ 0 < right y h ∧ 0 < center B T h := by
  have hx := g.first.pos g.range
  have hy := g.last.pos g.range
  have d := g.step.pos
  exact ⟨by unfold left; positivity,by unfold right; positivity,
    lt_of_lt_of_le (by linarith [g.heavy]) (center_ge g.step g.heavy _)⟩

theorem Gaps.distinct (g : Gaps A B T h x y) :
    right y h - left x h ≠ 0 ∧ center B T h - left x h ≠ 0 ∧
      center B T h - right y h ≠ 0 := by
  have hx := mul_pos g.step.pos (g.first.pos g.range)
  have hy := mul_pos g.step.pos (g.last.pos g.range)
  exact ⟨abs_pos.mp (hx.trans_le (separated g.range g.step g.first g.last).1),
    abs_pos.mp (hx.trans_le (apart g.range g.step g.heavy g.first).1),
    abs_pos.mp (hy.trans_le (apart g.range g.step g.heavy g.last).2)⟩

theorem Gaps.valid (g : Gaps A B T h x y) : (triple B T h x y).valid :=
  ⟨⟨g.nodes.1,g.nodes.2.2⟩,⟨g.nodes.2.1,g.nodes.2.2⟩⟩

theorem simple {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : 0 < t)
    (he : r-l ≠ 0) (hf : t-l ≠ 0) (hg : t-r ≠ 0) (hs : 0 < s) (x y : ℝ) :
    coeff x y l r t * diff l t s + coeff y x r l t * diff r t s =
      x * one l s * (y * one r s) * one t s := by
  have hn : l-r ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp he).symm
  simp only [coeff,diff_eq hl ht,diff_eq hr ht,Pi.sub_apply,one]
  field_simp
  ring

theorem Gaps.line (g : Gaps A B T h x y) (hs : 0 < s) :
    (triple B T h x y).line s =
      x * one (left x h) s * (y * one (right y h) s) * one (center B T h) s :=
  simple g.nodes.1 g.nodes.2.1 g.nodes.2.2 g.distinct.1 g.distinct.2.1 g.distinct.2.2 hs _ _
end
end QED.ChainPilot.Twin.Line.Nodes
end

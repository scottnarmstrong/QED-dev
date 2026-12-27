/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinNodesTriple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform coefficient bound across the moving fifth pole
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

theorem coeff_bound {l r : ℝ} (hp : 0 < h) (hx : 0 < x) (hy : 0 < y)
    (hr : h*y ≤ |r-l|) (ht : h*x ≤ |t-l|) :
    |coeff x y l r t| ≤ 1/h^2 := by
  rw [coeff,abs_div,abs_mul,abs_mul,abs_of_pos hx,abs_of_pos hy]
  have hd := mul_pos (lt_of_lt_of_le (mul_pos hp hy) hr)
    (lt_of_lt_of_le (mul_pos hp hx) ht)
  rw [div_le_div_iff₀ hd (by positivity),one_mul]
  exact le_trans (le_of_eq (by ring : x*y*h^2 = h*y*(h*x)))
    (mul_le_mul hr ht (by positivity) (abs_nonneg _))

theorem Gaps.cost (g : Gaps A B T h x y) :
    (triple B T h x y).cost ≤ 2/h^2 := by
  obtain ⟨hx,hy⟩ := separated g.range g.step g.first g.last
  have hp := g.first.pos g.range
  have hq := g.last.pos g.range
  have he := coeff_bound g.step.pos hp hq hy (apart g.range g.step g.heavy g.first).1
  rw [abs_sub_comm] at hx
  have hf := coeff_bound g.step.pos hq hp hx (apart g.range g.step g.heavy g.last).2
  simp only [triple,Form.cost,mul_one]
  exact (add_le_add he hf).trans_eq (by ring)
end
end QED.ChainPilot.Twin.Line.Nodes
end

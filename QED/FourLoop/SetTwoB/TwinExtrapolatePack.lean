/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinNodesExact
public import QED.FourLoop.SetTwoB.TwinExtrapolateError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One finite formula combining the three steps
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

def pack (A B T h : ℝ) :=
  (((approx A B T h).scale (8/3)).sub ((approx A B T (2*h)).scale 2)).add
    ((approx A B T (4*h)).scale (1/3))

structure Window (A B T h : ℝ) : Prop where
  range : Range A B
  heavy : 4 ≤ T
  pos : 0 < h
  top : h ≤ 1/32

theorem Window.I (w : Window A B T h) : Panel A B T h :=
  ⟨w.range,⟨w.pos,by linarith [w.top]⟩,w.heavy⟩

theorem Window.II (w : Window A B T h) : Panel A B T (2*h) :=
  ⟨w.range,⟨by linarith [w.pos],by linarith [w.top]⟩,w.heavy⟩

theorem Window.IV (w : Window A B T h) : Panel A B T (4*h) :=
  ⟨w.range,⟨by linarith [w.pos],by linarith [w.top]⟩,w.heavy⟩

theorem Window.valid (w : Window A B T h) : (pack A B T h).valid :=
  ⟨⟨w.I.valid,w.II.valid⟩,w.IV.valid⟩

theorem Window.regular (w : Window A B T h) : Regular (pack A B T h).line :=
  Form.regular w.valid

theorem Window.cost (w : Window A B T h) : (pack A B T h).cost ≤ 26/h^2 := by
  rw [pack,Form.cost,Form.cost_sub,Form.cost,Form.cost,Form.cost,abs_of_pos (by norm_num),
    abs_of_pos (by norm_num),abs_of_pos (by norm_num)]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left w.I.cost (by norm_num))
    (mul_le_mul_of_nonneg_left w.II.cost (by norm_num)))
    (mul_le_mul_of_nonneg_left w.IV.cost (by norm_num))).trans ?_
  have := w.pos
  field_simp
  norm_num

theorem pack_read (A B T h : ℝ) (H : ℝ → ℝ) :
    (pack A B T h).read H = extrap h (fun t => (approx A B T t).read H) := by
  rw [pack,Form.read,Form.read_sub,Form.read,Form.read,Form.read,extrap]
  ring

theorem Window.line (w : Window A B T h) (hs : 0 < s) :
    (pack A B T h).line s = extrap h (fun t => product A B T t s) := by
  simp only [pack,Form.line_sub,Form.line,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,w.I.exact_product hs,w.II.exact_product hs,w.IV.exact_product hs,extrap]
  ring
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end

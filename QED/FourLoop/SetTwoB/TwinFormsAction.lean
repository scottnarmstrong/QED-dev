/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinFormsBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The value of an expression is independent of the anchor mass
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
variable {D E F G : Form}

def value (R : ℝ → ℝ) (D : Form) :=
  D.read (fun x => locus R 1 (√x))

theorem value_atom (hr : Regular R) (hx : 0 < x) (hy : 0 < y) :
    value R (atom x y) = locus R (√x) (√y) :=
  split hr zero_lt_one (sqrt_pos.mpr hx) (sqrt_pos.mpr hy)

theorem value_add (R : ℝ → ℝ) (D E : Form) :
    value R (D.add E) = value R D + value R E := rfl

theorem value_sub (R : ℝ → ℝ) (D E : Form) :
    value R (D.sub E) = value R D - value R E := Form.read_sub ..

theorem value_scale (R : ℝ → ℝ) (D : Form) (c : ℝ) :
    value R (D.scale c) = c * value R D := rfl

theorem anchor (h : D.valid) (hr : Regular R) (ha : 0 < a) :
    value R D = D.read (fun x => locus R a (√x)) := by
  induction D with
  | atom x y =>
    rw [value_atom hr h.1 h.2,Form.read,split hr ha (sqrt_pos.mpr h.1) (sqrt_pos.mpr h.2)]
  | add D E hd he => rw [value_add,Form.read,hd h.1,he h.2]
  | scale c D hd => rw [value_scale,Form.read,hd h]

theorem value_map (h : D.valid) : Map (fun R => value R D) := by
  induction D with
  | atom x y =>
    have hx := response zero_lt_one (sqrt_pos.mpr h.1)
    have hy := response zero_lt_one (sqrt_pos.mpr h.2)
    simpa only [value,Form.read,neg_one_mul,sub_eq_add_neg] using hy.sum (hx.mult (-1))
  | add D E hd he => exact (hd h.1).sum (he h.2)
  | scale c D hd => exact (hd h).mult c

theorem value_bound (h : D.valid) (hr : Regular R) (hs : Small N R) :
    |value R D| ≤ width * N * D.cost := by
  induction D with
  | atom x y =>
    rw [value_atom hr h.1 h.2,Form.cost,mul_one]
    exact bound hs hr (sqrt_pos.mpr h.1) (sqrt_pos.mpr h.2)
  | add D E hd he =>
    rw [value_add,Form.cost,mul_add]
    exact (abs_add_le ..).trans (add_le_add (hd h.1) (he h.2))
  | scale c D hd =>
    rw [value_scale,Form.cost,abs_mul,mul_left_comm (width * N)]
    exact mul_le_mul_of_nonneg_left (hd h) (abs_nonneg c)
end
end QED.ChainPilot.Twin.Line
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinMirrorResult
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite expressions in ordinary differences and their action on scalar samples
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

inductive Form where
  | atom (x y : ℝ)
  | add (P Q : Form)
  | scale (c : ℝ) (P : Form)

namespace Form

def sub (P Q : Form) := P.add (Q.scale (-1))

def valid : Form → Prop
  | atom x y => 0 < x ∧ 0 < y
  | add P Q => P.valid ∧ Q.valid
  | scale _ P => P.valid

def cost : Form → ℝ
  | atom _ _ => 1
  | add P Q => P.cost + Q.cost
  | scale c P => |c| * P.cost

def line : Form → ℝ → ℝ
  | atom x y => diff x y
  | add P Q => P.line + Q.line
  | scale c P => c • P.line

def read : Form → (ℝ → ℝ) → ℝ
  | atom x y, H => H y - H x
  | add P Q, H => P.read H + Q.read H
  | scale c P, H => c * P.read H

variable {P Q : Form}

theorem cost_nn (P : Form) : 0 ≤ P.cost := by
  induction P with
  | atom => exact zero_le_one
  | add _ _ h k => exact add_nonneg h k
  | scale c _ h => exact mul_nonneg (abs_nonneg c) h

theorem cost_sub (P Q : Form) : (P.sub Q).cost = P.cost + Q.cost := by
  simp [sub,cost]

theorem line_sub (P Q : Form) : (P.sub Q).line = P.line - Q.line := by
  simp [sub,line,sub_eq_add_neg]

theorem read_sub (P Q : Form) (H : ℝ → ℝ) : (P.sub Q).read H = P.read H - Q.read H := by
  simp [sub,read,sub_eq_add_neg]

theorem regular (h : P.valid) : Regular P.line := by
  induction P with
  | atom x y => exact diff_regular h.1 h.2
  | add P Q hp hq => exact (hp h.1).add (hq h.2)
  | scale c P hp => exact (hp h).smul _

end Form
end
end QED.ChainPilot.Twin.Line
end

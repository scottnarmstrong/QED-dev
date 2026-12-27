/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinNodesSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact five-pole product and the unshifted spectral line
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

def pole (x k h s : ℝ) := one ((1+k*h)*x) s

def product (A B T h s : ℝ) :=
  s^2*(B-A)^2 * pole A 1 h s * pole B 1 h s * pole A 2 h s *
    pole B 2 h s * pole T (rate B T) h s

theorem reduce (a b k h s : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (hs : 0 < s) :
    b * pole b k h s - a * pole a k h s = s*(b-a) * pole a k h s * pole b k h s := by
  unfold pole one
  field_simp
  ring

theorem raw_eq (r : Range A B) (hh : 0 ≤ h) (hs : 0 < s) (T : ℝ) :
    raw A B T h s = product A B T h s := by
  have hl (x : ℝ) : one (left x h) s = pole x 1 h s := by rw [left,pole,one_mul]
  have hr (x : ℝ) : one (right x h) s = pole x 2 h s := rfl
  rw [raw,hl,hl,hr,hr,reduce _ _ _ _ _ r.pos r.upper (by norm_num) hh hs,
    reduce _ _ _ _ _ r.pos r.upper (by norm_num) hh hs,product,center]
  unfold pole
  ring

theorem Panel.exact_product (d : Panel A B T h) (hs : 0 < s) :
    (approx A B T h).line s = product A B T h s :=
  (d.line hs).trans (raw_eq d.range d.step.pos.le hs _)

theorem zero (r : Range A B) (T : ℝ) (hs : 0 < s) :
    product A B T 0 s = (s*one A s - s*one B s)^2 * one T s := by
  rw [← raw_eq r le_rfl hs,raw]
  simp only [left,right,center,mul_zero,add_zero,one_mul]
  have hm (x : ℝ) (hx : 0 < x) : x*one x s = 1-s*one x s := by
    unfold one; field_simp; ring
  rw [hm A r.pos,hm B r.upper]
  ring
end
end QED.ChainPilot.Twin.Line.Nodes
end

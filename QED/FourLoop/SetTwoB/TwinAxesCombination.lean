/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxesDivide
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Only two upper atoms survive in each shifted panel
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Axes
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Form (atom)
open Difference (Range)
open Nodes (Step approx triple coeff left right center)
variable {D E F G : Track} {f g : Point → ℝ} {l r h : ℝ}

def weight (h : ℝ) := -1/((1+h)*(1+2*h))

theorem high_sum (hl : 1 ≤ l) (hr : 1 ≤ r) (hn : r ≠ l) :
    atHigh l r + atHigh r l = -1/(l*r) := by
  have nl : l ≠ 0 := by linarith
  have nr : r ≠ 0 := by linarith
  have nf := sub_ne_zero.mpr hn
  have ng := sub_ne_zero.mpr hn.symm
  unfold atHigh
  rw [zero_sub,zero_sub]
  field_simp
  ring

theorem average (ht : 4 ≤ T) (hh : 0 < h) :
    Tested T (fun z => approx z.1 z.2 T h) (weight h) := by
  have hl : 1 ≤ 1+h := by linarith
  have hr : 1 ≤ 1+2*h := by linarith
  have hn : 1+2*h ≠ 1+h := by linarith
  have hbb := (upper_upper ht hl hn).add (upper_upper ht hr hn.symm)
  have hab := (lower_upper ht hl hr).add (upper_lower ht hr (1+h))
  have hba := (upper_lower ht hl (1+2*h)).add (lower_upper ht hr hl)
  have haa := (lower_lower ht hl hn).add (lower_lower ht hr hn.symm)
  have hv := ((hbb.sub hab).sub hba).add haa
  simp only [add_zero,sub_zero,high_sum hl hr hn] at hv
  apply hv.congr
  filter_upwards [large_tends.eventually (eventually_gt_atTop T)] with z ht'
  have he : center z.2 T h = T := by simp [Nodes.center,Nodes.rate,ht']
  simp only [Nodes.approx,Nodes.triple,he,Nodes.left,Nodes.right]
end
end QED.ChainPilot.Twin.Line.Axes
end

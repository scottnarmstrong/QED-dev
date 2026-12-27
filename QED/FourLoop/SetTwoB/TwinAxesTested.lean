/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxesAtoms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Propagation of the limiting coefficient under finite combinations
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

structure Tested (T : ℝ) (D : Track) (c : ℝ) : Prop where
  valid : Valid D
  against : ∀ {E : Track} {v : ℝ}, Valid E →
    (∀ k : ℝ, 1 ≤ k → Link (far T k) E v) →
    (∀ k : ℝ, 1 ≤ k → Link (near T k) E 0) → Link D E (c*v)

theorem Tested.congr (d : Tested T D a) (h : D =ᶠ[axes] E) : Tested T E a := by
  constructor
  · filter_upwards [h,d.valid] with z he hv using he ▸ hv
  intro F v hv hm hn
  apply Tendsto.congr' _ (d.against hv hm hn)
  filter_upwards [h] with z he using congrArg (pair (F z)) he

theorem Tested.add (d : Tested T D a) (e : Tested T E b) :
    Tested T (fun z => (D z).add (E z)) (a+b) := by
  constructor
  · filter_upwards [d.valid,e.valid] with z hd he using
      (show (Form.add (D z) (E z)).valid from ⟨hd,he⟩)
  intro F v hv hm hn
  rw [add_mul]
  exact Tendsto.add (d.against hv hm hn) (e.against hv hm hn)

theorem Tested.sub (d : Tested T D a) (e : Tested T E b) :
    Tested T (fun z => (D z).sub (E z)) (a-b) := by
  constructor
  · filter_upwards [d.valid,e.valid] with z hd he using
      (show (Form.sub (D z) (E z)).valid from ⟨hd,he⟩)
  intro F v hv hm hn
  rw [sub_mul]
  apply Tendsto.congr' _ (Tendsto.sub (d.against hv hm hn) (e.against hv hm hn))
  exact .of_forall fun _ => (sub_right ..).symm

theorem Tested.scale (d : Tested T D a) (h : Tendsto f axes (𝓝 b)) :
    Tested T (fun z => (D z).scale (f z)) (b*a) := by
  refine ⟨d.valid,?_⟩
  intro F v hv hm hn
  rw [mul_assoc]
  exact h.mul (d.against hv hm hn)

theorem Tested.const (d : Tested T D a) (b : ℝ) :
    Tested T (fun z => (D z).scale b) (b*a) := d.scale tendsto_const_nhds
end
end QED.ChainPilot.Twin.Line.Axes
end

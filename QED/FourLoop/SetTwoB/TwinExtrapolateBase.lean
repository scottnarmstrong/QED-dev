/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinNodesExact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An elementary quadratic expansion with a uniform cubic remainder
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

def poly (u v w h : ℝ) := u+h*v+h^2*w

structure Expansion (C : ℝ) (f : ℝ → ℝ) : Prop where
  base : |f 0| ≤ C
  data : ∃ v w : ℝ, |v| ≤ C ∧ |w| ≤ C ∧
    ∀ h : ℝ, 0 ≤ h → |f h - poly (f 0) v w h| ≤ C*h^3

theorem Expansion.nn (hf : Expansion C f) : 0 ≤ C := (abs_nonneg _).trans hf.base

theorem Expansion.weaken (hf : Expansion C f) (h : C ≤ K) : Expansion K f := by
  obtain ⟨v,w,hv,hw,he⟩ := hf.data
  exact ⟨hf.base.trans h,v,w,hv.trans h,hw.trans h,fun _ hh =>
    (he _ hh).trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem constant (c : ℝ) (hc : 0 ≤ c) : Expansion c (fun _ => c) := by
  refine ⟨le_of_eq (abs_of_nonneg hc),0,0,by simpa using hc,by simpa using hc,fun h hh => ?_⟩
  simp only [poly,mul_zero,add_zero,sub_self,abs_zero]
  positivity

theorem Expansion.mul (hf : Expansion C f) (a : ℝ) :
    Expansion (|a| * C) (fun h => a * f h) := by
  obtain ⟨v,w,hv,hw,he⟩ := hf.data
  have hl {x : ℝ} (hx : |x| ≤ C) : |a*x| ≤ |a| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  refine ⟨hl hf.base,a*v,a*w,hl hv,hl hw,fun h hh => ?_⟩
  have hm : poly (a*f 0) (a*v) (a*w) h = a*poly (f 0) v w h := by unfold poly; ring
  rw [hm,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he h hh) (abs_nonneg _)

theorem Expansion.sub (hf : Expansion C f) (hg : Expansion K g) :
    Expansion (C+K) (fun h => f h - g h) := by
  obtain ⟨v,w,hv,hw,he⟩ := hf.data
  obtain ⟨v',w',hv',hw',he'⟩ := hg.data
  refine ⟨(abs_sub ..).trans (add_le_add hf.base hg.base),v-v',w-w',
    (abs_sub ..).trans (add_le_add hv hv'),(abs_sub ..).trans (add_le_add hw hw'),fun h hh => ?_⟩
  rw [show f h - g h - poly (f 0 - g 0) (v-v') (w-w') h =
    (f h - poly (f 0) v w h) - (g h - poly (g 0) v' w' h) by unfold poly;ring,add_mul]
  exact (abs_sub ..).trans (add_le_add (he h hh) (he' h hh))
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end

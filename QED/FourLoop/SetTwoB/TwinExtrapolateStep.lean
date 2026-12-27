/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolateBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dividing an expansion by a positive affine factor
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

theorem Expansion.divide (hf : Expansion C f) (hd : d ∈ Icc (0:ℝ) 3) :
    Expansion (40*C) (fun h => f h / (1+d*h)) := by
  have hc := hf.nn
  have hu := hf.base
  obtain ⟨v,w,hv,hw,he⟩ := hf.data
  let a := v-d*f 0
  let b := w-d*a
  have hp := hd.1
  have hq := hd.2
  have ha : |a| ≤ 4*C := by
    have h := abs_sub v (d*f 0)
    rw [abs_mul,abs_of_nonneg hp] at h
    exact h.trans (by linarith [mul_le_mul hq hu (abs_nonneg _) (by norm_num)])
  have hb : |b| ≤ 13*C := by
    have h := abs_sub w (d*a)
    rw [abs_mul,abs_of_nonneg hp] at h
    exact h.trans (by linarith [mul_le_mul hq ha (abs_nonneg _) (by norm_num)])
  refine ⟨by simpa using (hu.trans (by linarith : C ≤ 40*C)),a,b,
    by linarith,by linarith,fun h hh => ?_⟩
  rw [mul_zero,add_zero,div_one]
  have hz : 0 < 1+d*h := by positivity
  have ht : f h / (1+d*h) - poly (f 0) a b h =
      ((f h - poly (f 0) v w h) - d*b*h^3)/(1+d*h) := by
    field_simp
    unfold poly b a
    ring
  rw [ht,abs_div,abs_of_pos hz]
  refine (div_le_self (abs_nonneg _) (show 1 ≤ 1+d*h by nlinarith)).trans ?_
  refine (abs_sub ..).trans ((add_le_add (he h hh) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (by positivity : 0 ≤ h^3),← add_mul]
  exact mul_le_mul_of_nonneg_right
    (by linarith [mul_le_mul hq hb (abs_nonneg _) (by norm_num)]) (by positivity)
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end

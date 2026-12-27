/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxesCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Limit of each finite stage, then of its transfer factor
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

def multiplier (n : ℕ) : ℝ :=
  8/3 * weight (Series.step n) - 2 * weight (2*Series.step n) +
    1/3 * weight (4*Series.step n)

theorem tested_stage (ht : 4 ≤ T) (n : ℕ) :
    Tested T (fun z => Series.stage z.1 z.2 T n) (multiplier n) := by
  have h₁ := Series.step_pos n
  have h₂ : 0 < 2*Series.step n := by positivity
  have h₄ : 0 < 4*Series.step n := by positivity
  exact (((average ht h₁).const (8/3)).sub ((average ht h₂).const 2)).add
    ((average ht h₄).const (1/3))

def endpoint (T U : ℝ) (n : ℕ) := multiplier n * multiplier n * limit T U

theorem finite (ht : 4 ≤ T) (hu : 4 ≤ U) (n : ℕ) :
    Tendsto (fun z : Point => Contacts.Q z.1 z.2 T U n) axes (𝓝 (endpoint T U n)) :=
  (tested_stage ht n).pair ht hu (tested_stage hu n)

theorem shrunk (l : ℝ) :
    Tendsto (fun n => weight (l * Series.step n)) atTop (𝓝 (-1)) := by
  have h := (Series.step_zero.mono_right nhdsWithin_le_nhds).const_mul l
  have v := tendsto_const_nhds (x := (-1:ℝ)) |>.div
    ((h.const_add 1).mul ((h.const_mul 2).const_add 1)) (by norm_num)
  simpa [weight,Pi.div_def] using v

theorem corrected : Tendsto multiplier atTop (𝓝 (-1)) := by
  have h := (((shrunk 1).const_mul (8/3)).sub ((shrunk 2).const_mul 2)).add
    ((shrunk 4).const_mul (1/3))
  norm_num [Pi.add_def,Pi.sub_def] at h
  exact h

theorem endpoint_limit (T U : ℝ) :
    Tendsto (endpoint T U) atTop (𝓝 (limit T U)) := by
  unfold endpoint
  simpa [Pi.mul_def] using (corrected.mul corrected).mul_const (limit T U)
end
end QED.ChainPilot.Twin.Line.Axes
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact scalar action of a separated three-pole term
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin.Line.Contacts
noncomputable section
open Share (locus)
variable {a b c C K T U s t x y p q N M A B : ℝ} {P : Params}
variable {R S H : ℝ → ℝ}

open Ward.Host
open Nodes (Step Panel Gaps End triple left right center rate approx)
open Difference (Range recover recover_bend)
variable {h k l u v : ℝ}

def exposure (H : ℝ → ℝ) (l r t : ℝ) :=
  (Probe.slope H l t - Probe.slope H r t)/(r-l)

theorem read (g : Gaps A B U h x y) (H : ℝ → ℝ) :
    (Nodes.triple B U h x y).read H =
      x*y*exposure H (left x h) (right y h) (center B U h) := by
  obtain ⟨he,hf,hg⟩ := g.distinct
  have hh := sub_ne_zero.mpr (sub_ne_zero.mp he).symm
  simp only [Nodes.triple,Form.read,Nodes.coeff,exposure,Probe.slope,
    ite_eq_right (sub_ne_zero.mp hf),
    ite_eq_right (sub_ne_zero.mp hg)]
  field_simp
  ring

theorem transfer (H : ℝ → ℝ) (he : v-u ≠ 0) (hf : t-u ≠ 0) :
    exposure H u v t = (Probe.slope H u v - Probe.slope H v t)/(t-u) := by
  rw [exposure,div_eq_div_iff he hf]
  linarith [recover H u t,recover H v t,recover H u v]

theorem approach : ∀ᶠ h in 𝓝[>] (0:ℝ), Step h := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show (0:ℝ)<1/8 by norm_num))] with h h₁ h₂
  exact ⟨h₁,h₂⟩
end
end QED.ChainPilot.Twin.Line.Contacts
end

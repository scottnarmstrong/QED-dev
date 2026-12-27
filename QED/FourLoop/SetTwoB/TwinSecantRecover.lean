/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantOff
public import QED.FourLoop.SetTwoB.TwinSecantRepeated
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The four finite triples recover the full spectator contraction, including coincidence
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

structure Data (H : ℝ → ℝ) (A B U : ℝ) : Prop where
  range : Range A B
  heavy : 4 ≤ U
  low : Smooth H A
  high : Smooth H B
  mass : Smooth H U
  twice : Smooth (Probe.slope H B) B

theorem Data.above (d : Data H A B U) :
    Tendsto (fun h => exposure H (left B h) (right B h) (center B U h))
      (𝓝[>] 0) (𝓝 (Probe.bend H B U)) := by
  by_cases he : U = B
  · subst U
    exact triple_limit d.twice d.range.upper
  exact doubled d.range d.heavy (.inr rfl) d.high d.mass he

theorem combine (H : ℝ → ℝ) (A B U : ℝ) :
    B*B*Probe.bend H B U - A*B*exposure H A B U - B*A*exposure H B A U +
    A*A*Probe.bend H A U = Probe.contract A B U H := by
  have he : exposure H B A U = exposure H A B U := by
    rw [exposure,← neg_div_neg_eq,neg_sub,neg_sub]
    rfl
  rw [he,exposure,Probe.contract]
  ring

theorem Data.recover (d : Data H A B U) :
    Tendsto (fun h => (approx A B U h).read H) (𝓝[>] 0) (𝓝 (Probe.contract A B U H)) := by
  have ha := d.range.pos
  have hb := d.range.upper
  have hu := d.heavy
  have ht : 0 < U := by linarith
  have h0 := doubled d.range hu (.inl rfl) d.low d.mass
    (show U ≠ A by linarith [d.range.low])
  have h1 := mixed d.low d.high d.mass ha hb ht d.range.gap.ne B
  have h2 := mixed d.high d.low d.mass hb ha ht d.range.gap.ne' B
  have h3 := (((d.above.const_mul (B*B)).sub (h1.const_mul (A*B))).sub
    (h2.const_mul (B*A))).add (h0.const_mul (A*A))
  rw [combine] at h3
  refine h3.congr' ?_
  filter_upwards [approach] with h hh
  have f : Panel A B U h := ⟨d.range,hh,hu⟩
  rw [Nodes.approx,Form.read,Form.read_sub,Form.read_sub,read f.hh,read f.lh,read f.hl,read f.ll]
end
end QED.ChainPilot.Twin.Line.Contacts
end

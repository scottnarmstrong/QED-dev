/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSecantValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Extrapolated values converge to the exact finite-regulator contraction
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

open QED.ChainPilot.Marked.Coil.Panel
open Nodes.Taylor (pack model)

theorem multiple (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n => c*Series.step n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => mul_pos hc (Series.step_pos n)⟩
  have he : Tendsto Series.step atTop (𝓝 0) := Series.step_zero.mono_right nhdsWithin_le_nhds
  simpa only [mul_zero] using he.const_mul c

theorem value_limit (d : Probe.Setup P T) (r : Range (Photon.small P) (Photon.large P))
    (hu : 4 ≤ U) :
    Tendsto (fun n => value (Share.weight P T) (Series.stage (Photon.small P) (Photon.large P) U n))
      atTop (𝓝 (Probe.contract (Photon.small P) (Photon.large P) U (Share.sample P T))) := by
  have h := continuous_steps d r hu
  have ht := (((h.comp Series.step_zero).const_mul (8/3)).sub
    ((h.comp (multiple 2 (by norm_num))).const_mul 2)).add
    ((h.comp (multiple 4 (by norm_num))).const_mul (1/3))
  have e (v : ℝ) : 8/3*v - 2*v + 1/3*v = v := by ring
  rw [e] at ht
  refine ht.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply,Series.stage,pack,value_add,value_sub,value_scale]

def Q (A B T U : ℝ) (n : ℕ) := pair (Series.stage A B T n) (Series.stage A B U n)

theorem actual (d : Probe.Setup P T)
    (hu : 4 ≤ U) :
    2 * Solitary.symmetric P T U =
      Probe.contract (Photon.small P) (Photon.large P) U (Share.sample P T) := by
  rw [Share.six d.toPhysical d.cutoff d.mass hu]
  ring

theorem diagonal_limit (d : Probe.Setup P T) (r : Range (Photon.small P) (Photon.large P))
    (hu : 4 ≤ U) :
    Tendsto (Q (Photon.small P) (Photon.large P) T U) atTop (𝓝 (2 * Solitary.symmetric P T U)) := by
  rw [actual d hu]
  exact Series.tends r d.mass hu (model d.toRegulated r d.mass) (value_limit d r hu)
end
end QED.ChainPilot.Twin.Line.Contacts
end

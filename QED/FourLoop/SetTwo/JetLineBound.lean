/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLinePlane
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control of the marked line and its first two derivatives
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Metric Set QED.WickModel
open scoped Real
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open QED.TwoLoop.UnitVPLink (photonD)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
noncomputable section
open Resolvent (Fits Rule)
variable {P : Params} {f g : ℂ → ℂ} {z : ℂ} {r B C K a b s t x y : ℝ}
variable {R S : ℝ → ℝ} {ι : Type} {l : Filter ι}

open Tube.Second (threshold threshold_pos)

theorem Near.input (h : Near P s z) (hp : Regulated P) (hs : 0 < s) (hf : Test P B f) :
    ‖f ((P.m^2:ℝ) * z)‖ ≤ B * ((1+2*P.m^2)*(1+s)) := by
  have hh := hf.bound _ (h.mem hp hs)
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ hf.positive)
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left (h.norm hp hs) (sq_nonneg P.m)]

def size (P : Params) (B : ℝ) := |units P| * B * (1+2*P.m^2) * 2 * factor P ^ 2

theorem Near.bound (h : Near P s z) (hp : Regulated P) (hs : 0 < s)
    (hf : Test P B f) : ‖field P f z‖ ≤ size P B / (1+s)^2 := by
  rw [field,norm_mul,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,norm_pow]
  have ht := h.input hp hs hf
  have hb := hf.positive
  have hw := mul_le_mul (mul_le_mul_of_nonneg_left ht (abs_nonneg (units P)))
    (h.norm hp hs) (norm_nonneg _) (by positivity)
  refine (mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) (h.photon_bound hp hs) 2)
    (by positivity) (by positivity)).trans_eq ?_
  unfold size
  field_simp

def cost (P : Params) (B : ℝ) := budget (opening P/8) (size P B)

theorem shape_curve (hp : Regulated P) (hf : Test P B f)
    (ha : AnalyticOnNhd ℂ f (zone P)) : Curve (cost P B) (shape P f) := by
  have hb := hf.positive
  have hr := opening_pos hp
  have h : Disks (opening P/8) (size P B) (field P f) :=
    ⟨by positivity,by unfold size; positivity,fun _ hs z hz =>
      ⟨Near.analytic hz hp hs ha,Near.bound hz hp hs hf⟩⟩
  exact h.curve
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end

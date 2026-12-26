/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineScale
public import QED.FourLoop.SetTwo.JetLineDisks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The holomorphic extension of a dimensionless marked line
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

def gap (P : Params) := hi P ^ 2 - lo P ^ 2

def photon (P : Params) (z : ℂ) :=
  (gap P:ℂ) / (z + (lo P ^ 2:ℝ)) / (z + (hi P ^ 2:ℝ))

def field (P : Params) (f : ℂ → ℂ) (z : ℂ) :=
  (units P:ℂ) * f ((P.m ^ 2:ℝ) * z) * z * photon P z ^ 2

def shape (P : Params) (f : ℂ → ℂ) := along (field P f)

theorem Near.analytic (h : Near P s z) (hp : Regulated P) (hs : 0 < s)
    (hf : AnalyticOnNhd ℂ f (zone P)) : AnalyticAt ℂ (field P f) z := by
  have hh : AnalyticAt ℂ (photon P) z :=
    (analyticAt_const.div (analyticAt_id.add analyticAt_const) (h.nz hp hs (opening_lo hp))).div
      (analyticAt_id.add analyticAt_const) (h.nz hp hs (opening_hi hp))
  have hF : AnalyticAt ℂ (fun z : ℂ => f ((P.m^2:ℝ)*z)) z :=
    (hf _ (h.mem hp hs)).comp (analyticAt_const.mul analyticAt_id)
  exact ((analyticAt_const.mul hF).mul analyticAt_id).mul (hh.pow 2)

def factor (P : Params) := |gap P| / (opening P / 2) ^ 2

theorem Near.photon_bound (h : Near P s z) (hp : Regulated P) (hs : 0 < s) :
    ‖photon P z‖ ≤ factor P / (1+s)^2 := by
  have := opening_pos hp
  rw [photon,norm_div,norm_div,norm_real,Real.norm_eq_abs,div_div]
  rw [factor]
  calc
    _ ≤ |gap P| / ((opening P / 2 * (1+s)) * (opening P / 2 * (1+s))) := by
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      exact mul_le_mul (h.lower hp hs (opening_lo hp)) (h.lower hp hs (opening_hi hp))
        (by positivity) (norm_nonneg _)
    _ = _ := by rw [div_div];ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end

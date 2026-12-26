/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.JetLineCauchy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sector bounds imply the real radial estimates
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

def along (f : ℂ → ℂ) (s : ℝ) := (f s).re

structure Disks (r B : ℝ) (f : ℂ → ℂ) : Prop where
  pos : 0 < r
  nonneg : 0 ≤ B
  covered : ∀ s : ℝ, 0 < s → Covered (2*(r*(1+s))) (B/(1+s)^2) f s

def budget (r B : ℝ) := B + B/r + B/r/r

theorem Disks.analytic (h : Disks r B f) (hs : 0 < s) : AnalyticAt ℂ f s :=
  ((h.covered _ hs).bounds (mul_pos h.pos (by positivity))).1

theorem Disks.first (h : Disks r B f) (hs : 0 < s) :
    HasDerivAt (along f) (along (deriv f) s) s :=
  (h.analytic hs).differentiableAt.hasDerivAt.real_of_complex

theorem Disks.second (h : Disks r B f) (hs : 0 < s) :
    HasDerivAt (deriv (along f)) (along (deriv (deriv f)) s) s := by
  have he : deriv (along f) =ᶠ[𝓝 s] along (deriv f) :=
    (lt_mem_nhds hs).mono fun _ hx => (h.first hx).deriv
  exact ((h.analytic hs).deriv.differentiableAt.hasDerivAt.real_of_complex).congr_of_eventuallyEq he

theorem Disks.curve (h : Disks r B f) : Curve (budget r B) (along f) := by
  have hr := h.pos
  have hb := h.nonneg
  have ht (s : ℝ) (hs : 0 < s) := (h.covered _ hs).bounds (by positivity)
  have h1 : 0 ≤ B/r := by positivity
  have h2 : 0 ≤ B/r/r := by positivity
  refine ⟨by unfold budget; positivity,fun _ hs => (h.first hs).differentiableAt,
    fun _ hs => (h.second hs).differentiableAt,fun s hs => ?_,fun s hs => ?_,fun s hs => ?_⟩
  · exact (abs_re_le_norm _).trans ((ht s hs).2.1.trans
      (div_le_div_of_nonneg_right (by unfold budget; linarith) (by positivity)))
  · rw [(h.first hs).deriv]
    refine (abs_re_le_norm _).trans ((ht s hs).2.2.1.trans ?_)
    rw [show B / (1+s)^2 / (r*(1+s)) = B/r/(1+s)^3 by field_simp]
    exact div_le_div_of_nonneg_right (by unfold budget; linarith) (by positivity)
  · rw [(h.second hs).deriv]
    refine (abs_re_le_norm _).trans ((ht s hs).2.2.2.trans ?_)
    rw [show B / (1+s)^2 / (r*(1+s)) / (r*(1+s)) = B/r/r/(1+s)^4 by field_simp]
    exact div_le_div_of_nonneg_right (by unfold budget; linarith) (by positivity)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
end

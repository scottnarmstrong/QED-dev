/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinExtrapolatePack
public import QED.FourLoop.SetTwoB.TwinExtrapolateDerivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An extrapolated finite line has the extrapolated radial derivative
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

theorem Window.radial (w : Window A B T h) (hs : 0 < s) :
    s * deriv (pack A B T h).line s = extrap h (derivative A B T s) := by
  have hh := w.pos.le
  have h₂ : 0 ≤ 2*h := by positivity
  have h₄ : 0 ≤ 4*h := by positivity
  have hd (k : ℝ) (hk : 0 ≤ k) :=
    (Taylor.radial w.range w.heavy hk hs).2.hasDerivAt
  have hf := ((((hd h hh).const_mul 8).sub ((hd _ h₂).const_mul 6)).add
    (hd _ h₄)).div_const 3
  have he := hf.congr_of_eventuallyEq (f₁:=(pack A B T h).line)
    ((lt_mem_nhds hs).mono fun t ht => w.line ht)
  rw [he.deriv,extrap,← derivative_eq w.range w.heavy hh hs,
    ← derivative_eq w.range w.heavy h₂ hs,← derivative_eq w.range w.heavy h₄ hs]
  ring

def toll := 40*202*five

theorem five_pos : 0 < five := by unfold five;positivity

theorem toll_pos : 0 < toll := by
  have := five_pos
  unfold toll
  positivity

theorem budget (r : Range A B) (ht : 4 ≤ T) (hh : 0 ≤ h) (hs : 0 < s) :
    factor s * (40*(202*(five*product A B T 0 s))*h^3) ≤ toll*h^3*(1/√T) := by
  have := toll_pos
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (weight_bound r ht hs)
    (show 0 ≤ toll*h^3 by positivity))
  unfold toll
  ring

theorem Window.value_error (w : Window A B T h) (hs : 0 < s) :
    factor s * |(pack A B T h).line s - product A B T 0 s| ≤ toll*h^3*(1/√T) := by
  have hh := w.pos.le
  have he := expansion w.range w.heavy hs
  have ht := he.weaken (show five * product A B T 0 s ≤
    202 * (five * product A B T 0 s) by linarith [he.nn])
  rw [w.line hs]
  exact (mul_le_mul_of_nonneg_left (ht.error hh) (factor_pos _).le).trans
    (budget w.range w.heavy hh hs)

theorem Window.slope_error (w : Window A B T h) (hs : 0 < s) :
    factor s * |s*deriv (pack A B T h).line s - s*deriv (product A B T 0) s| ≤
      toll*h^3*(1/√T) := by
  rw [w.radial hs,derivative_eq w.range w.heavy le_rfl hs]
  exact (mul_le_mul_of_nonneg_left ((derivative_expansion w.range w.heavy hs).error
    w.pos.le) (factor_pos _).le).trans (budget w.range w.heavy w.pos.le hs)
end
end QED.ChainPilot.Twin.Line.Nodes.Taylor
end

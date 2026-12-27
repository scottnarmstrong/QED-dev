/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxesActual
public import QED.FourLoop.SetTwoB.TwinGoal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A convenient admissible heavy pair and the physical photon filter
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}

open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine QED.ChainPilot.Marked.Coil.Panel
open Line.Axes (scalePair)
variable {P : Params} {T U : ℝ}

def aux (P : Params) (p : Cut) :=
  withPhoton (withHeavy P (2*P.m) (3*P.m) (-8/5) (3/5)) p

theorem admissible (he : P.e ≠ 0) (hm : 0 < P.m) :
    Heavy P (2*P.m) (3*P.m) (-8/5) (3/5) :=
  ⟨he,hm,by linarith,by linarith,by norm_num,by ring⟩

theorem live (he : P.e ≠ 0) (hm : 0 < P.m) :
    ∀ᶠ p in photon, KS.Physical (aux P p) ∧ 2*(aux P p).m ≤ (aux P p).Λ := by
  filter_upwards [(admissible he hm).physical,
    Line.Axes.large_tends.eventually (eventually_ge_atTop (2*P.m))] with p h hb
  exact ⟨h,hb⟩

theorem motion (hm : 0 < P.m) :
    Tendsto (fun p => scalePair (aux P p)) photon Line.Axes.axes := by
  have hg : Tendsto (fun p : Cut => (p.1/P.m)^2) photon (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (Line.Axes.small_tends.div_const P.m).pow 2
    filter_upwards [Line.Axes.range] with p d
    exact sq_pos_of_pos (div_pos d.pos hm)
  have hl : Tendsto (fun p : Cut => (p.2/P.m)^2) photon atTop :=
    (tendsto_pow_atTop (n:=2) (by decide)).comp (Line.Axes.large_tends.atTop_div_const hm)
  exact hg.prodMk hl
end
end QED.ChainPilot.Twin
end

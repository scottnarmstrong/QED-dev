/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinMirrorBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Swapping both orientations of each ladder, self and corner placement
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line.Exchange
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

open Frame
open QED.Integration.Feynman (simplexPoint simplexSet)
open QED.TwoLoop.UnitLGraphReduce (ae_simplexPoint_pos)
open QED.TwoLoop.UnitLGraph QED.TwoLoop.UnitSCGraph QED.TwoLoop.UnitXGraph
open Cubic (crossAt)
variable {u v W H F G E : ℝ}
open QED.TwoLoop.UnitLGraphReduce (gE_nonneg)
open QED.TwoLoop.UnitSCReduce (gCE_nonneg)

theorem ladder_swap (o : Bool) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    (∫ w, onSimplex (Frame.ladder o x y) (diff p q) w ∂Δ 3) =
    (∫ w, onSimplex (Frame.ladder (!o) p q) (diff x y) w ∂Δ 3) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexPoint_pos (by decide : 0 < 3)] with z hz
  have he := gE_nonneg (hz 0) (hz 1) (hz 2) (hz 3)
  simp only [onSimplex,ladder_span]
  congr 1
  cases o
  · exact span_swap _ _ he (hz 3) (hz 2) hp hq hx hy
  exact span_swap _ _ he (hz 2) (hz 3) hp hq hx hy

theorem self_swap (o : Bool) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    (∫ w, onSimplex (Frame.self o x y) (diff p q) w ∂Δ 3) =
    (∫ w, onSimplex (Frame.self (!o) p q) (diff x y) w ∂Δ 3) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexPoint_pos (by decide : 0 < 3)] with z hz
  have he := gE_nonneg (hz 0) (hz 1) (hz 2) (hz 3)
  simp only [onSimplex,self_span]
  congr 1
  cases o
  · exact span_swap _ _ he (hz 3) (hz 2) hp hq hx hy
  exact span_swap _ _ he (hz 2) (hz 3) hp hq hx hy

theorem corner_swap (o : Bool) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    (∫ w, onSimplex (Frame.corner o x y) (diff p q) w ∂Δ 4) =
    (∫ w, onSimplex (Frame.corner (!o) p q) (diff x y) w ∂Δ 4) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexPoint_pos (by decide : 0 < 4)] with z hz
  have he := gCE_nonneg (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)
  simp only [onSimplex,corner_span]
  congr 1
  cases o
  · exact span_swap _ _ he (hz 4) (hz 3) hp hq hx hy
  exact span_swap _ _ he (hz 3) (hz 4) hp hq hx hy

theorem open_swap (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    openTerms (√x) (√y) (diff p q) = openTerms (√p) (√q) (diff x y) := by
  simp only [openTerms,sq_sqrt hx.le,sq_sqrt hy.le,sq_sqrt hp.le,sq_sqrt hq.le,
    ladder_swap _ hp hq hx hy,self_swap _ hp hq hx hy,corner_swap _ hp hq hx hy,
    Bool.not_false,Bool.not_true]
  ring
end
end QED.ChainPilot.Twin.Line.Exchange
end

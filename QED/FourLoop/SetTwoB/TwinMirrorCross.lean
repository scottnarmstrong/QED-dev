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
# Resolving the crossed term onto the two ordinary mass arguments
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

def first (z : Fin 5 → ℝ) :=
  z 1 * gPsi1 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) /
    (2*gXU (z 0) (z 1) (z 2) (z 3) (z 4) ^ 6)
def second (z : Fin 5 → ℝ) :=
  -(z 1 * gPsi2 (z 0) (z 1 / 2) (z 1) (z 2) (z 3) (z 4) /
    (2*gXU (z 0) (z 1) (z 2) (z 3) (z 4) ^ 5))
def base (z : Fin 5 → ℝ) := gXE (z 0) (z 1) (z 2) (z 3) (z 4)

theorem ordinary_cross (z : Fin 5 → ℝ) (x p : ℝ) :
    ordinaryPart (first z) (second z) (base z) (z 4) (z 3) p x = crossedAt x p z := by
  simp only [ordinaryPart,first,second,base,crossedAt,crossedTerm,div_eq_mul_inv,mul_inv]
  ring

theorem cross_swap (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) {z : Fin 5 → ℝ}
    (hz : ∀ i, 0 < z i) :
    crossAt (diff p q) x z = crossedAt x p z - crossedAt x q z := by
  have he : 0 ≤ base z := gXE_nonneg (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)
  rw [← ordinary_cross z x p,← ordinary_cross z x q,
    ← double_node (first z) (second z) he (hz 4) (hz 3) hp hq hx]
  simp only [crossAt,Frame.node,base,first,second,neg_div,neg_mul,sub_eq_add_neg]

theorem cross_value (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    (∫ z, cross (√x) (√y) (diff p q) z ∂Δ 4) =
      crossUnit x p - crossUnit x q - (crossUnit y p - crossUnit y q) := by
  have xp := integrableOn_crossedAt hx.le hp.le
  have xq := integrableOn_crossedAt hx.le hq.le
  have yp := integrableOn_crossedAt hy.le hp.le
  have yq := integrableOn_crossedAt hy.le hq.le
  rw [crossUnit,crossUnit,crossUnit,crossUnit,
    ← integral_sub xp xq,← integral_sub yp yq]
  refine Eq.trans ?_ (integral_sub (xp.sub xq) (yp.sub yq))
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexPoint_pos (by decide : 0 < 4)] with z hz
  rw [cross,sq_sqrt hx.le,sq_sqrt hy.le,cross_swap hp hq hx hz,cross_swap hp hq hy hz]
end
end QED.ChainPilot.Twin.Line.Exchange
end

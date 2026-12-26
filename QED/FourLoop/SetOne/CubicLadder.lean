/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLadBound
public import QED.FourLoop.SetOne.CubicMeas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The complete ladder estimate in the form needed for the spectral integral
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink
open QED.ChainProof.SetCUnitM (ladderDressedRadial)

theorem kerNorm_add (P : Params) (z w : ℂ) :
    kerNorm P (z + w) = kerNorm P z + kerNorm P w := by
  simp only [kerNorm,mul_add,Complex.add_re]

theorem kerNorm_pack {P : Params} (he : P.e ≠ 0) (x : ℝ) :
    kerNorm P (pack P x) = x :=
  unpack he x

theorem normalized_placement (P : Params) (he : P.e ≠ 0) (i : Fin 12) (p q T : ℝ) :
    kerNorm P (main3 P i p q T) =
      placements (line3 1 (p/P.m) (q/P.m) T) (p/P.m) (q/P.m) i :=
  unpack he _

theorem ladder_eq (P : Params) (he : P.e ≠ 0) (p q T : ℝ) :
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    ladder3 P p q T =
      lad R a b true + lad R a b false +
        ladderDeltaOne 1 a b * ∫ x in (0 : ℝ)..1, reg3 T (a ^ 2) (b ^ 2) x := by
  simp only [ladder3, kerNorm_add, normalized_placement P he, vertex3, kerNorm_pack he]
  rfl

/-- The spectral estimate and pointwise limit include the ladder charge
counterterm and half of the on-shell slope. -/
theorem ladder_piece (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    IsRegPieceAE (ladder P) lPair where
  meas := by
    filter_upwards [eventually_regRange hm P.m] with p hp
    have ha := div_pos hp.1 hm
    have hab := div_lt_div_of_pos_right (hp.2.1.trans hp.2.2) hm
    simp only [ladder, ladder_eq P he]
    exact (((measurable_lad ha hab true).add (measurable_lad ha hab false)).add
      (measurable_const.mul (measurable_pauli _ _))).add
        ((measurable_const.mul ((measurable_seShellSlope P.m p.1 p.2).comp
          (measurable_id.max measurable_const))).div_const 2)
  lim _ hT := tendsto_ladder3_share P he hm hT
  bound := ⟨242, P.m, P.m, hm, fun _ _ hp hpm hmq => ladder_bound P he hm hp hpm hmq⟩

end
end QED.ChainPilot.Cubic
end

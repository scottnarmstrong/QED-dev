/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicCross
public import QED.FourLoop.SetOne.CubicGroup
public import QED.ChainProof.SetCRegBndLim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The twelve radial terms and their common-regulator limit
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCClose
open QED.TwoLoop.UnitVPLink (photonVar)

/-- At a fixed spectral mass, insert the three-propagator line in both
photon positions of each host. Include the fixed charge, the fixed mass
and both shares of the shell subtraction. -/
def kernel (P : Params) (p q T : ℝ) :=
  ladder P p q T + sc P p q T + crossed3 P p q T

def subtractions (P : Params) (p q T : ℝ) :=
  let a := p/P.m
  let b := q/P.m
  let R := line3 P.m p q T
  ladderDeltaOne 1 a b * (∫ x in (0 : ℝ)..1, reg3 T (a ^ 2) (b ^ 2) x) -
    scMassCt a b * shell3 T (a ^ 2) (b ^ 2) +
    (oneLoopF2 P.m p - oneLoopF2 P.m q) * seShellSlope R P.m / 2 -
    dVm P.m p q * seShellVal R P.m

theorem all_twelve (P : Params) (he : P.e ≠ 0) (p q T : ℝ) :
    let a := p/P.m
    let b := q/P.m
    kernel P p q T = (∑ i, placements (line3 1 a b T) a b i) + subtractions P p q T := by
  have h : kernel P p q T = (∑ i, kerNorm P (main3 P i p q T)) + subtractions P p q T := by
    simp only [kernel,ladder,sc,crossed3,ladder3,outside3,inside3,kerNorm_add,
      vertex3,kerNorm_pack he,subtractions,Fin.sum_univ_succ]
    ring!
  simpa only [normalized_placement P he] using h

/-- Spectral measurability, the fixed-`T` joint limit, and a uniform
integrable majorant for the subsequent fold. -/
theorem spectral (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    IsRegPieceAE (kernel P) setCKKernelPairSum := by
  have h := ((ladder_piece P he hm).add (sc_piece P he hm)).add (crossed_piece P he hm)
  refine ⟨h.meas,fun T hT => ?_,h.bound⟩
  rw [setCKKernelPairSum_eq_groups]
  convert h.lim T hT using 2
  · rfl
  · ring

end
end QED.ChainPilot.Cubic
end

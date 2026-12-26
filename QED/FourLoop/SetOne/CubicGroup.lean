/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndShell.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicMeasCorner
public import QED.FourLoop.SetOne.CubicLadder
public import QED.FourLoop.SetOne.CubicSCLimitOut
public import QED.FourLoop.SetOne.CubicSCLimitIn
import all QED.ChainProof.SetCRegBndShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-energy and corner sum with the shell value and mass counterterms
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

/-- The shell value cancels the common tail. The mass subtraction
cancels the remaining outer logarithm. -/
def sc (P : Params) (p q T : ℝ) :=
  inside3 P p q T - dVm P.m p q * seShellVal (line3 P.m p q T) P.m +
  (outside3 P p q T - scMassCt (p/P.m) (q/P.m) * shell3 T ((p/P.m)^2) ((q/P.m)^2))

theorem sc_inside (P : Params) (he : P.e ≠ 0) (p q T : ℝ) :
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    inside3 P p q T = corner R a b false + self R a b false + corner R a b false +
      self R a b false := by
  simp only [inside3, kerNorm_add, normalized_placement P he]
  rfl

theorem sc_outside (P : Params) (he : P.e ≠ 0) (p q T : ℝ) :
    let a := p / P.m
    let b := q / P.m
    let R := line3 1 a b T
    outside3 P p q T = corner R a b true + self R a b true + corner R a b true +
      self R a b true := by
  simp only [outside3, kerNorm_add, normalized_placement P he]
  rfl

theorem sc_piece (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m) :
    IsRegPieceAE (sc P) (fun T => selfIn T + cornIn T + (scOutS T + scOutC T)) where
  meas := by
    filter_upwards [eventually_regRange hm P.m] with p hp
    have ha := div_pos hp.1 hm
    have hab := div_lt_div_of_pos_right (hp.2.1.trans hp.2.2) hm
    have h (u : Bool) := (((measurable_corner ha hab u).add
      (measurable_self ha hab u)).add (measurable_corner ha hab u)).add (measurable_self ha hab u)
    simp only [sc, sc_inside P he, sc_outside P he]
    exact ((h false).sub (measurable_const.mul ((measurable_seShellVal P.m p.1 p.2).comp
      (measurable_id.max measurable_const)))).add
        ((h true).sub (measurable_const.mul (measurable_shell3 ha hab)))
  lim _ hT := (tendsto_inside3_share P he hm hT).add (tendsto_outside3_ct P he hm hT)
  bound := by
    obtain ⟨C,hC⟩ := exists_abs_scKer_centered_ae P he hm
    refine ⟨C+48,P.m,P.m,hm, ?_⟩
    intro p q hp hpm hmq
    filter_upwards [ae_restrict_mem measurableSet_Ici, hC hp hpm hmq] with T hT ht
    let V := dVm P.m p q
    let R := line3 P.m p q T
    have hv : |V| ≤ 6 := by
      rw [← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans
        ((add_le_add (norm_selfVm_le_three _) (norm_selfVm_le_three _)).trans (by norm_num))
    have h := norm_seShellVal_sub_tail_le hm hp (hpm.trans hmq).le
      (show 0 < T from lt_of_lt_of_le (by norm_num) hT)
    have hs : |V * (seShellVal R P.m - 3 / 2 * photonTail R 0)| ≤ 48 / √T := by
      rw [abs_mul]
      rw [Real.norm_eq_abs] at h
      exact (mul_le_mul hv h (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    unfold sc
    dsimp only [V,R] at hs
    rw [add_div]
    exact (le_of_eq (congrArg abs (by ring))).trans ((abs_sub ..).trans (add_le_add ht hs))

end
end QED.ChainPilot.Cubic
end

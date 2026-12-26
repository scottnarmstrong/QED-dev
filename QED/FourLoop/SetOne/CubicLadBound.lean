/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndLadderPhys.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLadResult
public import QED.ChainProof.SetCRegBndLadderPhys
import all QED.ChainProof.SetCRegBndShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the common tail before integration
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

/-- The ladder pair and its charge counterterm obey the centered spectral bound. -/
theorem abs_main3_ladder_pair_charge_centered_ae (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q : ℝ} (hp : 0 < p) (hpm : p < P.m) (hmq : P.m < q) :
    ∀ᵐ T ∂volume.restrict (Ici (4 : ℝ)),
      |64 * π ^ 6 / P.e ^ 6 *
          ((1 / Complex.I) * (main3 P 0 p q T + main3 P 1 p q T + vertex3 P p q T)).re -
        (oneLoopF2 P.m p - oneLoopF2 P.m q) / 4 * photonTail (line3 P.m p q T) 0| ≤
          234 / √T := by
  filter_upwards [ae_restrict_mem measurableSet_Ici, ae_ne_heavy_spectral_mass P.m p,
    ae_ne_heavy_spectral_mass P.m q] with T hT hpT hqT
  have ht : (1 : ℝ) ≤ T := (by norm_num : (1 : ℝ) ≤ 4).trans hT
  rw [oneLoopF2_eq_one_div hm, oneLoopF2_eq_one_div (μ := q) hm,
    photonTail_line3_scale_zero hm hp (hm.trans hmq) (zero_lt_one.trans_le ht)]
  exact abs_main3_ladder_pair_charge_centered_le P he hm hp (hpm.trans hmq) ht
    ((div_le_one hm).2 hpm.le) ((one_le_div hm).2 hmq.le) hpT.symm hqT.symm

/-- Ladder, charge and the slope share as one real function. -/
def ladder (P : Params) (p q T : ℝ) : ℝ :=
  ladder3 P p q T + (oneLoopF2 P.m p - oneLoopF2 P.m q) *
    seShellSlope (line3 P.m p q T) P.m / 2

theorem ladder_bound (P : Params) (he : P.e ≠ 0) (hm : 0 < P.m)
    {p q : ℝ} (hp : 0 < p) (hpm : p < P.m) (hmq : P.m < q) :
    ∀ᵐ T ∂volume.restrict (Ici (4 : ℝ)), |ladder P p q T| ≤ 242 / √T := by
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    abs_main3_ladder_pair_charge_centered_ae P he hm hp hpm hmq] with T ht₄ ht
  have ht₁ : (1:ℝ) ≤ T := le_trans (by norm_num) ht₄
  have hb := norm_seShellSlope_add_tail_le hm hp (hpm.trans hmq).le ht₁
  let F := oneLoopF2 P.m p - oneLoopF2 P.m q
  let R := line3 P.m p q T
  have hf : |F / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_oneLoopF2_le_one P.m p)
      (norm_oneLoopF2_le_one P.m q)).trans_eq (by norm_num))
  have h : |F / 2 * (seShellSlope R P.m + 1 / 2 * photonTail R 0)| ≤ 8 / √T := by
    rw [abs_mul]
    rw [Real.norm_eq_abs] at hb
    exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans hb
  change |ladder3 P p q T - F / 4 * photonTail R 0| ≤ _ at ht
  change |ladder3 P p q T + F * seShellSlope R P.m / 2| ≤ _
  refine (le_of_eq (congrArg abs (by ring))).trans
    ((abs_add_le _ _).trans ((add_le_add ht h).trans_eq (by ring)))

end
end QED.ChainPilot.Cubic
end

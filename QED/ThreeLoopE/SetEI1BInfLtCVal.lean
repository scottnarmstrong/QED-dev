/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BInfLtCChk
public import QED.ThreeLoopE.SetEI1BInfLtVal
public import QED.ThreeLoopE.SetEI1BLimCLt

/-!
# Side B, chart `lt`: the constants of the limit `s → ∞`

The five regularized values of `i1BLtLimC_of_inf`, from the checks of `SetEI1BInfLtCChk`. This
proves `I1BLtLimC`; the half `p < q` of `H10` then needs only the two corner limits
(`i1BH10Lt_of_corners`, where they are hypotheses).
-/

@[expose] public section

open Real Set QED.Polylog QED.Polylog.MwordPacked Filter Topology

namespace QED.ThreeLoopE

namespace I1BInfLtC

open I1BInf (tabMatch AllZero limL atomVal)
open I1BInfLt (inf_of_check atomV_val)

theorem matchD : tabMatch 9 b1 1 i1BLtD eD_1 = true := by decide +kernel

theorem matchUD : tabMatch 9 b1 1 (i1BStripAll i1BLtD) eUD_1 = true := by decide +kernel

theorem matchUUD : tabMatch 9 b1 1 (i1BStripAll (i1BStripAll i1BLtD)) eUUD_1 = true := by
  decide +kernel

theorem matchR : tabMatch 9 b1 1 i1WB2Lt5 eR_1 = true := by decide +kernel

theorem matchUR : tabMatch 9 b1 1 (i1BStripAll i1WB2Lt5) eUR_1 = true := by decide +kernel

theorem infD {g : ℝ} (hg : 0 < g) : i1BLtInf i1BLtD g = 18 * zeta3 := by
  have h := inf_of_check row1 (Table.wordOk words_ok) chkD matchD
    (by norm_num [tD_12, tD_11, tD_10, tD_9, tD_8, tD_7, tD_6, tD_5, tD_4, tD_3, tD_2, tD_1,
      AllZero, Sum.eval, digitProd, atomV_val, atomVal]) i1BLtD_letters.1 hg
  norm_num [mD, Sum.eval, digitProd, atomV_val, atomVal] at h
  linarith

theorem infUD {g : ℝ} (hg : 0 < g) :
    i1BLtInf (i1BStripAll i1BLtD) g = 12 * (π ^ 2 / 6) := by
  have h := inf_of_check row1 (Table.wordOk words_ok) chkUD matchUD
    (by norm_num [tUD_2, tUD_1, AllZero, Sum.eval, digitProd, atomV_val, atomVal])
    i1BLtD_letters.1.stripAll hg
  norm_num [mUD, Sum.eval, digitProd, atomV_val, atomVal] at h
  simp only [i1WB2Const] at h
  linarith

theorem infUUD : I1BLtInfZero (i1BStripAll (i1BStripAll i1BLtD)) := fun g hg => by
  have h := inf_of_check row1 (Table.wordOk words_ok) chkUUD matchUUD (by simp [AllZero])
    i1BLtD_letters.1.stripAll.stripAll hg
  simpa [mUUD, Sum.eval] using h

theorem infR {g : ℝ} (hg : 0 < g) : i1BLtInf i1WB2Lt5 g = 18 * zeta3 := by
  have h := inf_of_check row1 (Table.wordOk words_ok) chkR matchR
    (by norm_num [tR_10, tR_9, tR_8, tR_7, tR_6, tR_5, tR_4, tR_3, tR_2, tR_1,
      AllZero, Sum.eval, digitProd, atomV_val, atomVal]) i1BLtD_letters.2 hg
  norm_num [mR, Sum.eval, digitProd, atomV_val, atomVal] at h
  linarith

theorem infUR {g : ℝ} (hg : 0 < g) :
    i1BLtInf (i1BStripAll i1WB2Lt5) g = 12 * (π ^ 2 / 6) := by
  have h := inf_of_check row1 (Table.wordOk words_ok) chkUR matchUR (by simp [AllZero])
    i1BLtD_letters.2.stripAll hg
  norm_num [mUR, Sum.eval, digitProd, atomV_val, atomVal] at h
  simp only [i1WB2Const] at h
  linarith

end I1BInfLtC

open I1BInfLt I1BInfLtC in
/-- **The limit `s → ∞` at fixed `w`** in the chart `lt`. -/
theorem i1BLt_limC : I1BLtLimC :=
  i1BLtLimC_of_inf (i1BLtA_vanish_of_inf infA infE0 infE1 infE00) (fun _ => infD) (fun _ => infUD)
    infUUD (fun _ => infR) fun _ => infUR

open I1BInfLt in
/-- The half `p < q` of `H10`, from the two corner limits (hypotheses). -/
theorem i1BH10Lt_of_corners (hH : I1BLtLimH) (hP : I1BLtLimPhi) : I1BH10Lt :=
  i1BH10Lt_of_inf infA infE0 infE1 infE00 hH hP i1BLt_limC

end QED.ThreeLoopE

end

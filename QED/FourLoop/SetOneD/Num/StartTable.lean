/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartMassLimit
import QED.TotalProof.LblTriMoment
import Mathlib.Tactic.FieldSimp

/-!
# The table of the start values

The rational numbers `q` of `StartValues` for the coefficients of `s ^ 0, ..., s ^ 8`, after the
subtraction of `shiftFinite * insertOne 4`. In this table the columns of `π²` and `π² log 2` are
zero. That the renormalized function has these coefficients is not proved here.

* `startTable`: the table `q`, for `StartValues shiftFinite u startTable`;
* `taylorTable`: the same table without the subtraction;
* `insertCoeff_table`: the coefficients of `insertOne 4` as rational numbers;
* `startValues_iff`: `StartValues` with `startTable` says that `u` has the values of
  `taylorTable`.
-/

public section

open MeasureTheory

namespace QED.FourLoop.QuenchedLoop.Num

/-- The coefficients of `1`, `ζ(3)`, `π²` and `π² log 2` in the first nine Taylor coefficients of
the renormalized function without `shiftFinite * insertOne 4`. -/
@[expose] def startTable : Fin 9 → Fin 4 → ℚ :=
  ![![0, 0, 0, 0],
    ![-29107 / 69120, 100081 / 138240, 0, 0],
    ![1526691847 / 836075520, -33560741 / 20643840, 0, 0],
    ![-883003516061 / 297271296000, 33004109939 / 13212057600, 0, 0],
    ![2960094497800527163 / 692190267310080000, -16575833412563 / 4650644275200, 0, 0],
    ![-4682806940704784572729 / 809862612752793600000, 12218585090491849 / 2539251774259200, 0, 0],
    ![64958109003208654471381103 / 8671808891279690956800000,
      -330700982984484881 / 53065179935539200, 0, 0],
    ![-9713190886862880201146656084059007 / 1033237843208381809474456780800000,
      227567856530287850563703 / 29098397548012791398400, 0, 0],
    ![3615739351424243391932187848730521129 / 314104304335348070080234861363200000,
      -592979853563915723191051543 / 61921389982171220095795200, 0, 0]]

/-- The coefficients of `1`, `ζ(3)`, `π²` and `π² log 2` in the first nine Taylor coefficients of
the renormalized function. -/
@[expose] def taylorTable : Fin 9 → Fin 4 → ℚ :=
  ![![0, 0, 0, 0],
    ![-8687 / 13824, 22781 / 27648, 1 / 24, -1 / 15],
    ![223404289 / 119439360, -4857587 / 2949120, -1 / 112, 1 / 70],
    ![-885937890461 / 297271296000, 33067024499 / 13212057600, 1 / 504, -1 / 315],
    ![269240669884818833 / 62926387937280000, -1507351507033 / 422785843200, -5 / 11088, 1 / 1386],
    ![-360248170450504167133 / 62297124057907200000,
      939939943788973 / 195327059558400, 5 / 48048, -1 / 6006],
    ![64959156551995419148501103 / 8671808891279690956800000,
      -330704075360938001 / 53065179935539200, -1 / 41184, 1 / 25740],
    ![-571365897351090627148045413923471 / 60778696659316577027909222400000,
      13386367971827490465799 / 1711670444000752435200, 1 / 175032, -1 / 109395],
    ![190302182417255312898886115648452691 / 16531805491334108951591308492800000,
      -31209476560803609727258477 / 3259020525377432636620800, -1 / 739024, 1 / 461890]]

/-- The coefficients of `insertOne 4` are quotients of factorials. -/
theorem insertCoeff_eq {k : ℕ} (hk : k ≠ 0) : insertCoeff k =
    4 * (-1) ^ k * ((k + 1).factorial : ℝ) ^ 2 / (2 * k + 3).factorial := by
  have h (x : ℝ) : x * (1 - x) * (-(x * (1 - x))) ^ k =
      (-1) ^ k * (x ^ (k + 1) * (1 - x) ^ (k + 1)) := by
    rw [neg_pow, mul_pow]
    ring
  rw [insertCoeff, ite_eq_right hk]
  simp only [h, intervalIntegral.integral_const_mul]
  rw [QED.TotalProof.Lbl.integral_pow_mul_one_sub_pow,
    show k + 1 + (k + 1) + 1 = 2 * k + 3 by ring]
  ring

/-- The first coefficients of `insertOne 4`. -/
theorem insertCoeff_table (k : Fin 9) : insertCoeff k =
    ((![0, -2 / 15, 1 / 35, -2 / 315, 1 / 693, -1 / 3003, 1 / 12870, -2 / 109395,
      1 / 230945] : Fin 9 → ℚ) k : ℚ) := by
  fin_cases k
  · simp [insertCoeff]
  all_goals
    rw [insertCoeff_eq (by simp)]
    norm_num [Nat.factorial]

/-- **`StartValues` with the table `startTable`** is the statement that the first nine Taylor
coefficients have the values of `taylorTable`. -/
theorem startValues_iff {u : ℕ → ℝ} : StartValues shiftFinite u startTable ↔
    ∀ k : Fin 9, u k = startValue (taylorTable k) := by
  refine forall_congr' fun k => ?_
  have h : startValue (taylorTable k) - shiftFinite * insertCoeff k =
      startValue (startTable k) := by
    rw [insertCoeff_table, startValue, startValue, shiftFinite]
    fin_cases k <;> simp [startTable, taylorTable] <;> ring
  rw [← h, sub_left_inj]

end QED.FourLoop.QuenchedLoop.Num

end

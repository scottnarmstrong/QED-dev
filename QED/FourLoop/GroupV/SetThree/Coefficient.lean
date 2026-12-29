/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetThreeFamily
import QED.FourLoop.GroupV.TableReduction
import QED.FourLoop.GroupV.HostTarget
import QED.FourLoop.GroupV.RowNumber
import QED.FourLoop.GroupV.SetThree.PathSolution
import QED.FourLoop.GroupV.SetThreeTerms
import QED.FourLoop.GroupV.SetThree.Frame
import QED.FourLoop.GroupV.SoftLimit.Stages
import QED.FourLoop.GroupV.HardLimit.HardLimit
import QED.FourLoop.GroupV.SetThree.Traces.StoredSum
import QED.FourLoop.GroupV.SetThree.Target
import QED.FourLoop.GroupV.SetThree.Number
import QED.FourLoop.GroupV.SetThree.PathEnds
import QED.FourLoop.Passage.PathRowsJoint
import QED.FourLoop.GroupV.SetThree.PathBounds
import QED.FourLoop.GroupV.SetThree.JointAtOne.Joint
import QED.FourLoop.GroupV.SetThree.RowAbove.ToInfinity
import QED.FourLoop.GroupV.SetThree.RowBelow.FromZero
import QED.FourLoop.GroupV.SetThree.ValueErrors
import QED.FourLoop.GroupV.SetThree.RowWeights
import QED.FourLoop.GroupV.SetThree.TargetTest
import QED.FourLoop.GroupV.SetThree.Path.StoredPathTables

/-!
# The coefficient of set 3

The traces of set 3 give a stored target, and the tables of relations reduce it to 123 final
integrals. These are values of the functions of the path at the shell. The row for `0 < t < 1`, the
joint at `t = 1` and the row for `t > 1` carry them to infinity, where the limit is a stored number.

* `setThree_coefficient_near`: set 3 has a coefficient, and it is the stored decimal number up to
  `10⁻⁵⁰`;
* `coefficient_setThree_near`: the same bound for each coefficient of set 3.
-/

open Finset Filter Topology QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- The coefficients of the equations along the path are continuous, and the leading ones are not
zero outside the exceptional points. -/
private theorem coeffs_path : Coeffs (fun i (t : ℝ) => (pathLead i).aeval t)
    (fun i j (t : ℝ) => (pathCoefficient i j).aeval t) exceptionalPoints :=
  ⟨fun i => (pathLead i).continuous_aeval, fun i j => (pathCoefficient i j).continuous_aeval,
    aeval_pathLead_ne_zero⟩

/-- **The row from the shell to `t = 1`**, if the functions of the path solve their equations. -/
private noncomputable def rowFromZero (hG : Solution (fun i (t : ℝ) => (pathLead i).aeval t)
      (fun i j (t : ℝ) => (pathCoefficient i j).aeval t) pathValue) :
    RowFromZero (fun i (t : ℝ) => (pathLead i).aeval t)
      (fun i j (t : ℝ) => (pathCoefficient i j).aeval t) exceptionalPoints pathValue
      RowBelow.functions :=
  RowBelow.tests.row hG coeffs_path fun k hk => by
    have hk : k ≤ 4 := hk
    exact boundedOnLeg_before_one (by interval_cases k <;> decide +kernel)
      (by interval_cases k <;> decide +kernel)

/-- **The row from `t = 1` to infinity**, if the functions of the path solve their equations. -/
private noncomputable def rowToInfinity (hG : Solution (fun i (t : ℝ) => (pathLead i).aeval t)
      (fun i j (t : ℝ) => (pathCoefficient i j).aeval t) pathValue) :
    RowToInfinity (fun i (t : ℝ) => (pathLead i).aeval t)
      (fun i j (t : ℝ) => (pathCoefficient i j).aeval t) exceptionalPoints pathValue
      RowAbove.functions :=
  RowAbove.tests.row hG coeffs_path (fun k hk => boundedOnLeg_after_one (by
    have hk : k < 6 := hk
    interval_cases k <;> decide +kernel)) (boundedFrom_after_one (by decide +kernel))

/-- The limit of the second row is the stored number. -/
private theorem rowToInfinity_u (hG : Solution (fun i (t : ℝ) => (pathLead i).aeval t)
      (fun i j (t : ℝ) => (pathCoefficient i j).aeval t) pathValue) :
    (rowToInfinity hG).u = RowAbove.limitValue := by
  rw [← RowAbove.sum_pathWeight]
  rfl

/-- The coefficient of set 3 to 50 decimals, from the tables of the path. -/
private theorem near_of_pathTables
    (hpath : Path.PathTables toFour (n := 358) (N := 438)
        (by norm_num) pathTableRow (fun i => hostDenominator (pathFunction i))
        pathLead pathCoefficient) :
    (∃ A : ℝ, IsSetThreeFamilyCoefficient A) ∧ ∀ A : ℝ, IsSetThreeFamilyCoefficient A →
      |A - (-0.621921063535072522104091223479317643540828610974672004396895089802)| ≤
          1 / 10 ^ 50 := by
  obtain ⟨A, B, C, hA, hBC, hseam⟩ := exists_tables_eq_target
  obtain ⟨P₀, X, h3, h5, h5'⟩ := exists_table_of_target
    Word.setThreeTerms_representSet (fun y hy =>
        (mem_hostLabels.1 hy).1) Traces.isStoredSum_setThree
  have hG := solution_pathFunctions hpath aeval_pathLead_ne_zero
  have hx (i : ℕ) (hi : i ∈ range 123) : ∀ᶠ d in toFour, ∑ y ∈ hostLabels,
      (shellCoefficient (finalFunction i) y : ℂ) * Relations.val d y =
      (half (finalFunction i) : ℂ) * probAll.packVal 14 d 1 (fnKey (finalFunction i)) := by
    filter_upwards [toFour_irr_real, Relations.TermLimit.eventually_pos toFour_nhds] with d h1 h2
    exact sum_shellCoefficient (finalFunction_lt i hi)
        (hostTerms_subset_hostLabels (finalFunction_lt i hi)) h1 h2
  have h2 : (setThreeData hostLabels setThreeTarget.coefficientsOf (fun _ => [1])
      (range 123) finalLeadingCoefficient finalPathIndex pathFunction).IsReduced :=
    isReduced_of_tables (J := Unit) (J' := Fin 2) (A := fun _ => A)
      (o' := ![fun y k => -1 * Relations.Wide.ordC B.Den (B.g y) k, fun y k =>
          -1 * Relations.Wide.ordC C.Den (C.g y) k]) rfl
      (fun y hy => mem_hostLabels.1 hy)
      (fun _ => hA) (fun _ => 1) (Fin.forall_fin_two.2 ⟨(hBC.1.limit fun y hy =>
          mem_hostLabels.1 hy).scale (-1),
        (hBC.2.limit fun y hy => mem_hostLabels.1 hy).scale (-1)⟩) one_ne_zero
      (gT := fun y => TargetRows.Data.paddedCoefficients (setThreeTarget.coefficientsOf y))
          (vT := fun _ => 0)
      (fun y _ _ => TargetRows.Data.expOk_paddedCoefficients _)
      (fun y hy hz k hk => by
        have h := hseam y (mem_hostLabels.1 hy) hz k hk
        rw [tableOrder_paddedCoefficients _ hk, Fintype.sum_unique, Fin.sum_univ_two]
        rw [mul_add] at h
        exact h) (fun i _ k hk => finalCoefficient_of_neg i hk) (fun i _ => rfl)
      (fun i hi h => by
        change Tendsto _ _ (𝓝 ((fnT (pathFunction (finalPathIndex i)) 0 : ℝ) : ℂ))
        rw [pathFunction_finalPathIndex hi h]
        exact tendsto_finalIntegral (hx i hi) (tendsto_finalFunction i hi))
      (fun i hi _ => by
        obtain ⟨L, hL⟩ := tendsto_finalFunction i hi
        exact (hL.const_mul (half (finalFunction i) : ℂ)).isBigO_one ℂ |>.congr'
          ((hx i hi).mono fun d h => h.symm) .rfl)
  have h6 : (setThreeData hostLabels setThreeTarget.coefficientsOf (fun _ => [1])
      (range 123) finalLeadingCoefficient finalPathIndex pathFunction).IsNumber (196608 / 10 ^ 50)
      :=
    isNumber_of_rows (S := setThreeData hostLabels setThreeTarget.coefficientsOf (fun _ => [1])
        (range 123) finalLeadingCoefficient finalPathIndex pathFunction) hG coeffs_path
        (rowFromZero hG) (rowToInfinity hG) (JointAtOne.joint.jointAtOne hG)
        (η := fun i => weightTolerance weightError i)
        (RowBelow.abs_rowWeight_sub_le (rowFromZero hG) rfl rfl rfl rfl rfl rfl rfl rfl)
        (fun i h => abs_fnT_zero_le i h)
        (by rw [rowToInfinity_u hG]; exact sum_all_errors_le)
  obtain ⟨A₁, h7, h4⟩ := exists_coefficient_near
      (setThreeData hostLabels setThreeTarget.coefficientsOf (fun _ => [1])
      (range 123) finalLeadingCoefficient finalPathIndex pathFunction)
    (fun _ h => isSetThreeFamilyCoefficient_of_table (fun c _ d hd hard => match hard with
        | true => Word.vanishesAtFaces_hard c hd
        | false => SoftLimit.vanishesAtFaces_soft c hd.1) h3 h) tendsto_targetFactor
    (show (0 : ℚ) < 196608 by norm_num) (isTarget_of_table rfl h5 (.of_forall h5')) h2 h6
  refine ⟨⟨A₁, h7⟩, fun A hA => ?_⟩
  rw [hA.unique h7, ← setThreeNumber_eq]
  refine h4.trans_eq ?_
  change (((196608 / 10 ^ 50 : ℚ)) : ℝ) / ((196608 : ℚ) : ℝ) = _
  push_cast
  field_simp

/-- **The coefficient of set 3 to 50 decimals.** Set 3 has a coefficient, and each coefficient of
set 3 differs from the decimal number by at most `10⁻⁵⁰`. -/
theorem setThree_coefficient_near :
    (∃ A : ℝ, IsSetThreeFamilyCoefficient A) ∧ ∀ A : ℝ, IsSetThreeFamilyCoefficient A →
      |A - (-0.621921063535072522104091223479317643540828610974672004396895089802)| ≤
          1 / 10 ^ 50 :=
  near_of_pathTables Path.storedPathTables

/-- **Every coefficient of set 3 has these decimals.** -/
theorem coefficient_setThree_near {A : ℝ} (hA : IsSetThreeFamilyCoefficient A) :
    |A - (-0.621921063535072522104091223479317643540828610974672004396895089802)| ≤
      1 / 10 ^ 50 :=
  setThree_coefficient_near.2 A hA

end QED.FourLoop.GroupV.SetThree

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.FormC.Arithmetic
public import QED.FourLoop.GroupV.Path.FormC.Tables
public import QED.FourLoop.GroupV.Path.FormC.Records
public import QED.FourLoop.GroupV.SetThree.Path.TablesFromTests
import QED.FourLoop.GroupV.SetThree.PathSolution
import QED.FourLoop.GroupV.SetThree.Path.Products
import QED.FourLoop.GroupV.SetThree.Path.System
import QED.FourLoop.SetThree.Num.AssemblyPairs

/-!
# Path tables for set 3

Certificates for the inserted rows give the set 3 path tables using the existing
product limits, determinant and differential system.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path.FormC

open Filter Topology Polynomial QED.DimReg
open QED.Algebra.RowCert (Side)
open QED.Algebra.RatCert.Replay
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

/-- A side with the stated extension and nonzero normalized real limits gives an anchor. -/
theorem anchor_of_real {S : QED.Algebra.RowCert.Side} (b : ℕ)
    (he : ∀ z < 1, QED.DimReg.Ext toFour z 0 fun x => sideVal S x.1 x.2)
    (hn : ∀ t : ℝ, 0 < t → ∀ y : ℝ,
      Tendsto (fun d => (sideVal S d (1 - t)).re / b) toFour (𝓝 y) → y ≠ 0) :
    Anchor S := by
  obtain ⟨g, _, ht⟩ := limit_of_ext toFour_nhds he
  refine ⟨∅, fun z _ hz _ => ?_⟩
  have hp := sub_pos.mpr hz
  have hv := ((ht (1 - z) hp).1.comp (Passage.tendsto_single (y := 1 - z)))
  have hr := ((Complex.continuous_re.tendsto _).comp hv).div_const (b : ℝ)
  refine ⟨g (1 - z), ?_, by simpa [Function.comp_def] using hv⟩
  intro h
  apply hn (1 - z) hp _ hr
  simp [h]

namespace Three

open QED.FourLoop.GroupV.SetThree QED.FourLoop.GroupV.SetThree.Path

/-- Combine the row and sector factors, with a shared index for the dimension factor. -/
noncomputable def bank : Bank :=
  ⟨fun i => if i < 64 then RowFactors.factors i else Common.factors (i - 64),
  pol_factor_twenty⟩

def localIndex (i : ℕ) : ℕ := if i = 20 then 20 else i + 64

theorem rowChart : Chart bank RowFactors.factors id := by
  intro i hi
  simp only [bank, id_eq, ite_eq_left hi]

theorem sectorChart : Chart bank Common.factors localIndex := by
  intro i _
  by_cases h : i = 20
  · subst i
    rfl
  · simp [bank, localIndex, h]

def scale3 (i : ℕ) : Den := fromWord id 1 (rowPowers i)

/-- Read the stored target terms with the row denominator and sector chart. -/
noncomputable def target (i : ℕ) : List Term := record localIndex (scale3 i) (RowValues.value i)

noncomputable def candidate (i : ℕ) (j : Fin 438) : Fn := fun d z =>
  (RowValues.value i).coefficient Common.factors (pathColumn j) (z : ℂ) ((d : ℂ) - 4) /
    denominator RowFactors.factors (z : ℂ) ((d : ℂ) - 4) 1 (rowPowers i)

/-- The certificate condition for all 796 function and slope rows of set 3. -/
def Rows : Prop := ∀ i < 796, Certified bank (pathRow i) (target i)

theorem anchor : Anchor (pathTableRow (Fin.castLE (n := 358) (by decide) 357)) := by
  rw [pathTableRow_castLE, show pathFunction 357 = 433 by decide +kernel]
  refine anchor_of_real (hostDenominator 433)
    (fun _ hz => ext_of_extTest (extTest_hostCombination 433 (by decide))
      le_rfl toFour_irr_real hz) ?_
  intro t ht y hy
  have he := fnT_eq_of_tendsto (hy.congr' (re_sideVal_hostCombination (j := 433) (by decide) ht))
  rw [fnT_tadpole ht.le] at he
  rw [← he]
  norm_num

theorem products : ∃ c M V, HasMatrixLimits toFour (n := 358) (N := 438) (by decide)
    pathTableRow (fun i => hostDenominator (pathFunction i)) pathLead pathCoefficient
    candidate V (fun i k => (Limits.rows i).Y.numerator k)
    (fun i => denominatorPoly RowFactors.factors 20 (Limits.rows i).Y.K (Limits.rows i).Y.E)
    c M := by
  refine ⟨System.factor, System.coefficient, ?_⟩
  have h (i) (hi : i < 796) :
      { ProductRows.rows i with V := RowValues.value i } = ProductRows.rows i := by
    rw [← Products.value i hi]
  exact HasMatrixLimits.of_tests toFour_nhds toFour_ne
    (factors_ne_zero toFour_nhds toFour_ne RowFactors.factors_ok) (by decide) pol_factor_twenty
    factors_at_four factors_eq_or_different pathColumn_injective
    (w := rowPowers) (R := fun i => { ProductRows.rows i with V := RowValues.value i })
    RowValues.exists_pathColumn_eq_value Products.columns Products.cover
    (nz := ProductRows.places) (fun i hi => by rw [h i hi]; exact Products.sides i hi)
    (fun i hi => by rw [h i hi]; exact Products.products i hi) Limits.det_ne_zero
    System.factor_ne_zero System.system System.coefficient_eq System.relation

theorem errors (rows : Rows) :
    Errors (n := 358) (N := 438) (by decide) pathTableRow
      (fun j => integral (pathColumn j)) candidate := by
  intro i hi
  refine (certified_near library (rows i hi)).mono fun z _ _ ht => ht.congr fun d => ?_
  refine congrArg (fun v => sideVal (pathRow i) d z - v) ?_
  rw [target, value_record sectorChart, scale3, word_eval rowChart, storedValueAt,
    StoredValue.val_eq_sum_coefficient pathColumn_injective
      (RowValues.exists_pathColumn_eq_value i hi), Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (div_mul_eq_mul_div _ _ _).symm

/-- The set 3 path tables from certificates for the inserted rows. -/
noncomputable def storedPathTables (rows : Rows) :
    PathTables toFour (n := 358) (N := 438) (by norm_num) pathTableRow
      (fun i => hostDenominator (pathFunction i)) pathLead pathCoefficient :=
  tables anchor (errors rows) products.choose_spec.choose_spec.choose_spec

end Three

end QED.FourLoop.GroupV.Path.FormC

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.RowsFromRecords
public import QED.FourLoop.GroupV.@@NS@@.PathEquations
public import QED.FourLoop.GroupV.@@NS@@.PathFunctions
public import QED.FourLoop.SetThree.Num.AssemblyPairs

/-!
# The tables along the path of @@NAME@@

The path has @@NF@@ functions with an equation, @@others@@ other functions and @@relations@@. These are @@rows@@
rows, and the slopes of the first @@NF@@ functions are @@NF@@ more. Each row has a stored value in @@rows@@
usual integrals.

* `hasRowValue_pathRow`: one row has its stored value, from the tests of its files.
* `pathTables`: the tables along the path, from the values of all rows and the limits of the two
  products.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.@@NS@@

open Filter Topology Polynomial QED.DimReg QED.FourLoop.GroupV.Path
open QED.Algebra.RowCert (ev)
open QED.Algebra.RatCert.Replay
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

/-- The row with the number `i` along the path: the functions and the @@relations@@ for `i < @@rows@@`,
then the slopes of the first @@NF@@ functions. -/
def pathRow (i : ℕ) : Algebra.RowCert.Side :=
  functionOrSlope (n := @@NF@@) (N := @@rows@@) (by norm_num) pathTableRow i

/-- The limit `d → 4` does not contain the dimension 4. -/
theorem toFour_ne : ∀ᶠ d : ℝ in toFour, d ≠ 4 := by
  filter_upwards [toFour_irr_real] with d hd h
  exact hd 4 (by norm_num [h])

/-- The assumptions for the sectors hold in the limit `d → 4`, by the tests of the common tables. -/
theorem pathAssumptions_toFour {F : ℕ → Factor} {t : ℕ → Template} {m : ℕ → MomentumChange}
    {q : ℕ → ZeroSector} (hF : checkFactors F 64 = true) (h : TrueSources t m q) :
    PathAssumptions toFour F t m q :=
  ⟨toFour_nhds, toFour_ne, toFour_irr_real, factors_ne_zero toFour_nhds toFour_ne hF, h⟩

/-- **The row `i` has its stored value**, from the tests of its files. -/
theorem hasRowValue_pathRow
    -- the factors of the sectors and of the rows, the common tables of the sectors and of the
    -- relations with many lines
    {F F₂ : ℕ → Factor} (hF : checkFactors F 64 = true) (hF₂ : checkFactors F₂ 64 = true)
    {t t' : ℕ → Template} {m m' : ℕ → MomentumChange} {q q' : ℕ → ZeroSector}
    (sources : TrueSources t m q) (sources' : TrueSources t' m' q')
    -- the elimination of the labels with many lines, for a list of rows
    {label vector : ℕ → Label} {relation : ℕ → Relation} {R a b N G J : ℕ} {P : ℕ → PackParams}
    {row : ℕ → UpperRow} {part : ℕ → List (List UpperColumn)} {record : ℕ → ℕ → StoredValue}
    {low start used used' : ℕ → ℕ}
    (upper : UpperTest label vector relation R a b N P G row J part record low start used used')
    {K : ℕ} {Q : ℕ → List (List RelationSource)} {first : ℕ → ℕ} (h0 : first 0 = 0)
    (hK : first K = R) (relations : ∀ k < K, RelationsTest t' m' q' label relation (Q k) (first k)
      (first (k + 1)))
    -- the insertion of the values, for a list of rows
    {p : ℕ → PackParams} {G' : ℕ} {T : ℕ → ℕ} {Tb : ℕ → Label} {n : ℕ} {S : List (List StoredLabel)}
    {rows : List (List InsertedRow)} {Y : List (ℕ × StoredValue)}
    (inserted : InsertionTest F F₂ p G' T Tb n S rows Y)
    -- the values come from the sectors
    (E : List (List (ℕ × StoredValue))) (I : List (ℕ × ℕ))
    (places : Y.map some = I.map fun i => (E[i.1]?.getD [])[i.2]?)
    (sectors : ∀ Z ∈ E, HaveValues F t m q Z)
    -- the row itself
    {i g : ℕ} (hg : g < G) {W : InsertedRow} (hW : W ∈ rows.flatten) {P' : PackParams}
    {f : Cofactor} {w : ℕ}
    (test : RowTest F₂ P' (pathRow i) (row g) J (fun j => record j g) W f w) :
    HasRowValue toFour F F₂ (pathRow i) w W.sum.V :=
  hasRowValue_of_tests (pathAssumptions_toFour hF sources) (pathAssumptions_toFour hF sources')
    (factors_ne_zero toFour_nhds toFour_ne hF₂) upper h0 hK relations inserted E I places sectors hg
    hW test

/-- **The tables along the path of @@NAME@@.** The assumptions are the values of the @@allrows@@ rows, that
their columns are the @@rows@@ usual integrals with the packed labels `κ`, and the limits of the two
products with a change of columns `V`: the rows of the functions give the identity, the rows of the
slopes give the coefficients of the system of equations. -/
noncomputable def pathTables {F F₂ : ℕ → Factor} (hF₂ : checkFactors F₂ 64 = true) {w : ℕ → ℕ}
    {value : ℕ → StoredValue}
    (rows : ∀ i < @@allrows@@, HasRowValue toFour F F₂ (pathRow i) (w i) (value i)) {κ : Fin @@rows@@ → ℕ}
    (injective : Function.Injective κ)
    (columns : ∀ i < @@allrows@@, ∀ a < (value i).n, ∃ j, κ j = columnAndPowers (value i).x a % 2 ^ 64)
    {V : Fin @@rows@@ → Fin @@rows@@ → ℝ → ℝ → ℂ}
    (products : HasProducts toFour (n := @@NF@@) (N := @@rows@@) (by norm_num) pathTableRow
      (fun i => hostDenominator (pathFunction i)) pathLead pathCoefficient (fun i j d z =>
        (value i).coefficient F (κ j) (z : ℂ) ((d : ℂ) - 4) /
          denominator F₂ (z : ℂ) ((d : ℂ) - 4) 1 (w i)) V fun _ => 1) :
    PathTables toFour (n := @@NF@@) (N := @@rows@@) (by norm_num) pathTableRow
      (fun i => hostDenominator (pathFunction i)) pathLead pathCoefficient :=
  .ofRowValues (factors_ne_zero toFour_nhds toFour_ne hF₂) rows injective columns products

end QED.FourLoop.GroupV.@@NS@@

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ValueLimit
public import QED.FourLoop.SetOneC.PolarizationValueLongitudinal

/-!
# The rows of the polarization with a single closed electron loop

The 53 rows, sorted by their counterterms: 15 without counterterm, 12 with one `gaugeCt` and 12 with
one `fermionCt` of level `0`, 8 with two counterterms of level `0`, 4 with one counterterm of level
`1`, and 2 with a `photonCt` of level `2` (`rows_sum`, `counts`, `marks`). By `Nest.codes_quenched`
they correspond to the 53 graphs of group I(d).
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.OrderNine QED.OrderNine.Campaign QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof QED.GradedProof.VP2 QED.ChainProof.SetCPauli
open QED.OrderNine.VertexReduction QED.OrderNine.Campaign.Source
open QED.Numerical.Level QED.FourLoop.Shares QED.FourLoop.DressedLoop.PolarizationValue
open QED.ChainPilot.KS (Physical)
open scoped QED.TwoLoop.Enumeration

namespace QED.FourLoop.QuenchedLoop.Rows

noncomputable section

/-! ### The list -/

/-- The rows without counterterm. -/
def bareRows : List (Source.Entry 0 2 6 6) :=
  [itemP046, itemP044, itemP045, itemP047, itemP048, itemP049, itemP050, itemP051, itemP052,
    itemP053, itemP055, itemP056, itemP057, itemP058, itemP060]

/-- The rows with one `fermionCt` of level `0`. -/
def lineRows : List (Source.Entry 0 2 6 5) :=
  [itemP016, itemP014, itemP018, itemP020, itemP021, itemP024, itemP026, itemP029, itemP030,
    itemP034, itemP036, itemP035]

/-- The rows with one `gaugeCt` of level `0`. -/
def gaugeRows : List (Source.Entry 0 2 6 4) :=
  [itemP017, itemP019, itemP022, itemP023, itemP025, itemP031, itemP037, itemP038, itemP039,
    itemP040, itemP041, itemP042]

/-- The rows with two `fermionCt` of level `0`. -/
def lineLineRows : List (Source.Entry 0 2 6 4) := [itemP001, itemP003, itemP004]

/-- The rows with one `fermionCt` and one `gaugeCt` of level `0`. -/
def lineGaugeRows : List (Source.Entry 0 2 6 3) := [itemP005, itemP007, itemP009, itemP010]

/-- The row with two `gaugeCt` of level `0`. -/
def gaugeGaugeRows : List (Source.Entry 0 2 6 2) := [itemP011]

/-- The rows with one `fermionCt` of level `1`. -/
def lineOneRows : List (Source.Entry 0 2 6 3) := [itemP002, itemP006]

/-- The rows with one `gaugeCt` of level `1`. -/
def gaugeOneRows : List (Source.Entry 0 2 6 2) := [itemP008, itemP012]

/-- The rows with a `photonCt` of level `2`. -/
def photonRows : List (Source.Entry 0 2 6 1) := [itemP064, itemP063]

/-- The rows in the order of the table. -/
def tableRows : ∀ N, List (Source.Entry 0 2 6 N)
  | 1 => [itemP064, itemP063]
  | 2 => [itemP008, itemP011, itemP012]
  | 3 => [itemP002, itemP007, itemP005, itemP006, itemP009, itemP010]
  | 4 => [itemP017, itemP019, itemP001, itemP022, itemP023, itemP025, itemP031, itemP037, itemP038,
    itemP039, itemP003, itemP004, itemP040, itemP041, itemP042]
  | 5 => [itemP016, itemP014, itemP018, itemP020, itemP021, itemP024, itemP026, itemP029, itemP030,
    itemP034, itemP036, itemP035]
  | 6 => [itemP046, itemP044, itemP045, itemP047, itemP048, itemP049, itemP050, itemP051, itemP052,
    itemP053, itemP055, itemP056, itemP057, itemP058, itemP060]
  | _ => []

theorem table_rows (n : ℕ) (hn : n < 7) : Nest.quenchedRows n = tableRows n := by
  interval_cases n
  · rfl
  · have h : ((Pi.table.rows 1).map fun e => decide (IsQuenchedPolarization e.rep)) =
        [true, true] := by
      decide +kernel
    rw [Nest.quenchedRows, graded, pick_eq, h]
    rfl
  · have h : ((Pi.table.rows 2).map fun e => decide (IsQuenchedPolarization e.rep)) =
        [true, true, true] := by
      decide +kernel
    rw [Nest.quenchedRows, graded, pick_eq, h]
    rfl
  · have h : ((Pi.table.rows 3).map fun e => decide (IsQuenchedPolarization e.rep)) =
        [true, true, true, true, true, true] := by
      decide +kernel
    rw [Nest.quenchedRows, graded, pick_eq, h]
    rfl
  · have h : ((Pi.table.rows 4).map fun e => decide (IsQuenchedPolarization e.rep)) =
        [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
        := by
      decide +kernel
    rw [Nest.quenchedRows, graded, pick_eq, h]
    rfl
  · have h : ((Pi.table.rows 5).map fun e => decide (IsQuenchedPolarization e.rep)) =
        [true, false, true, false, true, true, true, true, true, false, false, true, true, false,
        false, true, true, true] := by
      decide +kernel
    rw [Nest.quenchedRows, graded, pick_eq, h]
    rfl
  · have h : ((Pi.table.rows 6).map fun e => decide (IsQuenchedPolarization e.rep)) =
        [true, false, true, true, true, true, true, false, false, true, true, true, true, false,
        true, true, true, true, false, true] := by
      decide +kernel
    rw [Nest.quenchedRows, graded, pick_eq, h]
    rfl

/-- **The sum over the rows, by their counterterms.** -/
theorem rows_sum (f : ∀ {N : ℕ}, Source.Entry 0 2 6 N → ℂ) :
    ∑ N ∈ Finset.range 7, ((Nest.quenchedRows N).map f).sum =
      (bareRows.map f).sum + ((gaugeRows.map f).sum + (lineRows.map f).sum) +
        ((gaugeGaugeRows.map f).sum + (lineGaugeRows.map f).sum + (lineLineRows.map f).sum) +
          ((gaugeOneRows.map f).sum + (lineOneRows.map f).sum) + (photonRows.map f).sum := by
  rw [Finset.sum_congr rfl fun N hN => by rw [table_rows N (Finset.mem_range.mp hN)]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tableRows, bareRows, gaugeRows, lineRows,
    gaugeGaugeRows, lineGaugeRows, lineLineRows, gaugeOneRows, lineOneRows, photonRows,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **The numbers of rows.** -/
theorem counts : bareRows.length = 15 ∧ gaugeRows.length = 12 ∧ lineRows.length = 12 ∧
    gaugeGaugeRows.length + lineGaugeRows.length + lineLineRows.length = 8 ∧
    gaugeOneRows.length + lineOneRows.length = 4 ∧ photonRows.length = 2 ∧
    ((List.range 7).map fun n => (tableRows n).length).sum = 53 := by
  decide

/-- The counterterms of the rows, with their levels. -/
theorem marks :
    (∀ e ∈ bareRows, labels e.grad = [] ∧ ∀ t, e.kinds t = .gauge) ∧
    (∀ e ∈ gaugeRows, labels e.grad = [0] ∧ ∀ t, e.kinds t = .gauge ∨ e.kinds t = .gaugeCt) ∧
    (∀ e ∈ lineRows, labels e.grad = [] ∧ (∀ t, e.grad t = 0) ∧
      ∃ t, ∀ u, e.kinds u = if u = t then .fermionCt else .gauge) ∧
    (∀ e ∈ gaugeGaugeRows, labels e.grad = [0, 0]) ∧
    (∀ e ∈ lineGaugeRows, labels e.grad = [0] ∧ (∀ t, e.grad t = 0) ∧
      ∃ t, e.kinds t = .fermionCt) ∧
    (∀ e ∈ lineLineRows, labels e.grad = [] ∧ (∀ t, e.grad t = 0) ∧
      ∃ t u, t ≠ u ∧ e.kinds t = .fermionCt ∧ e.kinds u = .fermionCt) ∧
    (∀ e ∈ gaugeOneRows, labels e.grad = [1]) ∧
    (∀ e ∈ lineOneRows, (∀ t, e.grad t = 1) ∧ ∃ t, e.kinds t = .fermionCt) ∧
    (∀ e ∈ photonRows, (∀ t, e.grad t = 2) ∧ ∀ t, e.kinds t = .photonCt) := by
  decide +kernel

end

end QED.FourLoop.QuenchedLoop.Rows

end

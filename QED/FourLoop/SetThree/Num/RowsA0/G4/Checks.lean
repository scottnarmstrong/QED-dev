/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.RowsA0.G4.Data
public import QED.FourLoop.SetThree.Num.RowsA0.G4.Link
public import QED.FourLoop.SetThree.Num.CutRow
public import QED.FourLoop.SetThree.Num.Exist
public import QED.FourLoop.SetThree.Num.PoleAll.Sector0

/-!
# The rows of the matrix are relations between the values of the sector

Generated file. Finite checks, by evaluation in the kernel: the templates are moves of the loop
momenta or symmetries, the rows lie in the sector 0, the listed zeros are vanishing sectors, and the
labels of the columns have poles of order at most 3 at `d = 4`.
-/

@[expose] public section

open Filter Topology
open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.FourLoop.SetThree.Num.PoleAll
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.RowsA0.G4

theorem small_shift : smallOk ⟨64, 48, 2, 1, 1⟩ 1 9 (rels.map shiftTerm) codes rows [] 0 255 0 12
    18 1931 = true := by
  decide +kernel

theorem moves_ok : moves.all (relOk prob 0 (rels.map shiftTerm)) = true := by
  decide +kernel

theorem syms_ok : syms.all (symOk prob 0 (rels.map shiftTerm)) = true := by
  decide +kernel

theorem rows_ok : rows.all (rowOk (prob.sec 0).N moves syms) = true := by
  decide +kernel

theorem zeros_ok : zeroOk prob 0 zers zeros = true := by
  decide +kernel

/-- The values of the sector satisfy the relations of the rows. -/
theorem solves (d t : ℝ) (hd : 0 < d) (hd' : Irr d) (ht : 0 < t) :
    Solves rels zeros rows 30 1931 (secVal prob d t 0) (t : ℂ) ((d : ℂ) - 4) 1 :=
  solves_sector_cut (T := 12) (M := 18) hd hd' ht.le ((fams 0 (by norm_num)).fine hd' ht) rfl
    (by norm_num) small_shift moves_ok syms_ok rows_ok zeros_ok 1

/-- The check that a label is in the table of poles, with an order at most 3. -/
noncomputable def pole (κ : ℕ) : Bool := faces0.bound 0 κ 3

theorem pole_sound (T₀ : ℝ) (h0 : 0 < T₀) (κ : ℕ) (h : pole κ = true) :
    prob.PoleAt (toFour ×ˢ 𝓝 T₀) 3 κ :=
  isBigO0 h nhdsWithin_le_nhds (toFour_dims.mono fun _ => irr_of_dims) h0

theorem cols_pole : poleCols codes pole 0 (colsOf layers rest) = true := by
  decide +kernel

theorem labels_pole : poleTgt pole 0 (labels.map fun u => (u, []))
    (labels.map (packLab 0)) = true := by
  decide +kernel

end QED.FourLoop.SetThree.Num.RowsA0.G4

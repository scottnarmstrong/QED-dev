/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.CutPoleMask
public import QED.FourLoop.SetThree.Num.RowsC1.G5.Data
public import QED.FourLoop.SetThree.Num.RowsC1.G5.Link
public import QED.FourLoop.SetThree.Num.CutRow
public import QED.FourLoop.SetThree.Num.Exist
public import QED.FourLoop.SetThree.Num.PoleAll.Sector7

/-!
# The rows of the matrix are relations between the values of the sector

Generated file. Finite checks, by evaluation in the kernel: the templates are moves of the loop
momenta or symmetries, the rows lie in the sector 7, the listed zeros are vanishing sectors, and the
labels of the columns have poles of order at most 3 at `d = 4`.
-/

@[expose] public section

open Filter Topology
open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.FourLoop.SetThree.Num.PoleAll
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num.RowsC1.G5

theorem small_shift : smallOk ⟨64, 48, 2, 1, 1⟩ 2 9 (rels.map shiftTerm) codes rows [] 0 255 0 3
    50 12899 = true := by
  decide +kernel

theorem moves_ok : moves.all (relOk prob 7 (rels.map shiftTerm)) = true := by
  decide +kernel

theorem syms_ok : syms.all (symOk prob 7 (rels.map shiftTerm)) = true := by
  decide +kernel

theorem rows_ok : rows.all (rowOk (prob.sec 7).N moves syms) = true := by
  decide +kernel

theorem zeros_ok : zeroOk prob 7 zers zeros = true := by
  decide +kernel

/-- The values of the sector satisfy the relations of the rows. -/
theorem solves (d t : ℝ) (hd : 0 < d) (hd' : Irr d) (ht : 0 < t) :
    Solves rels zeros rows 53 12899 (secVal prob d t 7) (t : ℂ) ((d : ℂ) - 4) 1 :=
  solves_sector_cut (T := 3) (M := 50) hd hd' ht.le ((fams 7 (by norm_num)).fine hd' ht) rfl
    (by norm_num) small_shift moves_ok syms_ok rows_ok zeros_ok 1

/-- The check that a label is in the table of poles, with an order at most 3. -/
noncomputable def pole (κ : ℕ) : Bool := faces7.bound 7 κ 3

theorem pole_sound (T₀ : ℝ) (h0 : 0 < T₀) (κ : ℕ) (h : pole κ = true) :
    prob.PoleAt (toFour ×ˢ 𝓝 T₀) 3 κ :=
  isBigO7 h nhdsWithin_le_nhds (toFour_dims.mono fun _ => irr_of_dims) h0

theorem cols_pole : poleCols codes pole 7 (colsOf layers rest) = true :=
  poleCols_of_mask (m := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffa8dce00)
    (by decide +kernel) (by decide +kernel)

theorem labels_pole : poleTgt pole 7 (labels.map fun u => (u, []))
    (labels.map (packLab 7)) = true := by
  decide +kernel

end QED.FourLoop.SetThree.Num.RowsC1.G5

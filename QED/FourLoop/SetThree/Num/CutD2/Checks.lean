/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutD2.Data
public import QED.FourLoop.SetThree.Num.CutD2.Link

/-!
# The rows of the certificate are relations between the values of the sector

Finite checks, by evaluation in the kernel: the templates are moves of the loop momenta or
symmetries, the rows lie in the sector, and the listed zeros are vanishing sectors.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutD2

theorem small_shift : smallOk box 2 9 (rels.map shiftTerm) codes rows q 28 255 0 target.length
    masters.length 23030 = true := by
  decide +kernel

theorem moves_ok : moves.all (relOk prob 11 (rels.map shiftTerm)) = true := by
  decide +kernel

theorem syms_ok : syms.all (symOk prob 11 (rels.map shiftTerm)) = true := by
  decide +kernel

theorem rows_ok : rows.all (rowOk (prob.sec 11).N moves syms) = true := by
  decide +kernel

theorem zeros_ok : zeroOk prob 11 zers zeros = true := by
  decide +kernel

end QED.FourLoop.SetThree.Num.CutD2

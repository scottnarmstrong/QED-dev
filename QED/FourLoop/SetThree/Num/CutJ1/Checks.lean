/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutJ1.Data
public import QED.FourLoop.SetThree.Num.CutJ1.Link

/-!
# The rows of the certificate are relations between the values of the sector

Finite checks, by evaluation in the kernel: the templates are moves of the loop momenta or
symmetries, the rows lie in the sector, and the listed zeros are vanishing sectors.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num.CutJ1

theorem small_shift : smallOk box 1 9 (rels.map shiftTerm) codes rows q 16 255 0 target.length
    masters.length 4130 = true := by
  decide +kernel

theorem moves_ok : moves.all (relOk prob 22 (rels.map shiftTerm)) = true := by
  decide +kernel

theorem syms_ok : syms.all (symOk prob 22 (rels.map shiftTerm)) = true := by
  decide +kernel

theorem rows_ok : rows.all (rowOk (prob.sec 22).N moves syms) = true := by
  decide +kernel

theorem zeros_ok : zeroOk prob 22 zers zeros = true := by
  decide +kernel

end QED.FourLoop.SetThree.Num.CutJ1

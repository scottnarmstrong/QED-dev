/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3hT1Num
public import QED.ThreeLoopE.SetEMassFac
public import QED.ThreeLoopE.SetEOneLetter
public import QED.ThreeLoopE.SetEThmRF3hDat

/-!
# The kernel checks for the term `1` of the data of f3h

The numerator is a sum of two products of an inner and an outer numerator (`t1_num`). The symbols
are those of the massive one-loop block with the photon `2`, of the massive two-loop block with the
photons `0`, `1`, and of the helper block `t1H`, which has no lines and gives `1 / (α 1 + α 4)`.
-/

@[expose] public section

open QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.OneLetter

namespace QED.ChainProof.SetECrossMaj.F3h

/-- The momenta of the two electron lines of the outer block. -/
def t1q : List (ℤ × ℤ) := [(1, 0), (1, 1)]

/-- The first inner numerator. -/
def t1P0 : CPoly :=
  [([0, 0, 1, 1], -1), ([0, 0, 2, 3], -3), ([1, 0, 1, 1], 2), ([1, 0, 2, 3], 2)]

/-- The second inner numerator. -/
def t1P1 : CPoly :=
  [([0, 0, 1, 2], -8), ([0, 0, 2, 2], 4), ([0, 0, 2, 3], 24), ([0, 0, 3, 4], -4),
    ([1, 0, 1, 2], 16), ([1, 0, 2, 2], -8), ([1, 0, 2, 3], -40), ([1, 0, 3, 4], 12),
    ([2, 0, 2, 2], -4), ([2, 0, 2, 3], 16), ([2, 0, 3, 4], -8), ([3, 0, 2, 2], 8)]

/-! ### The numerator -/

/-- The helper block without lines: its symbol is `1 / (α 1 + α 4)`. -/
def t1H : Fac := ⟨[], [([0, 1], 1), ([0, 0, 0, 0, 1], 1)], [], [CPoly.one], []⟩

/-- The blocks and the atoms of the data in the symbols. -/
def t1C : Split :=
  ⟨3, 3, [Blk.fac 6 ⟨2, [5], true⟩, massTwoFac 6 0 1 t1q [3, 4], t1H], [],
    [(0, CPoly.var 13), (1, CPoly.mul (CPoly.var 5) (CPoly.var 13)), (2, CPoly.var 7),
      (3, CPoly.mul (CPoly.var 6) (CPoly.var 7)), (8, CPoly.var 8), (9, CPoly.var 11)], []⟩

/-- The atoms of the inner block in the symbols. -/
def t1I : List CPoly := [CPoly.var 0, CPoly.var 3, CPoly.var 7, CPoly.var 6]

/-- The atoms of the outer block in the symbols. -/
def t1O : List CPoly := [CPoly.var 13, CPoly.var 4, CPoly.var 5, [], [], CPoly.var 8, [], [],
  CPoly.var 11, [], CPoly.var 0]

/-- The term `1`. -/
noncomputable def t1X : ThmR.Term := SetEF3h.R.data.terms.getD 1 ⟨0, [], []⟩

theorem t1_reps : t1C.repsOK SetEF3h.R.data t1X = true := by decide +kernel

/-- **The numerator is a sum of two products.** -/
theorem t1_num : CPoly.eqvCode (t1C.numL SetEF3h.R.data t1X)
    (CPoly.rawMul (CPoly.rawSubst t1I t1P0) (CPoly.rawSubst t1O t1G0) ++
      CPoly.rawMul (CPoly.rawSubst t1I t1P1) (CPoly.rawSubst t1O t1G1)) = true := by
  decide +kernel

/-- **Control**: with one more monomial the check fails. -/
theorem t1_control : CPoly.eqvCode (t1C.numL SetEF3h.R.data t1X)
    (CPoly.rawMul (CPoly.rawSubst t1I (([], 1) :: t1P0)) (CPoly.rawSubst t1O t1G0) ++
      CPoly.rawMul (CPoly.rawSubst t1I t1P1) (CPoly.rawSubst t1O t1G1)) = false := by
  decide +kernel

theorem t1_uses : (t1P0.usesOnly [0, 2, 3] && t1P1.usesOnly [0, 2, 3] &&
    t1G0.usesOnly [0, 1, 2, 5, 8, 10] && t1G1.usesOnly [0, 1, 2, 5, 8, 10]) = true := by
  decide +kernel

/-- The first Symanzik polynomial of the outer block. -/
def t1u : CPoly := CPoly.add (CPoly.mul (CPoly.add (CPoly.var 0) (CPoly.var 3))
  (CPoly.add (CPoly.var 1) (CPoly.var 4))) (CPoly.mul (CPoly.var 1) (CPoly.var 4))

/-- The numerator of the atom `9`. -/
def t1n : CPoly := CPoly.add (CPoly.mul (CPoly.var 3) (CPoly.add (CPoly.var 1) (CPoly.var 4)))
  (CPoly.mul (CPoly.var 1) (CPoly.var 4))

theorem t1_ex : t1X.ex = [(6, 7), (18, 16), (19, 17)] := by decide +kernel

theorem t1_polys : (CPoly.eqv (SetEF3h.R.data.p t1X.u)
      (CPoly.mul t1u (CPoly.add (CPoly.var 2) (CPoly.var 5))) &&
    CPoly.eqv (SetEF3h.R.data.p 6) (CPoly.mul t1n t1n) &&
    CPoly.eqv (SetEF3h.R.data.p 7) (CPoly.mul t1u (CPoly.add (CPoly.var 1) (CPoly.var 4))) &&
    CPoly.eqv (SetEF3h.R.data.p 18) (CPoly.mul (CPoly.var 4) (CPoly.var 4)) &&
    CPoly.eqv (SetEF3h.R.data.p 16) (CPoly.add (CPoly.var 1) (CPoly.var 4)) &&
    CPoly.eqv (SetEF3h.R.data.p 19) (CPoly.mul (CPoly.var 5) (CPoly.var 5)) &&
    CPoly.eqv (SetEF3h.R.data.p 17) (CPoly.add (CPoly.var 2) (CPoly.var 5))) = true := by
  decide +kernel

theorem t1_syms : (CPoly.eqv ((t1C.fs.getD 1 default).syms.getD 0 [])
      (CPoly.add (CPoly.var 1) (CPoly.var 4)) &&
    CPoly.eqv ((t1C.fs.getD 1 default).syms.getD 3 []) t1n &&
    CPoly.eqv (t1C.fs.getD 1 default).U t1u) = true := by decide +kernel

end QED.ChainProof.SetECrossMaj.F3h

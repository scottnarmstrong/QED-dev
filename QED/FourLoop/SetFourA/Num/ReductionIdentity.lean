/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.ReductionDataRoot
public import QED.FourLoop.SetFourA.Num.ReductionDataAngle
public import QED.FourLoop.SetFourA.Num.ReductionDataRest

/-!
# The identities behind the reduction of the loop integrals

For each of the three sums `rootFun`, `angleFun`, `restFun` the difference between the numerator
and the certificate, as an expression. The tests in the files `ReductionCheck*` show that these
expressions are zero.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Reduction

open Expr

/-- The identity for the roots. -/
def rootId : Expr :=
  int 3 * eA * eGram ^ 2 * eCub ^ 2 * rootNum -
    int 256 * (divE 2 (fieldE xFieldRoot) (fieldE yFieldRoot) +
      baseSum (pieceE baseRoot0) (pieceE baseRoot1) (pieceE baseRoot2) (pieceE baseRoot3)
        (pieceE baseRoot4))

/-- The identity for the angle terms. -/
def angleId : Expr :=
  int 3 * eA * eGram ^ 2 * eCub * angleNum -
    int 256 * (divE 2 (fieldE xFieldAngle) (fieldE yFieldAngle) +
      baseSum (pieceE baseAngle0) (pieceE baseAngle1) (pieceE baseAngle2) (pieceE baseAngle3)
        (pieceE baseAngle4))

/-- The identity for the rational rest. -/
def restId : Expr :=
  int 3 * eA * restNum - int 256 * divE 2 (fieldE xFieldRest) (fieldE yFieldRest)

end QED.FourLoop.SetFourA.Num.Reduction

end

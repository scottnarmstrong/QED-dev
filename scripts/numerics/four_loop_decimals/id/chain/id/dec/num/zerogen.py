"""Writes Num/ZeroKnown.lean."""
import store
P='@W@/id/dec/num/'; O='@W@/repo/QED/FourLoop/SetOneD/Num/ZeroKnown.lean'; d=store.load(open(P+'zeroval.json','r'))
h=lambda x:('-' if x<0 else '')+(hex(abs(x)) if abs(x)>9 else str(abs(x))); L=lambda l:'[\n    '+',\n    '.join(map(h,l))+']'
open(O,'w').write('''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Data.Int.Notation

/-!
# The end `y = 0`: integers for the start value

The known coefficients of the thirty equations of `leadData` as integers, and the values of the
approximate solution of the first panel at `y = 1 / 32`, multiplied by `2 ^ 360`. The numbers are
written by a script. The file `ZeroValue` proves what they are.
-/

@[expose] public section
namespace QED.FourLoop.QuenchedLoop.Num.Zero

/-- The common denominator of the known coefficients. -/
def knownDen : Nat := %s

/-- The rational parts of the known coefficients. -/
def knownOne : List ℤ := %s

/-- The coefficients of `ζ(3)` in the known coefficients. -/
def knownZeta : List ℤ := %s

/-- The approximate values at `y = 1 / 32`. -/
def startInt : List ℤ := %s

end QED.FourLoop.QuenchedLoop.Num.Zero
end
'''%(h(d['Q']),L(d['nm'][0]),L(d['nm'][1]),L(d['zz'])))

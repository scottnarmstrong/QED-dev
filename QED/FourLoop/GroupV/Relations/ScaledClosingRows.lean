/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateFiles

/-!
# Closing rows of two tables with different common denominators

The multipliers of a file are integers over a common denominator of this file. A table of closing
rows has a common denominator of its own. `SameScaled` says that a chunk of closing rows of the file
is repeated in the table: the same labels, and the same rational numbers.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Relations.Stored

/-- The closing rows `c` of the file `F` with the denominator `p` are repeated as the chunk `c'` of
the table `J` with the denominator `q`: the same labels, and `digit / q` there is `digit / p`
here. -/
def SameScaled (N : ℕ) (digit : ℕ → ℕ → ℤ) (p q : ℤ) (F J : File) (c c' : ℕ) : Prop :=
  c' < NC ∧ (F.labs c).map (unp F.fam) = (J.labs c').map (unp J.fam) ∧
    ∀ r < 32, ∀ k < N + 5,
      p * digit ((dat J.T c').v.sel r) k = q * digit ((dat F.T c).v.sel r) k

end QED.FourLoop.GroupV.Relations.Stored

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3bSharpDefs
public meta import QED.ThreeLoopE.SetEF3bSharpDefs
public meta import QED.ThreeLoopE.SetEThmRElab

/-!
# The integrand of f3b in the loop momenta `k₁, k₂, p - k₂ - k₃`

`intg` is the integrand of `bLabels`, a packed polynomial in the scalar products, and the part
`mn_i` of `mn` is four times the Gaussian mean of its part `intg_i`, in the atoms of
`SetEF3b.R.data`. The computation is not trusted: everything that is used is checked by the kernel.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3b.R

open ThmR ThmR.El

run_cmd do
  let T ← Lean.Elab.Command.liftTermElabM (rdT (Lean.mkConst ``bLabels))
  let l (n : ℕ) (f : Fin n → ℤ) := (List.finRange n).map f
  let R := split 400 <| expn [[1, 0, 0], [0, 1, 0], [0, -1, -1]] [0, 0, 1] SetEF3b.bNuL
    ((List.finRange 9).map fun i => l 3 (SetEF3b.bLine i)) (l 9 SetEF3b.bExt) T
  let N := R.map fun p => num 4 [(6, 1), (7, 1), (8, 1), (0, 2), (1, -2), (2, 2), (3, 2),
    (4, -2), (5, 2)] (mean (.ofList p))
  addJoin `intg R
  addJoin `mn N

end QED.ThreeLoopE.SetEF3b.R

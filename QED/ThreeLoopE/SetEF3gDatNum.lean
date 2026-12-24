/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gSharpDefs
public meta import QED.ThreeLoopE.SetEF3gSharpDefs
public meta import QED.ThreeLoopE.SetEThmRElabS

/-!
# The integrand of the unsubtracted f3g term in parts

Literals computed at elaboration from `fgLabels`, in the loop momenta `k₁, k₂, k₁ + k₂ + k₃ - p`.
`intg` is the integrand, the join of the parts `intg_i`, and the join `nB` of the parts `nB_i`
contains four times the Gaussian means of the parts, in the atoms of the data of f3g. The last part
consists of all monomials of degree ten in the first two momenta alone; four times its mean is
`nB_i` with the rows `nS`, which contain the differences of covariances. The computation is not
trusted: the kernel checks these relations.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3g.R.Bare

open ThmR ThmR.El

run_cmd do
  let T ← Lean.Elab.Command.liftTermElabM (rdT (Lean.mkConst ``fgLabels))
  let l (n : ℕ) (f : Fin n → ℤ) := (List.finRange n).map f
  let L := (List.finRange 9).map fun i => l 3 (SetEF3g.fgLine i)
  let R := expn [[1, 0, 0], [0, 1, 0], [-1, -1, 1]] [0, 0, 1] SetEF3g.fgNuL L (l 9 SetEF3g.fgExt) T
  let sp (m : ℕ) : Bool := let k := mdeg m; k / 1024 == 0 && k % 32 + k / 32 == 10
  let ps := split 400 (R.filter fun m _ => !sp m) ++
    [((R.filter fun m _ => sp m).toList.mergeSort fun a b => a.1 ≤ b.1)]
  let v : List (ℕ × ℤ) :=
    [(12, -1), (13, 1), (14, -1), (6, 2), (7, -2), (8, -2), (9, 2), (10, -2), (11, 2)]
  let su (N : Pk) : Pk := part [3, 4, 6] 5 <| part [0, 1, 2, 5, 7, 8] 0 N
  let ms := ps.map fun p => mean (.ofList p)
  addJoin `intg ps
  addJoin `nB (ms.map fun N => let u := su N; num 4 v (N.filter fun k _ => !u.contains k))
  let u := su (ms.getLast!)
  let u := subst #[[], [], [], mulO [(V 3, 1)], mulO [(V 3, -1), (V 4, 1)], [],
    mulO [(V 3, 1), (V 4, -1), (V 6, 1)]] [3, 4, 6] u
  addLit `nS (num 4 [(0, 0), (0, 0), (0, 0), (6, 2), (15, 2), (0, 0), (16, 2), (0, 0), (0, 0)] u)

end QED.ThreeLoopE.SetEF3g.R.Bare

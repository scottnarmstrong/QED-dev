/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetF3bAos
public import QED.ChainProof.SetELetF3gAos
public meta import QED.ThreeLoopE.SetESplitElab
public meta import QED.ThreeLoopE.SetEMassBlock

/-!
# Numerators for the mass insertions of f3b and f3g

* `p0`, `p1`, `p2`: the primitives in the lines `0, 1, 2`.
* `wN`: the numerator `F3b.AosG0`, its mirror and `F3g.AosG0`, added.
* `uN`: the numerator with the powers `3, 3, 3` of the lines.

They are computed at elaboration and not trusted; `SetELetterV1a` checks them.
-/

public section

open QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj.V1a

run_cmd do
  let b ← Lean.Elab.Command.liftTermElabM (El.rdPoly (Lean.mkConst ``F3b.AosG0))
  let g ← Lean.Elab.Command.liftTermElabM (El.rdPoly (Lean.mkConst ``F3g.AosG0))
  let o : CPoly := [([], 1)]
  let add (p q : CPoly) : CPoly := El.comb o p o q
  let sc (c : ℤ) (p : CPoly) : CPoly := El.comb [([], c)] p [] []
  let mir (p : CPoly) : CPoly := p.map fun t =>
    ([2, 1, 0, 4, 3, 6, 5, 8, 7, 9, 10].map (t.1.getD · 0), t.2)
  let T := massTwoTab [(1, 0), (1, 1), (0, 1)]
  -- `x k ∂ₖ` of the product with the weight, plus the polynomial
  let ibp (k : ℕ) (p : CPoly) : CPoly :=
    (List.range 11).foldl (fun r i =>
      let dp : CPoly := p.filterMap fun t =>
        if t.1.getD i 0 == 0 then none else some (t.1.set i (t.1.getD i 0 - 1), t.2 * t.1.getD i 0)
      El.comb o r (T.datom k i) dp) (El.comb (add o (T.dlog k)) p [] [])
  let up (k : ℕ) (p : CPoly) : CPoly := add (ibp k p) (sc (-2) p)
  let b0 := up 0 b
  let g0 := up 0 g
  let b1 := up 1 b0
  let lit := ThmR.El.addList (α := List ℕ × ℤ) (k := 500)
  lit `p0 (sc (-2) (add b g))
  lit `p1 (add b0 (mir b0))
  lit `p2 (add g0 (sc (-2) (mir b)))
  lit `wN (add b (add (mir b) g))
  lit `uN (add (add b1 (mir b1)) (up 2 g0))

end QED.ChainProof.SetECrossMaj.V1a

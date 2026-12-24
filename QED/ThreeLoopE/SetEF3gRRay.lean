/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gRNum
public meta import QED.ThreeLoopE.SetEF3gRNum
public meta import QED.ThreeLoopE.SetEThmRElab

/-!
# The rays of f3g for Theorem R

`rays` is the list of the 196 rays with their tables, in parts `rays_0`, .., `rays_39` of at most
five rays. The theorems of this file are the checks that are cheap: sizes, orders of the polynomials
and atoms (F), and the margin.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3g.R

open ThmR ThmR.El

/-- The rays with their tables. -/
meta def raysD : List Ray :=
  ((rows 7 196 raysP).zip (rows 10 196 clsP)).map fun (v, c) =>
    mkRay dataS (v.map fun x => (x : ℤ) - 8) (((List.range 10).map fun k =>
      (List.range 10).filter fun i => c.getD i 0 == k + 1).filter (· != []))

run_cmd addList `rays 5 raysD

theorem wf : data.wfOK 7 = true := by decide +kernel

theorem len : (rays.all fun r => decide (r.v.length ≤ 7)) = true := by decide +kernel

theorem rayF : rays.all data.rayF = true := by decide +kernel

theorem marg : rays.all (data.margOK 1 8 3 128) = true := by decide +kernel

end QED.ThreeLoopE.SetEF3g.R

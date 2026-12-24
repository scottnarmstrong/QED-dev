/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gRRay
public import QED.ThreeLoopE.SetEThmRFastCone
public meta import QED.ThreeLoopE.SetEF3gRIdx
public meta import QED.ThreeLoopE.SetEF3gRRay
public meta import QED.ThreeLoopE.SetEThmRElabTree

/-!
# The tree and the cones of f3g for Theorem R

The tree has 22,852 leaves, in parts `tr_0`, .., `tr_34` of at most 1,000 leaves, with the paths
`pa_i`. The dual vectors of the leaves and the cones are computed at elaboration.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3g.R

open ThmR ThmR.El ThmR.Fast

run_cmd do
  let R := raysD
  let M := (R.map (tab dataS)).toArray
  let F := ((rows 7 (formsP.length / 7) formsP).map fun h => h.map fun x => (x : ℤ) - 4).toArray
  let ns := (shape.foldl (fun (s : List ℕ × List ℕ) x =>
    if x = 0 then (s.1, 0 :: s.2) else (s.1.tail, (s.1.headD 0 + 1) :: s.2)) (idx, [])).2.reverse
  let some (T, _, _, K, _) := (grow (R.map Ray.v).toArray M 10 F [] (List.range 196)).run
    (ns, missing, #[], {}) | throwError "no tree"
  addTree 1000 T
  addCones dataS R (K.toList.map (cone M 10))
  addLit `vs (R.map Ray.v)

/-- The rays of the cones. -/
noncomputable def cs : List (List ℕ) := conesP.map Prod.fst

/-- The cones, with the groups of terms. -/
noncomputable def cones : List Cone := conesP.map (mkCone grps)

end QED.ThreeLoopE.SetEF3g.R

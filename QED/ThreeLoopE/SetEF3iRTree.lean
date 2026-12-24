/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iRRay
public import QED.ThreeLoopE.SetEThmRFastCone
public meta import QED.ThreeLoopE.SetEF3iRIdx
public meta import QED.ThreeLoopE.SetEF3iRRay
public meta import QED.ThreeLoopE.SetEThmRElabTree

/-!
# The tree and the cones of f3i for Theorem R

The tree has 30,937 leaves, in parts `tr_0`, .., `tr_48` of at most 1,000 leaves, with the paths
`pa_i`. The dual vectors of the leaves and the 7,907 cones are computed at elaboration.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3i.R

open ThmR ThmR.El ThmR.Fast

run_cmd do
  let R := raysD
  let M := (R.map (tab dataS)).toArray
  let F := ((rows 7 (formsP.length / 7) formsP).map fun h => h.map fun x => (x : ℤ) - 12).toArray
  let ns := (shape.foldl (fun (s : List ℕ × List ℕ) x =>
    if x = 0 then (s.1, 0 :: s.2) else (s.1.tail, (s.1.headD 0 + 1) :: s.2)) (idx, [])).2.reverse
  let some (T, _, _, K, _) := (grow (R.map Ray.v).toArray M 12 F [] (List.range 240)).run
    (ns, missing, #[], {}) | throwError "no tree"
  addTree 1000 T
  addCones dataS R (K.toList.map (cone M 12))
  addLit `rvs (R.map Ray.v)

/-- The rays of the cones. -/
noncomputable def cs : List (List ℕ) := conesP.map Prod.fst

/-- The cones, with the groups of terms. -/
noncomputable def cones : List Cone := conesP.map (mkCone grps)

end QED.ThreeLoopE.SetEF3i.R

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.TargetSides
public import QED.FourLoop.LoopA.HeavyLink
public import QED.FourLoop.LoopA.SameList

/-!
# The target of the certificates is the light-by-light coefficient

* `targetAll_same`: the two parts of the target together are the combination `target` of the trace;
* `tendsto_own_target`: the own combination of a certificate for the two parts tends to `-48` times
  the light-by-light coefficient with one photon of the squared mass `T`.
-/

@[expose] public section

namespace QED.FourLoop.LoopA

open Filter Topology
open QED.FourLoop.LoopB QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopA.Families
open QED.FourLoop.SetThree.Num (toFour)

/-- **The two parts of the target are the combination of the trace.** -/
theorem targetAll_same : sameSide target targetAll = true := by decide +kernel

/-- **The limit of the own combination of a certificate for the target.** -/
theorem tendsto_own_target {q : OrdCert} (hb : q.c.b = 57) (hw : q.c.r.w.map Prod.fst = [58])
    {T : ℝ} (hT : 0 < T) : Tendsto (fun d : ℝ => OrdCert.own 57 targetSides q (d, T)) toFour
      (𝓝 (-(48 : ℕ) * heavyLbl T)) := by
  refine (tendsto_target hT).congr fun d => ?_
  rw [own_target hb hw, sideVal_eq_of_same targetAll_same]

end QED.FourLoop.LoopA

end

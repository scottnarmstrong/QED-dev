/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.MeanSound
public import QED.FourLoop.GroupV.Path.Sector
public import QED.FourLoop.GroupV.Path.MeanRelation
public import QED.FourLoop.GroupV.Path.MeanMove
public import QED.FourLoop.GroupV.Path.MeanZero

/-!
# The relations of a sector are true for the integrals

`relation_of_checkSource` gives the assumption `htrue` of `sector_right` from the test
`checkSource`.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.Path

open Filter Topology QED.DimReg QED.DimReg.GaussCert QED.Algebra.RatCert.Replay
open QED.DimReg.TwoLoopSESector (Irr)

/-- **The relations of a sector are true for the integrals.** The value of the label number `i` is
the integral with the key of the entry `i` of the table. -/
theorem relation_of_checkSource {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d)
    {T : ℕ → Template} {M : ℕ → MomentumChange} {Z : ℕ → ZeroSector}
    (hT : ∀ d z : ℝ, Irr d → 0 < d → 0 ≤ z → z < 1 → ∀ i, TemplateTrue (prob.packVal 14 d z) z
        ((d : ℂ) - 4) (T i))
    (hM : ∀ d z : ℝ, Irr d → 0 < d → 0 ≤ z → z < 1 → ∀ i, MomentumChangeTrue (prob.packVal 14 d z) z
        (M i))
    (hZ : ∀ d z : ℝ, Irr d → 0 < d → 0 ≤ z → z < 1 → ∀ i, ZeroSectorTrue (prob.packVal 14 d z)
        (Z i))
    {Tb : ℕ → Label} {r : Relation} {m : RelationSource} (hr : m.r = r) (h : checkSource T M Z m =
        true) (htb : ∀ u ∈ r.list, Tb u.2.2.id = u.2.2) :
    Gen l fun d z => ((r.rel id).map fun u => pv u.2 d z * prob.packVal 14 d z (Tb u.1).key).sum =
        0 := by
  subst hr
  refine ⟨∅, fun z h0 h1 _ => ?_⟩
  filter_upwards [hi, hl (lt_mem_nhds (by norm_num : (0 : ℝ) < 4))] with d hd h0d
  have h2 := checkSource_sound (prob.packVal 14 d z) z ((d : ℂ) - 4) T M Z (hT d z hd h0d h0.le h1)
      (hM d z hd h0d h0.le h1)
    (hZ d z hd h0d h0.le h1) m h
  rw [← h2, Relation.rel, List.map_map]
  refine congrArg _ (List.map_congr_left fun u hu => ?_)
  simp only [Function.comp_apply, id, htb u hu, pv, ShortPoly.eval_poly]

end QED.FourLoop.GroupV.Path

end

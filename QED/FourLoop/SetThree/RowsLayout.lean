/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.RowsTable

/-!
# The two ends of each photon in the tables of line graphs

`LineGraph.site a` is the vertex with the photon end `a`, and `LineGraph.pairs` lists the two
vertices of each photon. In the three tables every photon end is at exactly one vertex, the end
`(k, 0)` comes before the end `(k, 1)`, and the electron line after the vertex `j` is under the
photon `k` exactly if `j` is between the two (`three_layout`, `two_layout`, `self_layout`).
-/

@[expose] public section

namespace QED.FourLoop.Rows

namespace LineGraph

variable (x : LineGraph)

/-- The first vertex with the photon end `a`, and the last vertex if there is none. -/
def site (a : Option (Fin x.c × Fin 2)) : Fin (x.m + 1) :=
  ((List.finRange (x.m + 1)).find? fun i => decide ((x.step i).port = some a)).getD (Fin.last _)

/-- The two vertices of each photon. -/
def pairs : List (ℕ × ℕ) :=
  (List.finRange x.c).map fun k => ((x.site (some (k, 0))).val, (x.site (some (k, 1))).val)

/-- Every photon end is at its vertex `site` and at no other, the ends of a photon are in order, and
the photon `k` runs above the lines between its two ends. -/
def Laid : Prop :=
  (∀ (i : Fin (x.m + 1)) (a : Fin x.c × Fin 2),
    (x.step i).port = some (some a) ↔ i = x.site (some a)) ∧
  (∀ k, (x.site (some (k, 0))).val < (x.site (some (k, 1))).val) ∧
  (∀ (j : Fin x.m) k, x.under j k = true ↔
    (x.site (some (k, 0))).val ≤ j.val ∧ j.val < (x.site (some (k, 1))).val) ∧
  (x.step 0).port ≠ none

instance : Decidable x.Laid := by unfold Laid; infer_instance

/-- The external photon is at the vertex `probe` and at no other. -/
def Probed : Prop := ∀ i, (x.step i).port = some none ↔ i = x.probe

instance : Decidable x.Probed := by unfold Probed; infer_instance

end LineGraph

theorem three_layout : ∀ i, (graphThree i).Laid ∧ (graphThree i).Probed := by decide +kernel

theorem two_layout : ∀ i, (graphTwo i).Laid ∧ (graphTwo i).Probed := by decide +kernel

theorem self_layout : ∀ i, (graphSelf i).Laid ∧ ∀ j, ((graphSelf i).step j).port ≠ some none := by
  decide +kernel

end QED.FourLoop.Rows

end

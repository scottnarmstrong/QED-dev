/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Catalogue

/-!
# The magnetic moment of a sum of graphs
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open QED.ChainProof QED.ChainProof.Conj QED.ChainProof.GradedMirror
open QED.ChainProof.SetEFixed (EntryLim VertexFun)
open QED.OpenCatalogue.Routing (Soft)
open Filter Topology
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The magnetic moment of a sum of graphs is the sum of their magnetic moments. -/
theorem soft_list_sum {P : Params} {D : Ct} {Y : EntryValues} {L : List (CatalogueEntry 1)}
    (hy : IsMomentOf P D L Y) :
    Soft P.m (L.map (entryVertex P D)).sum (L.map Y).sum := by
  have h : Soft P.m (∑ i : Fin L.length, entryVertex P D (L.get i))
      (∑ i : Fin L.length, Y (L.get i)) := by
    simpa only [← Finset.sum_apply] using
      (Soft.sum (Y := fun i : Fin L.length => entryVertex P D (L.get i))
        (fun i => hy _ (List.get_mem L i)))
  simpa only [← List.sum_ofFn, List.get_eq_getElem, List.ofFn_getElem_eq_map] using h

end

end QED.FourLoop.GroupV.Link

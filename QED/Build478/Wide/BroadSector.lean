/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Wide.UACert
public import QED.FourLoop.GroupV.Path.HighSeed

/-!
# Sector results using the wider certified momentum changes
-/

@[expose] public section
namespace QED.FourLoop.GroupV.Path.FastB

open QED.Algebra.RatCert.Replay
open QED.FourLoop.GroupV.Path.FormC.UpperA.Wide

/-- Accepted wider sources give true relations at the path. -/
theorem broadTrue {l : Filter ℝ} {F : Nat → Factor} {t : Nat → Template}
    {m : Nat → MomentumChange} {q : Nat → ZeroSector} {t' : Nat → Template}
    {m' : Nat → MomentumChange} {q' : Nat → ZeroSector} {Q : List (List RelationSource)}
    {wide : Bool} {limit : Nat} (ha : PathAssumptions l F t' m' q') (hs : uTrueSources limit t m q)
    (h : every (ucheckSourceWithSlots wide limit t m q) Q = true) {u : RelationSource}
    (hu : u ∈ Q.flatten) :
    RelationTrue l u.r :=
  fun _ htb => urelation_of_checkSource ha.le ha.irr hs.relation hs.change hs.zero rfl
    (every_of_mem h u hu) htb

/-- Wider source checks and the sector tests determine the exported values. -/
theorem broadResult {F : Nat → Factor} {t : Nat → Template} {m : Nat → MomentumChange}
    {q : Nat → ZeroSector} {t' : Nat → Template} {m' : Nat → MomentumChange}
    {q' : Nat → ZeroSector} {P : Nat → PackParams} {G : Nat} {T : Nat → Nat}
    {a b : Nat} {R : List (List Relation)} {S : List (List StoredLabel)}
    {Q : List (List RelationSource)} {N M : Nat} {Tb : Nat → Label} {B : List RelationBlock}
    {X Y : List (Nat × StoredValue)} {wide : Bool} {limit : Nat}
    (h : SectorTest F t' m' q' P G T a b R [] S)
    (he : EliminationTest N M Tb R B) (hl : LinkTest N M Tb R Q S X Y)
    (hs : uTrueSources limit t m q) (ht : every (ucheckSourceWithSlots wide limit t m q) Q = true) :
    SectorResult F t' m' q' X Y :=
  h.result_of_relations he hl.toLabelTest fun _ ha r hr => by
    rw [hl.sources, ← List.map_flatten] at hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
    exact broadTrue ha hs ht hu

/-- Wider and high-seed source checks together determine the exported values. -/
theorem broadResultHigh {F : Nat → Factor} {t : Nat → Template} {m : Nat → MomentumChange}
    {q : Nat → ZeroSector} {t' : Nat → Template} {m' : Nat → MomentumChange}
    {q' : Nat → ZeroSector} {P : Nat → PackParams} {G : Nat} {T : Nat → Nat}
    {a b : Nat} {R : List (List Relation)} {S : List (List StoredLabel)}
    {Q : List (List RelationSource)} {N M : Nat} {Tb : Nat → Label} {B : List RelationBlock}
    {X Y : List (Nat × StoredValue)} {U : List RelationSource} {O : List (Nat × Nat)} {J : List Nat}
    {wide : Bool} {limit : Nat}
    (h : SectorTest F t' m' q' P G T a b R [] S)
    (he : EliminationTest N M Tb R B) (hl : HighLinkTest N M Tb R Q U O J S X Y)
    (hs : uTrueSources limit t m q) (ht : every (ucheckSourceWithSlots wide limit t m q) Q = true) :
    SectorResult F t' m' q' X Y :=
  h.result_of_relations he hl.toLabelTest fun l ha r hr => by
    rw [hl.sources] at hr
    rcases mem_insertAt hr with hr | hr
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
      obtain ⟨o, ho⟩ := checkHighSources_mem hl.high u hu
      exact relationTrue_of_checkHighSource ha.le ha.irr ho
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
      exact broadTrue ha hs ht hu

end QED.FourLoop.GroupV.Path.FastB
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenPatterns
import QED.WickModel.ThreePointClassificationBasic

/-!
# Matching the 518 bare Wick terms with the 74 orientations and seven slots
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open Families OpenPilot OpenPilot.Examples
variable {R : RepC 9} {a : Index}

structure Match (R : RepC 9) (a : Index) : Prop where
  hr : R ∈ entries 9 9
  ha : a ∈ Index.catalogue
  word : Families.key R = a.key

namespace Match

open QED.TwoLoop.LoopBound

variable (m : Match R a)
include m

theorem std : Standard R.rep := standard_of_entry (n:=8) (by decide) R m.hr

theorem gauge : ∀ v, R.kinds v = .gauge := nine_gauges m.hr

theorem grade : R.grad = fun _ => 0 := by
  funext v
  exact (v.2 (m.gauge v.1)).elim

theorem ok : a.correct := Index.correct_of_mem m.ha

theorem slots (v : Fin 9) : 0 < (R.kinds v).photonSlots := by
  rw [m.gauge]
  exact one_pos

def port (v : Fin 9) : Wick.PhotonSlot R.kinds := ⟨v,⟨0,m.slots _⟩⟩

theorem read (v : Fin 9) :
    a.key[v.val]? = some (Sum.elim (fun _ => 9) (fun s => s.1.val)
      (R.rep.1.2 (.inr (m.port v)))) := by
  rw [← m.word,Families.key]
  have hu : (List.finRange 9)[v.val]? = some v := by
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  rw [List.getElem?_map,hu,Option.map_some,readAt,dite_eq_left (m.slots v)]
  rfl

theorem probe : m.std.x0.1 = a.probe := by
  have he := m.ok.1
  rw [m.read] at he
  rcases h : R.rep.1.2 (.inr (m.port a.probe)) with i|b
  · rw [Subsingleton.elim i 0] at h
    have hi := Sum.inr_injective (R.rep.1.2.injective (m.std.ext_in.trans h.symm))
    exact congrArg Sigma.fst hi
  · rw [h] at he
    have hh : b.1.val = 9 := Option.some.inj he
    omega

theorem image (j : Fin 4) :
    R.rep.1.2 (.inr (m.port (a.beginAt j))) = .inr (m.port (a.endAt j)) := by
  have he := (m.ok.2.1 j).2.2.2.1
  rw [m.read] at he
  rcases h : R.rep.1.2 (.inr (m.port (a.beginAt j))) with i|b
  · rw [h] at he
    have hh : 9 = (a.endAt j).val := Option.some.inj he
    omega
  · rw [h] at he
    have hh : b.1.val = (a.endAt j).val := Option.some.inj he
    exact congrArg Sum.inr (m.std.slot_inj (Fin.ext hh))

def phot (j : Fin 4) : PhotonLine R.rep :=
  ⟨m.port (a.beginAt j),m.port (a.endAt j),m.image j,by
    have hl := (m.ok.2.1 j).1
    simp only [Wick.photonKey,port]
    omega⟩

theorem phot_tail (j : Fin 4) : (m.phot j).1.1 = a.beginAt j := rfl

theorem phot_head (j : Fin 4) : (m.phot j).head.1 = a.endAt j := by
  have hh : (m.phot j).head = m.port (a.endAt j) :=
    Sum.inr_injective ((apply_inr_photonLine (m.phot j)).symm.trans (m.image j))
  rw [hh]
  rfl

theorem numbered : Function.Bijective m.phot := by
  constructor
  · intro i j he
    have ha := (m.ok.2.1 i).2.1
    have hb := (m.ok.2.1 j).2.1
    rw [← m.phot_tail i,he,m.phot_tail,hb] at ha
    exact ha.symm
  · intro g
    rcases m.ok.2.2.1 g.1.1 with e|⟨j,e|e⟩
    · exact (m.std.tail_ne g (m.std.slot_inj (e.trans m.probe.symm))).elim
    · exact ⟨j,Subtype.ext (m.std.slot_inj ((m.phot_tail _).trans e.symm))⟩
    · exact (m.std.separates g (m.phot j) (e.trans (m.phot_head j).symm)).elim

def labels : Fin 4 ≃ PhotonLine R.rep := Equiv.ofBijective _ m.numbered

theorem marked : Marked m.labels a.tag :=
  ⟨fun j => (m.ok.2.1 j).2.1, fun j => by
    change a.tag (m.phot j).head.1 = j
    rw [m.phot_head]
    exact (m.ok.2.1 j).2.2.1⟩

def data : OpenData R.rep 4 := m.std.layout m.labels m.marked

theorem four : loopCount R.rep = 4 := (m.std.routing m.labels).count

end Match

end
end QED.OpenCatalogue.Routing
end

/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenOrderNine
import QED.WickModel.ThreePointClassificationBasic

/-!
# Routing and the order along which to multiply Dirac matrices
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
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

structure Marked (d : Fin L ≃ PhotonLine C) (tag : Fin (n+1) → Fin L) : Prop where
  first : ∀ j, tag (d j).1.1 = j
  second : ∀ j, tag (d j).head.1 = j

namespace Standard
variable (h : Standard C) (d : Fin L ≃ PhotonLine C)

include h

theorem tail_ne (g : PhotonLine C) : g.1 ≠ h.x0 := by
  intro e
  have he := apply_inr_photonLine g
  rw [e,h.ext_in] at he
  cases he

theorem head_ne (g : PhotonLine C) : g.head ≠ h.x0 := by
  intro e
  have he := apply_inr_head g
  rw [e,h.ext_in] at he
  cases he

theorem coverage (a : Wick.PhotonSlot κ) :
    a = h.x0 ∨ ∃ c, a = (d c).1 ∨ a = (d c).head := by
  rcases he : C.1.2 (.inr a) with i|b
  · rw [Subsingleton.elim i 0] at he
    exact .inl (Sum.inr_injective (C.1.2.injective (he.trans h.ext_in.symm)))
  have hn : a ≠ b := by
    rintro rfl
    exact (C.2 _).2 he
  refine .inr ⟨d.symm (photonLineOfPair he hn),?_⟩
  rw [d.apply_symm_apply]
  rcases photonLineOfPair_spec he hn with hu|hu
  · exact .inl hu.1.symm
  · exact .inr hu.2.symm

theorem separates (a b : PhotonLine C) : a.1.1 ≠ b.head.1 := by
  intro e
  have ha : a.1 = b.head := h.slot_inj e
  have hb := apply_inr_photonLine a
  rw [ha,apply_inr_head] at hb
  have he := Sum.inr_injective hb
  have hu := h.ordered a
  rw [ha,← he] at hu
  exact lt_asymm hu (h.ordered b)

theorem numbering_exists (hl : 0 < L) : ∃ tag, Marked d tag := by
  let tests := fun (v : Fin (n+1)) (j : Fin L) => (d j).1.1 = v ∨ (d j).head.1 = v
  have hu (v) : ∃ k : Fin L, ∀ j, tests v j → k = j := by
    by_cases hv : ∃ i, tests v i
    · obtain ⟨i,hi⟩ := hv
      refine ⟨i,fun j hj => d.injective ?_⟩
      rcases hi with hi|hi <;> rcases hj with hj|hj
      · exact Subtype.ext (h.slot_inj (hi.trans hj.symm))
      · exact (h.separates _ _ (hi.trans hj.symm)).elim
      · exact (h.separates _ _ (hj.trans hi.symm)).elim
      · have he := h.slot_inj (hi.trans hj.symm)
        have hm := apply_inr_head (d i)
        rw [show (d i).head = (d j).head from he,apply_inr_head] at hm
        exact Subtype.ext (Sum.inr_injective hm.symm)
    exact ⟨⟨0,hl⟩,fun j hj => (hv ⟨j,hj⟩).elim⟩
  choose a ha using hu
  exact ⟨a,fun j => ha _ _ (.inl rfl),fun j => ha _ _ (.inr rfl)⟩

def layout {tag : Fin (n+1) → Fin L} (hm : Marked d tag) : OpenData C L where
  ord := Fin.revPerm
  line i := h.strand i.rev
  phot := d
  x0 := h.x0
  tag := tag
  hκ := h.hk
  h0 := by simpa using h.end_kind
  hcyc := h.cyc
  hline := h.bij.comp (Fin.revPerm (n:=n)).bijective
  hhead i := by simp [h.head_at,Fin.rev_succ]
  htail i := by simp [h.tail_at,Fin.rev_castSucc]
  hout t := by simpa using h.end_out t
  hin t := by simpa using h.end_in t
  hphot := d.bijective
  hx0 := h.at_x0
  hslot _ ha := h.slot_inj ha
  htail' c := ⟨h.tail_ne _,hm.first c⟩
  hhead' c := ⟨h.head_ne _,hm.second c⟩
  hcov := h.coverage d

end Standard

end
end QED.OpenCatalogue.Routing
end

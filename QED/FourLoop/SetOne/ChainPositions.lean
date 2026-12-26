/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted the photon-slot coverage argument from QED/ChainProof/QuickOrder.lean.
-/
module

public import QED.FourLoop.SetOne.ChainGrading
public import QED.ChainProof.EnumClassify
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# Uniform classification of chains by a ternary word

Read a chain witness as a bijection from positions to photon slots. Every
vertex has exactly one slot numbered zero. Matching these slots recovers
the only possible relabelling, without searching permutations.
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.EG4 QED.TwoLoop.Relabel

namespace QED.ChainPilot.Words

variable {N M n : ℕ} {κ : Fin N → Wick.VertexKind} {κ' : Fin M → Wick.VertexKind}
  {C : Contraction 1 1 κ} {C' : Contraction 1 1 κ'}
  {W : ChainWitness n κ} {W' : ChainWitness n κ'}

abbrev Pos (n : ℕ) := Fin 3 ⊕ (Fin n × Bool)

def slot (W : ChainWitness n κ) : Pos n → Wick.PhotonSlot κ
  | .inl j => ![W.src 0, W.sb, W.dst (Fin.last n)] j
  | .inr (i,false) => W.dst i.castSucc
  | .inr (i,true) => W.src i.succ

/-- 0 means a bubble. 1 or 2 indicates which slot of a counterterm faces the first end. -/
def letter (d s : Wick.PhotonSlot κ) : Fin 3 :=
  if d.2.val = 1 then 2 else if s.2.val = 1 then 1 else 0

def code (W : ChainWitness n κ) : Fin n → Fin 3 :=
  fun i => letter (W.dst i.castSucc) (W.src i.succ)

theorem slot_bij (h : ChainBody n C W) : Function.Bijective (slot W) := by
  have ht := (isVPChain_iff n C).mpr ⟨W,h⟩
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro s
    rcases h.exh s.1 with e | e | e | ⟨i,e|e⟩
    · refine ⟨.inl 0, ps_eq_of_gauge (h.src0.trans e.symm) ?_⟩
      change κ (W.src 0).1 = _
      rw [h.src0]; exact h.ka
    · refine ⟨.inl 1, ps_eq_of_gauge (h.sbv.trans e.symm) ?_⟩
      change κ W.sb.1 = _
      rw [h.sbv]; exact h.kb
    · refine ⟨.inl 2, ps_eq_of_gauge (h.dstn.trans e.symm) ?_⟩
      change κ (W.dst (Fin.last n)).1 = _
      rw [h.dstn]; exact h.kc
    · rcases h.ins i with ⟨g1,-⟩ | ⟨hct,heq,hne⟩
      · exact ⟨.inr (i,false), ps_eq_of_gauge e.symm g1⟩
      · rcases ps_eq_or_of_photonCt (x := W.dst i.castSucc) (y := W.src i.succ) e.symm
          (heq.trans e.symm) (Ne.symm hne) (e ▸ hct) with hx | hy
        · exact ⟨.inr (i,false),hx.symm⟩
        · exact ⟨.inr (i,true),hy.symm⟩
    · rcases h.ins i with ⟨-,g2,-⟩ | ⟨hct,heq,hne⟩
      · exact ⟨.inr (i,true), ps_eq_of_gauge e.symm g2⟩
      · rcases ps_eq_or_of_photonCt (x := W.dst i.castSucc) (y := W.src i.succ)
          (heq.symm.trans e.symm) e.symm (Ne.symm hne) (by rw [e,heq]; exact hct) with hx | hy
        · exact ⟨.inr (i,false),hx.symm⟩
        · exact ⟨.inr (i,true),hy.symm⟩
  · have ho := ChainProof.Quick.order_sum_of_isVPChain ht
    have hk : ∑ t, (κ t).photonSlots = ∑ t, (κ t).order := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases kind_of_isVPChain ht t with e | e <;> rw [e] <;> rfl
    simp [Pos, Wick.PhotonSlot, Fintype.card_sigma, hk, ho]
    omega

theorem pos_slots (h : ChainBody n C W) (t : Fin N) : 0 < (κ t).photonSlots := by
  rcases kind_of_isVPChain ((isVPChain_iff n C).mpr ⟨_,h⟩) t with e | e <;>
    rw [e] <;> decide

theorem encoding {d s : Wick.PhotonSlot κ} (h : InsClause C d s) :
    (letter d s = 0 ∧ κ d.1 = .gauge ∧ κ s.1 = .gauge ∧ d.2.val = 0 ∧ s.2.val = 0) ∨
    (letter d s = 1 ∧ κ d.1 = .photonCt ∧ s.1 = d.1 ∧ d.2.val = 0 ∧ s.2.val = 1) ∨
    (letter d s = 2 ∧ κ d.1 = .photonCt ∧ s.1 = d.1 ∧ d.2.val = 1 ∧ s.2.val = 0) := by
  rcases h with ⟨hd,hs,-⟩ | ⟨hd,he,hne⟩
  · have a := ps_val_eq_zero_of_gauge d hd
    have b := ps_val_eq_zero_of_gauge s hs
    exact Or.inl ⟨by simp [letter,a,b], hd,hs,a,b⟩
  · have a := ps_val_lt_two_of_photonCt d hd
    have b := ps_val_lt_two_of_photonCt s (he ▸ hd)
    have hh : s.2.val ≠ d.2.val := fun h => hne (ps_ext he h)
    rcases (by omega : (d.2.val = 0 ∧ s.2.val = 1) ∨ (d.2.val = 1 ∧ s.2.val = 0)) with
      ⟨u,v⟩|⟨u,v⟩
    · exact Or.inr (Or.inl ⟨by simp [letter,u,v],hd,he,u,v⟩)
    · exact Or.inr (Or.inr ⟨by simp [letter,u],hd,he,u,v⟩)

theorem match_ins {d s : Wick.PhotonSlot κ} {d' s' : Wick.PhotonSlot κ'}
    (h : InsClause C d s) (h' : InsClause C' d' s') (hc : letter d s = letter d' s') :
    d.2.val = d'.2.val ∧ s.2.val = s'.2.val ∧ κ d.1 = κ' d'.1 ∧ κ s.1 = κ' s'.1 ∧
    ∀ f : Fin N → Fin M, (d.2.val = 0 → f d.1 = d'.1) → (s.2.val = 0 → f s.1 = s'.1) →
      f d.1 = d'.1 ∧ f s.1 = s'.1 := by
  rcases encoding h with ⟨a,b,c,u,v⟩|⟨a,b,c,u,v⟩|⟨a,b,c,u,v⟩ <;>
    rcases encoding h' with ⟨a',b',c',u',v'⟩|⟨a',b',c',u',v'⟩|⟨a',b',c',u',v'⟩ <;>
      rw [a,a'] at hc <;> try contradiction
  · exact ⟨u.trans u'.symm, v.trans v'.symm, b.trans b'.symm, c.trans c'.symm,
      fun _ hd hs => ⟨hd u, hs v⟩⟩
  · exact ⟨u.trans u'.symm, v.trans v'.symm, b.trans b'.symm, by rw [c,c',b,b'],
      fun f hd _ => ⟨hd u, by rw [c,c',hd u]⟩⟩
  · refine ⟨u.trans u'.symm, v.trans v'.symm, b.trans b'.symm, by rw [c,c',b,b'], ?_⟩
    exact fun f _ hs => ⟨by rw [← c,← c',hs v],hs v⟩

theorem open_kind (h : ChainBody n C W) (j : Fin 3) :
    κ (slot W (.inl j)).1 = .gauge := by
  fin_cases j
  · change κ (W.src 0).1 = _
    rw [h.src0,h.ka]
  · change κ W.sb.1 = _
    rw [h.sbv,h.kb]
  · change κ (W.dst (Fin.last n)).1 = _
    rw [h.dstn,h.kc]

theorem fields (h : ChainBody n C W) (h' : ChainBody n C' W') (hc : code W = code W')
    (p : Pos n) : (slot W p).2.val = (slot W' p).2.val ∧
      κ (slot W p).1 = κ' (slot W' p).1 := by
  rcases p with j | ⟨i,_|_⟩
  · have a := open_kind h j
    have b := open_kind h' j
    exact ⟨(ps_val_eq_zero_of_gauge _ a).trans (ps_val_eq_zero_of_gauge _ b).symm, a.trans b.symm⟩
  · have a := match_ins (h.ins i) (h'.ins i) (congrFun hc i)
    exact ⟨a.1,a.2.2.1⟩
  · have a := match_ins (h.ins i) (h'.ins i) (congrFun hc i)
    exact ⟨a.2.1,a.2.2.2.1⟩


/-- Match vertices at the zero slot. The inverse comes from the same construction
with the two witnesses exchanged. -/
theorem match_zero (h : ChainBody n C W) (_h' : ChainBody n C' W') :
    ∃ f : Fin N → Fin M, ∀ p : Pos n,
      (slot W p).2.val = 0 → f (slot W p).1 = (slot W' p).1 := by
  let g := Equiv.ofBijective (slot W) (slot_bij h)
  let z (i : Fin N) : Wick.PhotonSlot κ := ⟨i, ⟨0, pos_slots h i⟩⟩
  refine ⟨fun i => (slot W' (g.symm (z i))).1, ?_⟩
  intro p hp
  have he : z (slot W p).1 = g p := ps_ext rfl hp.symm
  dsimp only
  rw [he, Equiv.symm_apply_apply]

theorem match_all (h : ChainBody n C W) (h' : ChainBody n C' W') (hc : code W = code W') :
    ∃ f : Fin N → Fin M, ∀ p : Pos n, f (slot W p).1 = (slot W' p).1 := by
  obtain ⟨f,hf⟩ := match_zero h h'
  refine ⟨f,?_⟩
  have hm := fun i => (match_ins (h.ins i) (h'.ins i) (congrFun hc i)).2.2.2.2 f
    (hf (.inr (i,false))) (hf (.inr (i,true)))
  rintro (j | ⟨i,_|_⟩)
  · exact hf _ (ps_val_eq_zero_of_gauge _ (open_kind h j))
  · exact (hm i).1
  · exact (hm i).2

theorem all_vertices (h : ChainBody n C W) (t : Fin N) :
    ∃ p : Pos n, (slot W p).1 = t := by
  obtain ⟨p,hp⟩ := (slot_bij h).2 ⟨t,⟨0,pos_slots h t⟩⟩
  exact ⟨p,congrArg Sigma.fst hp⟩

theorem equiv_of_code (h : ChainBody n C W) (h' : ChainBody n C' W') (hc : code W = code W') :
    ∃ e : Fin N ≃ Fin M, (∀ t, κ' (e t) = κ t) ∧ ∀ p, e (slot W p).1 = (slot W' p).1 := by
  obtain ⟨f,hf⟩ := match_all h h' hc
  obtain ⟨g,hg⟩ := match_all h' h hc.symm
  have h1 : Function.LeftInverse g f := by
    intro t
    obtain ⟨p,rfl⟩ := all_vertices h t
    rw [hf,hg]
  have h2 : Function.LeftInverse f g := by
    intro t
    obtain ⟨p,rfl⟩ := all_vertices h' t
    rw [hg,hf]
  refine ⟨⟨f,g,h1,h2⟩,?_,hf⟩
  intro t
  change κ' (f t) = κ t
  obtain ⟨p,rfl⟩ := all_vertices h t
  rw [hf]
  exact (fields h h' hc p).2.symm

theorem equal_size (h : ChainBody n C W) (h' : ChainBody n C' W')
    (hc : code W = code W') : N = M := by
  obtain ⟨e,_⟩ := equiv_of_code h h' hc
  simpa using Fintype.card_congr e

section EqualSize
variable {κ₂ : Fin N → Wick.VertexKind} {C₂ : Contraction 1 1 κ₂} {W₂ : ChainWitness n κ₂}

theorem iso (h : ChainBody n C W) (h' : ChainBody n C₂ W₂) (hc : code W = code W₂) :
    ∃ (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ₂ (π t) = κ t), relabelK π hκ C = C₂ := by
  obtain ⟨π,hκ,hp⟩ := equiv_of_code h h' hc
  have hd (i : Fin (n+1)) : π (W.dst i).1 = (W₂.dst i).1 ∧ (W.dst i).2.val = (W₂.dst i).2.val := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩|rfl
    · exact ⟨hp (.inr (j,false)),(fields h h' hc (.inr (j,false))).1⟩
    · exact ⟨hp (.inl 2),(fields h h' hc (.inl 2)).1⟩
  have hs (i : Fin (n+1)) : π (W.src i).1 = (W₂.src i).1 ∧ (W.src i).2.val = (W₂.src i).2.val := by
    rcases Fin.eq_zero_or_eq_succ i with rfl|⟨j,rfl⟩
    · exact ⟨hp (.inl 0),(fields h h' hc (.inl 0)).1⟩
    · exact ⟨hp (.inr (j,true)),(fields h h' hc (.inr (j,true))).1⟩
  have hsb : π W.sb.1 = W₂.sb.1 := hp (.inl 1)
  refine ⟨π,hκ,(h.relabelK π hκ W₂ ?_ ?_ ?_ hsb (fields h h' hc (.inl 1)).1
    (fun i => (hs i).1) (fun i => (hs i).2) (fun i => (hd i).1) (fun i => (hd i).2)).eq h'⟩
  · rw [← h.src0, ← h'.src0, (hs _).1]
  · rw [← h.sbv, ← h'.sbv, hsb]
  · rw [← h.dstn, ← h'.dstn, (hd _).1]

theorem code_map (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ₂ (π t) = κ t)
    (W : ChainWitness n κ) : code (W.map π hκ) = code W := rfl

theorem slot_map (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ₂ (π t) = κ t)
    (W : ChainWitness n κ) (p : Pos n) :
    (slot (W.map π hκ) p).1 = π (slot W p).1 := by
  rcases p with i | ⟨i,_|_⟩
  · fin_cases i <;> rfl
  · rfl
  · rfl

theorem faithful (h : ChainBody n C W) {π π' : Equiv.Perm (Fin N)}
    (hκ : ∀ t, κ₂ (π t) = κ t) (hκ' : ∀ t, κ₂ (π' t) = κ t)
    (he : relabelK π hκ C = relabelK π' hκ' C) : π = π' := by
  have hw := (h.relabelK_map π hκ).witness_eq (he ▸ h.relabelK_map π' hκ')
  ext t
  obtain ⟨p,rfl⟩ := all_vertices h t
  rw [← slot_map π hκ, ← slot_map π' hκ', hw]

end EqualSize
end QED.ChainPilot.Words

end

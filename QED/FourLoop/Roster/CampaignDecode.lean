/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignReach
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rooted code is a complete invariant for connected graded contractions
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {nf na N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

theorem unique_ext (hn : nf ≤ 1) (i j : Fin nf) : i = j := Fin.ext (by omega)

theorem inner_ext {A : Type} {σ τ : Equiv.Perm (Fin nf ⊕ A)} (hn : nf ≤ 1)
    (h : ∀ x, σ (.inr x) = τ (.inr x)) : σ = τ := by
  refine Equiv.ext ?_
  rintro (i|x)
  · obtain ⟨y,hy⟩ := τ.surjective (σ (.inl i))
    rcases y with j|x
    · rwa [unique_ext hn j i,eq_comm] at hy
    · rw [← h] at hy
      cases σ.injective hy
  · exact h x

theorem destination_inj (hn : nf ≤ 1) : Function.Injective (@destination nf N κ) := by
  rintro (i|x) (j|y) h
  · exact congrArg Sum.inl (unique_ext hn i j)
  · cases h
  · cases h
  · exact congrArg Sum.inr (Subtype.ext (List.cons.inj h).1)

theorem slot_small (s : Wick.PhotonSlot κ) : s.2.val < 2 :=
  s.2.isLt.trans_le (by cases κ s.1 <;> decide)

theorem portAt_inj (t : Fin N) : Function.Injective (@portAt na N κ t) := by
  rintro (i|x) (j|y) h
  · apply congrArg Sum.inl
    apply Fin.ext
    simp only [portAt,Sum.elim_inl] at h
    split_ifs at h <;> simp_all
  · simp only [portAt,Sum.elim_inl,Sum.elim_inr] at h
    split at h
    · cases h
    have hu := congrArg Prod.snd (List.cons.inj h).1
    dsimp at hu
    have := slot_small y
    omega
  · simp only [portAt,Sum.elim_inl,Sum.elim_inr] at h
    split at h
    · cases h
    have hu := congrArg Prod.snd (List.cons.inj h).1
    dsimp at hu
    have := slot_small x
    omega
  · have hh := (List.cons.inj h).1
    exact congrArg Sum.inr (ps_ext (congrArg Prod.fst hh) (congrArg Prod.snd hh))

variable [Rooted nf na]

theorem by_ports {D : Contraction nf na κ} (hc : ExternalsAttached C)
    (hf : ∀ i, forward C i = forward D i)
    (h₀ : ∀ i, contact C i 0 = contact D i 0)
    (h₁ : ∀ i, contact C i 1 = contact D i 1) : C = D := by
  have hn := Rooted.fermion (nf:=nf) (na:=na)
  have hp (s : Wick.PhotonSlot κ) : C.1.2 (.inr s) = D.1.2 (.inr s) := by
    have h : contact C s.1 s.2.val = contact D s.1 s.2.val := by
      have hv := slot_small s
      rcases show s.2.val = 0 ∨ s.2.val = 1 by omega with e|e
      · rw [e,h₀]
      · rw [e,h₁]
    rw [contact,contact,dite_eq_left s.2.isLt,dite_eq_left s.2.isLt] at h
    exact portAt_inj s.1 h
  refine Subtype.ext (Prod.ext (inner_ext hn fun x => ?_) (Equiv.ext fun s => ?_))
  · have h := hf x.1
    rw [forward,forward,dite_eq_right x.2,dite_eq_right x.2] at h
    exact destination_inj hn h
  rcases s with i|t
  · cases he : C.1.2 (.inl i) with
    | inl j => exact (hc.2 _ _ he).elim
    | inr y =>
      apply D.1.2.injective
      rw [← hp,← he,(C.2 _).1,(D.2 _).1]
  exact hp t

theorem aligned {D : Contraction nf na κ} {g u : Graded.Grading κ}
    (hc : IsOnePI C) (hv : visit D = visit C) (hs : signature C g = signature D u) :
    C = D ∧ g = u := by
  rw [signature,signature,hv] at hs
  have hh (t : Fin N) := List.map_inj_left.mp hs t (covers hc t)
  simp only [digit,Prod.mk.injEq] at hh
  have hi : Function.Injective (fun t => (visit C).idxOf t) :=
    fun _ _ => (List.idxOf_inj (covers hc _)).mp
  have hf := List.map_injective_iff.mpr hi
  have hp := List.map_injective_iff.mpr (hi.prodMap (Function.injective_id (α:=ℕ)))
  exact ⟨by_ports hc.1 (fun t => hf (hh t).2.2.1)
    (fun t => hp (hh t).2.2.2.1) (fun t => hp (hh t).2.2.2.2),
    OpenCatalogue.determined (funext fun t => (hh t).2.1)⟩

theorem identifies {D : Contraction nf na κ'} {g : Graded.Grading κ} {u : Graded.Grading κ'}
    (hc : IsOnePI C) (hd : IsOnePI D) :
    signature C g = signature D u ↔
      ∃ π : Equiv.Perm (Fin N), ∃ h : ∀ t, κ' (π t) = κ t,
        D = relabelK π h C ∧ u = gradMap π h g := by
  constructor
  · intro he
    have hl := (full hc).trans (full hd).symm
    let f (t : Fin N) := (visit D).get ⟨(visit C).idxOf t,
      hl ▸ List.idxOf_lt_length_iff.mpr (covers hc t)⟩
    have hf : Function.Injective f := by
      intro a b h
      exact (List.idxOf_inj (covers hc a)).mp
        (congrArg Fin.val ((visit_nodup D).get_inj_iff.mp h))
    let π := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩)
    have hv : (visit C).map π = visit D := by
      apply List.ext_get (by rw [List.length_map,hl])
      intro n hn hn'
      have hcn : n < (visit C).length := by rwa [List.length_map] at hn
      change ((visit C).map π)[n] = _
      rw [List.getElem_map]
      change f ((visit C).get ⟨n,hcn⟩) = _
      exact congrArg (visit D).get (Fin.ext (List.get_idxOf (visit_nodup C) _))
    have hk : ∀ t, κ' (π t) = κ t := by
      rw [signature,signature,← hv,List.map_map] at he
      exact fun t => (congrArg Prod.fst (List.map_inj_left.mp he t (covers hc t))).symm
    refine ⟨π,hk,aligned hd ((visit_relabel π hk C).trans hv) ?_⟩
    rw [signature_relabel,he]
  · rintro ⟨π,h,rfl,rfl⟩
    exact (signature_relabel π h C g).symm


end Campaign

end
end QED.OrderNine
end

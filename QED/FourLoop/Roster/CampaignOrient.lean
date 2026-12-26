/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignDecode
public import QED.TwoLoop.LoopBoundTwoExact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small one-particle irreducibility certificates by strongly connected orientations
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

namespace Orient

open Relation TwoLoop.LoopBound
variable {nf nA : ℕ} {D : Contraction nf nA κ}
variable (mask : ℕ)

def edge (f : Line D) :=
  if mask.testBit f.label then f.ends.swap else f.ends

def Valid (D : Contraction nf nA κ) (root : Fin N) (p q : Fin N → ℕ) : Prop :=
  ∀ t : Fin N, t = root ∨
    (∃ f : Line D, (edge mask f).2 = t ∧ p (edge mask f).1 < p t) ∧
    (∃ f : Line D, (edge mask f).1 = t ∧ q (edge mask f).2 < q t)

instance (D : Contraction nf nA κ) (root : Fin N) (p q : Fin N → ℕ) :
    Decidable (Valid mask D root p q) := by unfold Valid; infer_instance

variable {mask : ℕ} {root : Fin N} {p q : Fin N → ℕ}

theorem strong (h : Valid mask D root p q) (P : Fin N → Prop)
    (hp : ∀ f : Line D, P (edge mask f).1 → P (edge mask f).2)
    {u : Fin N} (hu : P u) (v : Fin N) : P v := by
  have hr : P root := by
    induction u using (measure q).wf.induction with
    | h t ih =>
      rcases h t with h|⟨_,f,hf,ht⟩
      · rwa [← h]
      · exact ih _ ht (hp f (hf ▸ hu))
  clear hu
  induction v using (measure p).wf.induction with
  | h t ih =>
    rcases h t with h|⟨⟨f,hf,ht⟩,_⟩
    · rwa [h]
    · exact hf ▸ hp f (ih _ ht)

theorem joins {S : Set (Line D)} {f : Line D} (mask : ℕ) (hf : f ∉ S) :
    WickModel.Joined D S (edge mask f).1 (edge mask f).2 := by
  refine ⟨f,hf,?_⟩
  unfold edge
  split
  · exact .inr rfl
  · exact .inl rfl

theorem connected (h : Valid mask D root p q) : VerticesConnected D := by
  intro u v
  exact strong h (ReflTransGen (WickModel.Joined D ∅) u)
    (fun f hu => hu.tail (joins mask (Set.notMem_empty f))) ReflTransGen.refl v

theorem circuit (h : Valid mask D root p q) (f : Line D) :
    ReflTransGen (WickModel.Joined D {f}) (edge mask f).2 (edge mask f).1 := by
  refine strong h (ReflTransGen (WickModel.Joined D {f}) (edge mask f).2) ?_
    ReflTransGen.refl _
  intro g hg
  by_cases he : g = f
  · subst g
    exact .refl
  exact hg.tail (joins mask (show g ∉ ({f} : Set (Line D)) from he))

theorem verified (ha : ExternalsAttached D) (h : Valid mask D root p q) : IsOnePI D := by
  refine ⟨ha,connected h,fun f hb => hb ?_⟩
  have he := circuit h f
  unfold edge at he
  split at he
  · exact he
  · exact reflTransGen_joined_symm he

theorem loops {L : ℕ} (h : IsOnePI D) (hn : 0 < N)
    (ht : Fintype.card (Line D) + 1 = L + N) : loopCount D = L := by
  have hv := TwoLoop.LoopBoundTwo.loopCount_add_eq h.2.1 hn
  rw [Nat.card_eq_fintype_card, ht] at hv
  exact Nat.add_right_cancel hv

end Orient


end Campaign

end
end QED.OrderNine
end

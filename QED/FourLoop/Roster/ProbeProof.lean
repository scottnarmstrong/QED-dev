/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.ProbeMarks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A certificate for a bijection between marks and a deduplicated list of vertex graphs
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open Layout QED.ChainProof.SetCLink
namespace Probe

variable {k n : ℕ}

structure Child where
  size : ℕ
  row : RepC size
  discarded : Bool

def Child.key (r : Child) := code r.row

structure Trial where
  query : Request
  rename : List ℕ
  discarded : Bool

def Trial.point (t : Trial) (i : Fin n) := t.rename[i.val]?.getD 0

def Matches (t : Trial) (r : Child) :=
  t.discarded = r.discarded ∧ fermionSign r.row.rep = t.query.sign ∧
    Represents t.query.result t.point r.row.rep r.row.grad

instance (t : Trial) (r : Child) : Decidable (Matches t r) := by
  unfold Matches; infer_instance

def Aligned (L : List Trial) (R : List Child) :=
  L.length = R.length ∧ ∀ x ∈ L.zip R, Matches x.1 x.2

instance (L : List Trial) (R : List Child) : Decidable (Aligned L R) := by
  unfold Aligned; infer_instance

theorem Aligned.append {L₁ L₂ : List Trial} {R₁ R₂ : List Child}
    (h : Aligned L₁ R₁) (h' : Aligned L₂ R₂) : Aligned (L₁ ++ L₂) (R₁ ++ R₂) := by
  refine ⟨by rw [List.length_append,List.length_append,h.1,h'.1],?_⟩
  rw [List.zip_append h.1]
  intro x hx
  exact (List.mem_append.mp hx).elim (h.2 x) (h'.2 x)

/-- A permutation, even on out-of-range input. A subsequent strict-order
test checks that no two ranks actually collide. -/
def low (i : ℕ) (q : Request) := !q.rank.testBit i

def radix : ℕ → List Request → List Request
  | 0, l => l
  | i+1, l =>
    let r := radix i l
    r.filter (low i) ++ r.filter (fun q => !low i q)

def sorted := radix 17

theorem radix_perm (l : List Request) (m : ℕ) : (radix m l).Perm l := by
  induction m with
  | zero => exact List.Perm.refl _
  | succ m ih => exact (List.filter_append_perm (low m) _).trans ih

theorem sorted_perm (l : List Request) : (sorted l).Perm l := radix_perm _ _

structure Paired (T : Table 1 0 k) (L : List Trial) (R : List Child) : Prop where
  correct : Oriented T
  cover : (L.map Trial.query).Perm (expected T)
  distinct : (L.map Trial.query).Nodup
  aligned : Aligned L R
  unique : (R.map Child.key).Nodup

variable {T : Table 1 0 k} {L : List Trial} {R : List Child}

theorem certify (ho : Oriented T)
    (he : sorted (L.map Trial.query) = sorted (expected T))
    (hd : ((sorted (L.map Trial.query)).map Request.rank).IsChain (· < ·))
    (ha : Aligned L R) (hu : (R.map Child.key).Nodup) : Paired T L R := by
  have hp := sorted_perm (L.map Trial.query)
  exact ⟨ho,hp.symm.trans (he.symm ▸ sorted_perm _),
    hp.nodup_iff.mp (List.Nodup.of_map _ hd.pairwise.nodup),ha,hu⟩

namespace Paired
variable (h : Paired T L R)
include h

theorem requests_eq : ((L.zip R).map fun x => x.1.query).Perm (expected T) := by
  have he := congrArg (List.map Trial.query) (List.map_fst_zip h.aligned.1.le)
  rw [List.map_map] at he
  exact he.symm ▸ h.cover

theorem query_nodup : ((L.zip R).map fun x => x.1.query).Nodup :=
  h.requests_eq.nodup_iff.mpr (h.cover.nodup_iff.mp h.distinct)

theorem output : (L.zip R).map Prod.snd = R := List.map_snd_zip h.aligned.1.ge

theorem keys : (L.zip R).map (fun x => x.2.key) = R.map Child.key := by
  have he := congrArg (List.map Child.key) h.output
  rw [List.map_map] at he
  exact he

theorem by_query {q : Request} (hq : q ∈ expected T) :
    ∃! x, x ∈ L.zip R ∧ x.1.query = q := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h.requests_eq.mem_iff.mpr hq)
  exact ⟨x,⟨hx,rfl⟩,fun _ hy => List.inj_on_of_nodup_map h.query_nodup hy.1 hx hy.2⟩

theorem by_child {c : Code} (hc : c ∈ R.map Child.key) :
    ∃! x, x ∈ L.zip R ∧ x.2.key = c := by
  have hn : ((L.zip R).map fun x => x.2.key).Nodup := h.keys.symm ▸ h.unique
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h.keys.symm ▸ hc :
    c ∈ (L.zip R).map fun x => x.2.key)
  exact ⟨x,⟨hx,rfl⟩,fun _ hy => List.inj_on_of_nodup_map hn hy.1 hx hy.2⟩

theorem shape {x : Trial × Child} (hx : x ∈ L.zip R) :
    ∃ m ≤ k, ∃ e ∈ T.rows m, Accurate e ∧
      x.1.query.mark ∈ places (layout e) ∧ x.1.query = request e x.1.query.mark ∧
      x.1.discarded = x.2.discarded ∧ fermionSign x.2.row.rep = fermionSign e.rep ∧
      Represents (marked (layout e) x.1.query.mark) x.1.point x.2.row.rep x.2.row.grad := by
  obtain ⟨m,hm,e,he,ht,hu,hv⟩ := source h.correct
    (h.requests_eq.mem_iff.mp (List.mem_map_of_mem hx))
  obtain ⟨hd,hf,hp⟩ := h.aligned.2 x hx
  rw [hv] at hf hp
  exact ⟨m,hm,e,he,ht,hu,hv,hd,hf.trans e.actual.symm,hp⟩

end Paired

end Probe
end Campaign.Source

end
end QED.OrderNine
end

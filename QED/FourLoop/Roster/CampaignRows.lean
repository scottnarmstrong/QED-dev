/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.CampaignOrient
public import QED.FourLoop.Roster.CampaignSplit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified data for the remaining closed-loop rows
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.ChainPilot QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

def earlier (N : ℕ) : List ℕ :=
  ((Eight.table.entries N).map fun r => number (signature r.rep 0)) ++
    ((Mixed.table.rows N).map fun r => number (code r.row))

theorem from_chain (g : Graded.Grading κ) (hg : Graded.gradedOrder κ g = 9)
    (h : VPChain.IsVPChain 3 C) : number (signature C g) ∈ earlier N := by
  obtain ⟨R,hr,π,hκ,rfl⟩ := Words.complete Eight.table h
  have he : g = 0 := EG4.grading_eq_zero_of_isVPChain h hg
  rw [he,earlier,List.mem_append]
  refine .inl (List.mem_map.mpr ⟨R,hr,?_⟩)
  rw [← show gradMap π hκ 0 = 0 from rfl,signature_relabel]

theorem from_mixed {g : Graded.Grading κ} (h : Mixed.selects Mixed.table C g) :
    number (signature C g) ∈ earlier N := by
  obtain ⟨E,hE,π,hκ,rfl,rfl⟩ := h
  rw [earlier,List.mem_append,signature_relabel]
  exact .inr (List.mem_map.mpr ⟨E,hE,rfl⟩)

def Extra (C : Contraction 1 1 κ) : Prop :=
  (∃ t, κ t = .photonCt) ∨ ∃ v, Mixed.closed C v

instance (C : Contraction 1 1 κ) : Decidable (Extra C) := by unfold Extra; infer_instance

theorem extra_no_open (h : Extra C) : ¬ ThreeLoop.IsOpenLineOnly C := by
  intro hw
  rcases h with ⟨t,ht⟩|⟨v,hv⟩
  · obtain ⟨s,rfl,_⟩ := hw t
    exact s.2 ht
  · obtain ⟨s,hs,hh⟩ := hw v.1
    exact hv ((Subtype.ext hs : s = v) ▸ hh)

theorem extra_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (h : Extra C) : Extra (relabelK π hκ C) := by
  rcases h with ⟨t,ht⟩|⟨v,hv⟩
  · exact .inl ⟨π t,(hκ t).trans ht⟩
  · exact .inr ⟨_,(Mixed.closed_rel π hκ C v).mpr hv⟩

theorem no_odd (h : Mixed.EvenCycles C) : ¬ HasOddCycle C := by
  rintro ⟨v,hv,k,hk⟩
  have he := h v (hv 0)
  rw [Mixed.counted,hk] at he
  omega

theorem even_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (h : Mixed.EvenCycles C) : Mixed.EvenCycles (relabelK π hκ C) := by
  intro v hv
  obtain ⟨w,rfl⟩ := (fvMap π hκ).surjective v
  rw [Mixed.cycle_rel]
  exact h _ ((Mixed.closed_rel π hκ C w).mp hv)

structure Entry (N : ℕ) where
  job : Job
  serial : ℕ
  loops : ℕ
  sign : ℤ
  stamp : ℕ
  row : RepC N
  irreducible : IsOnePI row.rep
  external : Extra row.rep
  even : Mixed.EvenCycles row.rep
  degree : Graded.gradedOrder row.kinds row.grad = 9
  grades : ∀ t, row.grad t ≤ 9
  counted : loopCount row.rep = loops
  actual : fermionSign row.rep = sign
  computed : number (code row) = stamp
  valid : job ≠ .unassigned ∧ job ≠ .V

def Valid (l : List (Entry N)) :=
  (l.map Entry.stamp).Nodup ∧ ∀ r ∈ l, r.stamp ∉ earlier N

structure Roster where
  rows : ∀ N, List (Entry N)
  checked : ∀ N, Valid (rows N)

theorem validate {l : List (Entry N)} (h : (l.map Entry.stamp).IsChain (· < ·))
    (he : ∀ i ∈ l.map Entry.stamp, i ∉ earlier N) : Valid l :=
  ⟨h.pairwise.nodup,fun _ hr => he _ (List.mem_map_of_mem hr)⟩

theorem Valid.filter {l : List (Entry N)} (h : Valid l) (p : Entry N → Bool) :
    Valid (l.filter p) := by
  refine ⟨h.1.sublist ((List.filter_sublist ..).map _),fun r hr =>
    h.2 r (List.mem_filter.mp hr).1⟩

theorem Valid.distinct {l : List (Entry N)} (h : Valid l) :
    ((l.map Entry.row).map code).Nodup := by
  apply List.Nodup.of_map number
  have he : ((l.map Entry.row).map code).map number = l.map Entry.stamp := by
    rw [List.map_map,List.map_map]
    exact List.map_inj_left.mpr fun r _ => r.computed
  rw [he]
  exact h.1

variable (T : Roster)

def selects : Selection := fun {N κ} C g =>
  ∃ E ∈ T.rows N, ∃ π : Equiv.Perm (Fin N), ∃ h : ∀ t, κ (π t) = E.row.kinds t,
    C = relabelK π h E.row.rep ∧ g = gradMap π h E.row.grad

theorem included {g : Graded.Grading κ} (h : selects T C g) : complement C g := by
  obtain ⟨E,hE,π,hκ,rfl,rfl⟩ := h
  have hx := (T.checked N).2 E hE
  rw [← E.computed,code,← signature_relabel π hκ] at hx
  have hi := (isOnePI_relabelK_iff π hκ _).mpr E.irreducible
  exact ⟨⟨⟨⟨hi,no_odd (even_relabel π hκ E.even)⟩,fun h => hx (from_chain _
    ((gradedOrder_gradMap π hκ _).trans E.degree) h)⟩,fun h => hx (from_mixed h)⟩,
    extra_no_open (extra_relabel π hκ E.external)⟩


end Campaign

end
end QED.OrderNine
end

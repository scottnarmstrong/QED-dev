/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.SourceParity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed source graphs, including odd cycles and the level being solved for
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.CyclePilot QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine
noncomputable section

namespace Campaign.Source


open QED.GradedProof.VP2 QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetALink

variable {nf na k N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {g : Graded.Grading κ}

structure Entry (nf na k N : ℕ) where
  kinds : Fin N → Wick.VertexKind
  rep : Contraction nf na kinds
  grad : Graded.Grading kinds
  serial : ℕ
  loops : ℕ
  sign : ℤ
  stamp : ℕ
  discard : Bool
  irreducible : IsOnePI rep
  degree : Graded.gradedOrder kinds grad = k
  grades : ∀ t, grad t ≤ k
  counted : loopCount rep = loops
  actual : fermionSign rep = sign
  computed : number (signature rep grad) = stamp
  parity : discard = false ↔ EvenClosed rep

def Entry.key (R : Entry nf na k N) := signature R.rep R.grad

theorem Entry.length [Rooted nf na] (R : Entry nf na k N) : R.key.length = N := by
  rw [key,signature,List.length_map,full R.irreducible]

theorem separate {xs : List (Entry nf na k N)}
    (h : (xs.map Entry.stamp).IsChain (· < ·)) : (xs.map Entry.key).Nodup := by
  apply List.Nodup.of_map number
  have he : (xs.map Entry.key).map number = xs.map Entry.stamp := by
    rw [List.map_map]
    exact List.map_inj_left.mpr fun r _ => r.computed
  rw [he]
  exact h.pairwise.nodup

structure Table (nf na k : ℕ) where
  rows : ∀ N, List (Entry nf na k N)
  checked : ∀ N, ((rows N).map Entry.key).Nodup

namespace Table

variable (T : Table nf na k)

def keys (N : ℕ) := (T.rows N).map Entry.key
def allKeys := (List.range (k+1)).flatMap T.keys

def even (N : ℕ) := (T.rows N).filter (!·.discard)
def inputs (N : ℕ) := (T.even N).filter (·.loops != 0)

/-- Serials are local to a table. The input list preserves the labels in the source sheet. -/
def labels (p : ∀ {N : ℕ}, Entry nf na k N → Bool) :=
  (List.range (k+1)).flatMap (fun n => ((T.rows n).filter p).map Entry.serial)

def Complete := ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ)
    (g : Graded.Grading κ), IsOnePI C → Graded.gradedOrder κ g = k →
      N ≤ k ∧ signature C g ∈ T.keys N

theorem even_nodup (N : ℕ) : ((T.even N).map Entry.key).Nodup :=
  (T.checked N).sublist ((List.filter_sublist ..).map _)

variable [Rooted nf na]

theorem key_length {c : Code} (h : c ∈ T.keys N) : c.length = N := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact r.length

theorem nodup : T.allKeys.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => T.checked _,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  change List.Disjoint (T.keys _) (T.keys _)
  rw [List.getElem_range,List.getElem_range]
  intro c hc hd
  exact (Nat.ne_of_lt h) ((T.key_length hc).symm.trans (T.key_length hd))

theorem match_bound {l : List Code}
    (h : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ)
      (g : Graded.Grading κ), IsOnePI C → Graded.gradedOrder κ g = k → signature C g ∈ l)
    (hl : l.length ≤ T.allKeys.length) : T.Complete := by
  have hs : T.allKeys ⊆ l := by
    intro a ha
    obtain ⟨n,_,hc⟩ := List.mem_flatMap.mp ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
    exact h _ _ r.irreducible r.degree
  have hp := (T.nodup.subperm hs).perm_of_length_le hl
  intro N κ C g hi hg
  obtain ⟨m,hm,hh⟩ := List.mem_flatMap.mp (hp.symm.subset (h C g hi hg))
  have he : N = m := by
    have he := T.key_length hh
    rwa [signature,List.length_map,full hi] at he
  subst m
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hm),hh⟩

omit [Rooted nf na] in
theorem locate (hw : T.Complete) (hi : IsOnePI C) (hg : Graded.gradedOrder κ g = k) :
    ∃! e, e ∈ T.rows N ∧ e.key = signature C g := by
  obtain ⟨e,he,ht⟩ := List.mem_map.mp (hw _ _ hi hg).2
  exact ⟨e,⟨he,ht⟩,fun r hr => List.inj_on_of_nodup_map (T.checked N)
    hr.1 he (hr.2.trans ht.symm)⟩

theorem data {e : Entry nf na k N} (hi : IsOnePI C) (he : e.key = signature C g) :
    loopCount C = e.loops ∧ fermionSign C = e.sign ∧ (e.discard = false ↔ ¬ HasOddCycle C) := by
  obtain ⟨π,hκ,rfl,rfl⟩ := (identifies e.irreducible hi).mp he
  rw [loopCount_relabelK π hκ _ e.irreducible.2.1,fermionSign_relabelK,← even_iff,even_map]
  exact ⟨e.counted,e.actual,e.parity⟩

theorem input_iff (hw : T.Complete) (hi : IsOnePI C) (hg : Graded.gradedOrder κ g = k) :
    signature C g ∈ (T.inputs N).map Entry.key ↔ ¬ HasOddCycle C ∧ loopCount C ≠ 0 := by
  constructor
  · intro h
    obtain ⟨e,he,ht⟩ := List.mem_map.mp h
    obtain ⟨hh,hx⟩ := List.mem_filter.mp he
    exact ⟨(data hi ht).2.2.mp (by simpa using (List.mem_filter.mp hh).2),
      (data hi ht).1 ▸ (bne_iff_ne.mp hx)⟩
  · rintro ⟨ho,hl⟩
    obtain ⟨e,he,ht⟩ := List.mem_map.mp (hw _ _ hi hg).2
    refine List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨he,?_⟩,?_⟩,ht⟩
    · simp [(data hi ht).2.2.mpr ho]
    · rw [bne_iff_ne,← (data hi ht).1]
      exact hl

end Table

end Campaign.Source

end
end QED.OrderNine
end

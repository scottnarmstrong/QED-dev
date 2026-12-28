/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableCheck
public import QED.FourLoop.SetFour.TracePasses

/-!
# The value of the group IV(b) from the checks of the generated lists

The labels are cut into groups, each with one family. The traces are computed in passes, and the
lists of a pass have one part for each group of its family.

* `Group`, `Group.three`, `Group.four`: a group with its lists and its target; `Group.Ok`: its check
  has succeeded; `three_ok`, `four_ok`: this follows from `checkParts` alone;
* `OnePass`: what the checks of the traces without inner photon prove;
* `perm_transpose`: the parts of the passes in the order of the groups;
* `bareAt_re_groups`: **the combination of values is the value of the packed target**, if the checks
  of the groups and of the passes succeed and the parts of the passes are the lists of the groups.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel (Tab Tabs weight)
open QED.FourLoop.TraceModel QED.FourLoop.LoopB.Link

namespace QED.FourLoop.LoopB.Table

/-- A group of labels: the number of its family, the packed target, the lists of the traces with
inner photon for the three arrangements, and the lists of the traces without inner photon. -/
structure Group where
  fam : ℕ
  goal : Tab
  two : Fin 3 → Tabs
  one : Tabs

/-- A group of the family `3`: only the arrangement `1` has lists. -/
def Group.three (goal : Tab) (a : Tabs) : Group := ⟨3, goal, ![.nil, a, .nil], .nil⟩

/-- A group of the family `4`: the arrangements `0` and `2`, and the traces without inner photon. -/
def Group.four (goal : Tab) (a b c : Tabs) : Group := ⟨4, goal, ![a, .nil, b], c⟩

/-- The family and the target of a group. -/
def Group.pair (G : Group) : ℕ × Tab := (G.fam, G.goal)

/-- **The check of a group** has succeeded. At most `2 ^ n` lists with inner photon and `2 ^ m`
lists without it are added at one time. -/
structure Group.Ok (o : ℕ → ℕ) (n m : ℕ) (G : Group) : Prop where
  two_fam : ∀ E, G.two E = .nil ∨ G.fam = famOf E
  one_fam : G.one = .nil ∨ G.fam = 4
  parts : checkParts o (bareParts n m G.two G.one) 1 G.goal = true

theorem three_ok {o : ℕ → ℕ} {n m : ℕ} {goal : Tab} {a : Tabs}
    (h : checkParts o (bareParts n m ![.nil, a, .nil] .nil) 1 goal = true) :
    (Group.three goal a).Ok o n m where
  two_fam E := by
    fin_cases E
    exacts [.inl rfl, .inr rfl, .inl rfl]
  one_fam := .inl rfl
  parts := h

theorem four_ok {o : ℕ → ℕ} {n m : ℕ} {goal : Tab} {a b c : Tabs}
    (h : checkParts o (bareParts n m ![a, .nil, b] c) 1 goal = true) :
    (Group.four goal a b c).Ok o n m where
  two_fam E := by
    fin_cases E
    exacts [.inr rfl, .inl rfl, .inr rfl]
  one_fam := .inr rfl
  parts := h

/-- The size that `checkParts` tests. -/
theorem size_of_check {o : ℕ → ℕ} {ps : Parts} {u : ℕ} {goal : Tab}
    (h : checkParts o ps u goal = true) : ps.size < 2 ^ 58 := by
  have key (M z : ℕ) (F : ℕ → ℕ → Bool) (h : TraceKernel.force M (fun M => TraceKernel.force z
      fun z => Bool.rec (motive := fun _ => Bool) false (F M z)
        (Nat.blt (ps.size + (u + 1) * weight 1 56 6 (.cons goal .nil)) 288230376151711744)) =
          true) : ps.size < 2 ^ 58 := by
    rw [force_eq, force_eq] at h
    by_contra h2
    rw [blt_false (by omega)] at h
    exact absurd h (by simp)
  exact key _ _ _ h

/-- The labels of a list have fourteen digits if its size passes the test. -/
theorem lt_of_partSize {k : ℕ} {q : Coef} {l : Tabs} (h : partSize 56 (k + 1) q l < 2 ^ 58) :
    ∀ κ ∈ (sumLabels l).support, κ < 16 ^ 14 := by
  obtain ⟨-, h3, h4⟩ := partSize_spec h
  intro κ hκ
  rw [h3] at h
  exact (sumLabels_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos k.succ_pos h4)) h) κ
    (Finsupp.mem_support_iff.1 hκ)).trans_le (by norm_num)

/-- The labels of the lists with inner photon in a checked group have fourteen digits. -/
theorem Group.Ok.lt {o : ℕ → ℕ} {n m : ℕ} {G : Group} (h : G.Ok o n m) (E : Fin 3) :
    ∀ κ ∈ (sumLabels (G.two E)).support, κ < 16 ^ 14 := by
  have h1 : (partSize 56 1 (.mk false 1 [3]) (G.two 0) +
      (partSize 56 1 (.mk false 1 [3]) (G.two 1) + (partSize 56 1 (.mk false 1 [3]) (G.two 2) +
        (partSize 64 128 (.mk false 1 [1]) G.one + 0)))) < 2 ^ 58 := size_of_check h.parts
  have h2 : partSize 56 1 (.mk false 1 [3]) (G.two E) < 2 ^ 58 := by
    fin_cases E
    · exact lt_of_le_of_lt (Nat.le_add_right _ _) h1
    · exact lt_of_le_of_lt ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)) h1
    · exact lt_of_le_of_lt (((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)).trans
        (Nat.le_add_left _ _)) h1
  exact lt_of_partSize (k := 0) h2

/-- **What the checks of the traces without inner photon prove.** -/
structure OnePass (L : Tabs) : Prop where
  sum : ∀ d : ℝ, IsOne d (sumLabels L)
  labels : LabelsIn OneLabel (tabs L)

/-- **The parts of lists of equal length in the order of the parts** are a rearrangement of the
lists one after the other. -/
theorem perm_transpose {α : Type*} (m : ℕ) : ∀ l : List (List α), (∀ c ∈ l, c.length = m) →
    ((List.range m).flatMap fun j => l.flatMap fun c => (c[j]?).toList).Perm l.flatten
  | [], _ => by simp
  | c :: l, h => by
    have h1 : ((List.range m).flatMap fun j => (c[j]?).toList) = c := by
      rw [← h c List.mem_cons_self]
      clear h
      induction c with
      | nil => rfl
      | cons a c ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simpa using ih
    have h2 := perm_transpose m l fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.flatMap_cons]
    refine (List.flatMap_append_perm _ _ _).symm.trans ?_
    rw [h1, List.flatten_cons]
    exact h2.append_left c

theorem sum_perm {l l' : List Tab} (h : l.Perm l') :
    (l.map labels).sum = (l'.map labels).sum := (h.map labels).sum_eq

theorem sum_flatMap {α : Type*} (l : List α) (f : α → Tabs) :
    ((l.flatMap fun a => tabs (f a)).map labels).sum = (l.map fun a => sumLabels (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
      sumLabels]

/-- **The combination of values is the value of the packed target.** The hypotheses are: the check
of each group; the checks of each pass; the passes contain each word once; the checks of the traces
without inner photon; and the parts of the passes are the lists of the groups. The labels in the
groups of the family `f` are in the order given by `o f`. -/
theorem bareAt_re_groups {o : ℕ → ℕ → ℕ} (ho : ∀ f, Set.InjOn (o f) {κ | κ < 16 ^ 14}) {n m : ℕ}
    {G : List Group} (hG : ∀ g ∈ G, g.Ok (o g.fam) n m) {ps : Fin 3 → List Pass}
    (hp : ∀ E, ∀ P ∈ ps E, P.Ok E) (hc : ∀ E, Cover (ps E)) {L : Tabs} (hL : OnePass L)
    (h2 : ∀ E, (G.flatMap fun g => tabs (g.two E)).Perm ((ps E).flatMap fun P => tabs P.lists))
    (h1 : (G.flatMap fun g => tabs g.one).Perm (tabs L)) {d : ℝ} (hd : d ≠ 3) :
    (bareAt d 1).re = factor / (d - 3) *
      (QED.Algebra.RowCert.sideVal (Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4)
        (packTarget (G.map Group.pair))).re := by
  have hlen : (G.map Group.pair).length = G.length := List.length_map _
  let q (g : Fin (G.map Group.pair).length) : Group := G[g.val]'(hlen ▸ g.isLt)
  have hq (g) : q g ∈ G := List.getElem_mem _
  have hget (g) : (G.map Group.pair).get g = (q g).pair := by
    rw [List.get_eq_getElem, List.getElem_map]
  have hsum {M : Type} [AddCommMonoid M] (f : Group → M) : ∑ g, f (q g) = (G.map f).sum := by
    rw [← Fin.sum_univ_fun_getElem]
    exact Fintype.sum_equiv (finCongr hlen) _ _ fun g => rfl
  have hlab (E : Fin 3) : LabelsIn (Under (top E)) ((ps E).flatMap fun P => tabs P.lists) := by
    intro t ht
    obtain ⟨P, hP, ht⟩ := List.mem_flatMap.1 ht
    exact (hp E P hP).labels t ht
  refine bareAt_re_packed ho (n := n) (m := m) (two := fun E g => (q g).two E)
    (one := fun g => (q g).one) hd (fun g E => ?_) (fun g => ?_)
    (fun g E κ hκ => ⟨(hG _ (hq g)).lt E κ hκ, ?_⟩) (fun g => ?_) (fun g => ?_) (fun E => ?_) ?_
  · rw [hget]; exact (hG _ (hq g)).two_fam E
  · rw [hget]; exact (hG _ (hq g)).one_fam
  · refine ((hlab E).subset fun t ht => (h2 E).subset ?_).support κ hκ
    exact List.mem_flatMap.2 ⟨q g, hq g, ht⟩
  · refine (hL.labels.subset fun t ht => h1.subset ?_).support
    exact List.mem_flatMap.2 ⟨q g, hq g, ht⟩
  · rw [hget]; exact (hG _ (hq g)).parts
  · rw [hsum fun g => sumLabels (g.two E), ← sum_flatMap, sum_perm (h2 E), sum_flatMap]
    exact isTwo_of_passes (hp E) (hc E) d
  · rw [hsum fun g => sumLabels g.one, ← sum_flatMap, sum_perm h1]
    exact hL.sum d

end QED.FourLoop.LoopB.Table

end

end

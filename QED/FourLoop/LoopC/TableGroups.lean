/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableGroups
public import QED.FourLoop.LoopC.TableCheck

/-!
# The value of the group IV(c) from the checks of the generated lists

The labels are cut into groups, each with one of the families `5`, `6`, `7`. The lists of each of
the eight traces have one part for each group of its family.

* `Group`, `Group.five`, `Group.six`, `Group.seven`: a group with its lists and its target;
  `Group.Ok`: its check has succeeded; `five_ok`, `six_ok`, `seven_ok`: this follows from
  `checkParts` alone;
* `PlacePass`: what the checks of one trace prove;
* `bareU_re_groups`: **the eight diagrams and the two counterterms are the value of the packed
  target**, if the checks of the groups and of the traces succeed and the parts of the traces are
  the lists of the groups.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel (Tab Tabs)
open QED.FourLoop.TraceModel QED.FourLoop.LoopB.Table
open QED.FourLoop.SetThree.Num (Dims)

namespace QED.FourLoop.LoopC

/-- A group of labels: the number of its family, the packed target, and the lists of the eight
traces. -/
structure Group where
  fam : ℕ
  goal : Tab
  lists : Fin 8 → Tabs

/-- A group of the family `5`: the traces `0` and `3`. -/
def Group.five (goal : Tab) (a b : Tabs) : Group :=
  ⟨5, goal, ![a, .nil, .nil, b, .nil, .nil, .nil, .nil]⟩

/-- A group of the family `6`: the traces `1`, `5`, `6`, `7`. -/
def Group.six (goal : Tab) (a b c e : Tabs) : Group :=
  ⟨6, goal, ![.nil, a, .nil, .nil, .nil, b, c, e]⟩

/-- A group of the family `7`: the traces `2` and `4`. -/
def Group.seven (goal : Tab) (a b : Tabs) : Group :=
  ⟨7, goal, ![.nil, .nil, a, .nil, b, .nil, .nil, .nil]⟩

/-- The family and the target of a group. -/
def Group.pair (G : Group) : ℕ × Tab := (G.fam, G.goal)

/-- **The check of a group** has succeeded: the sum of its lists is `u` times its target. At most
`2 ^ n` lists are added at one time. -/
structure Group.Ok (o : ℕ → ℕ) (n u : ℕ) (G : Group) : Prop where
  fam_eq : ∀ k, G.lists k = .nil ∨ G.fam = famC (placeFam k)
  parts : checkParts o (placeParts n G.lists) u G.goal = true

theorem five_ok {o : ℕ → ℕ} {n u : ℕ} {goal : Tab} {a b : Tabs} (h : checkParts o (placeParts n
    ![a, .nil, .nil, b, .nil, .nil, .nil, .nil]) u goal = true) :
    (Group.five goal a b).Ok o n u where
  fam_eq k := by
    fin_cases k
    exacts [.inr rfl, .inl rfl, .inl rfl, .inr rfl, .inl rfl, .inl rfl, .inl rfl, .inl rfl]
  parts := h

theorem six_ok {o : ℕ → ℕ} {n u : ℕ} {goal : Tab} {a b c e : Tabs} (h : checkParts o (placeParts n
    ![.nil, a, .nil, .nil, .nil, b, c, e]) u goal = true) :
    (Group.six goal a b c e).Ok o n u where
  fam_eq k := by
    fin_cases k
    exacts [.inl rfl, .inr rfl, .inl rfl, .inl rfl, .inl rfl, .inr rfl, .inr rfl, .inr rfl]
  parts := h

theorem seven_ok {o : ℕ → ℕ} {n u : ℕ} {goal : Tab} {a b : Tabs} (h : checkParts o (placeParts n
    ![.nil, .nil, a, .nil, b, .nil, .nil, .nil]) u goal = true) :
    (Group.seven goal a b).Ok o n u where
  fam_eq k := by
    fin_cases k
    exacts [.inl rfl, .inl rfl, .inr rfl, .inl rfl, .inr rfl, .inl rfl, .inl rfl, .inl rfl]
  parts := h

/-- The labels of the lists in a checked group have fourteen digits. -/
theorem Group.Ok.lt {o : ℕ → ℕ} {n u : ℕ} {G : Group} (h : G.Ok o n u) (k : Fin 8) :
    ∀ κ ∈ (sumLabels (G.lists k)).support, κ < 16 ^ 14 := by
  let q : Fin 8 → Coef := ![.mk false 4 [3], .mk false 4 [3], .mk false 2 [3], .mk false 2 [3],
    .mk false 4 [3], .mk false 1 [1, 2], .mk true 1 [1, 2], .mk true 1 [1, 2]]
  let f (k : Fin 8) : ℕ := partSize 56 1 (q k) (G.lists k)
  have h1 : f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0))))))) < 2 ^ 58 :=
    size_of_check h.parts
  have h2 : f k < 2 ^ 58 := by
    clear_value f
    have h3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      revert k; decide
    rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact lt_of_partSize (k := 0) h2

/-- **What the checks of the trace `k` prove** for all its lists together. -/
structure PlacePass (k : Fin 8) (l : List Tab) : Prop where
  sum : ∀ d : ℝ, IsPlace k d (l.map labels).sum
  labels : LabelsIn (Under (placeTop k)) l

/-- **The eight diagrams and the two counterterms are the value of the packed target.** The
hypotheses are: the check of each group; the checks of each trace, whose lists are `L k`; and the
parts of the traces are the lists of the groups. The labels in the groups of the family `f` are in
the order given by `o f`. -/
theorem bareU_re_groups {o : ℕ → ℕ → ℕ} (ho : ∀ f, Set.InjOn (o f) {κ | κ < 16 ^ 14}) {n u : ℕ}
    {G : List Group} (hG : ∀ g ∈ G, g.Ok (o g.fam) n u) {L : Fin 8 → List Tab}
    (hL : ∀ k, PlacePass k (L k))
    (h1 : ∀ k, (G.flatMap fun g => tabs (g.lists k)).Perm (L k)) {d : ℝ} (hd : d ∈ Dims) :
    (bareU d 1).re = factor * u / (2 * (d - 3)) *
      (QED.Algebra.RowCert.sideVal (LoopB.Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4)
        (packTarget (G.map Group.pair))).re := by
  have hlen : (G.map Group.pair).length = G.length := List.length_map _
  let q (g : Fin (G.map Group.pair).length) : Group := G[g.val]'(hlen ▸ g.isLt)
  have hq (g) : q g ∈ G := List.getElem_mem _
  have hget (g) : (G.map Group.pair).get g = (q g).pair := by
    rw [List.get_eq_getElem, List.getElem_map]
  have hsum {M : Type} [AddCommMonoid M] (f : Group → M) : ∑ g, f (q g) = (G.map f).sum := by
    rw [← Fin.sum_univ_fun_getElem]
    exact Fintype.sum_equiv (finCongr hlen) _ _ fun g => rfl
  refine bareU_re_packed ho (n := n) (lists := fun k g => (q g).lists k) hd (fun g k => ?_)
    (fun g => ?_) (fun g k κ hκ => ⟨(hG _ (hq g)).lt k κ hκ, ?_⟩) (fun k => ?_)
  · rw [hget]; exact (hG _ (hq g)).fam_eq k
  · rw [hget]; exact (hG _ (hq g)).parts
  · refine ((hL k).labels.subset fun t ht => (h1 k).subset ?_).support κ hκ
    exact List.mem_flatMap.2 ⟨q g, hq g, ht⟩
  · rw [hsum fun g => sumLabels (g.lists k), ← sum_flatMap, sum_perm (h1 k)]
    exact (hL k).sum d

end QED.FourLoop.LoopC

end

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Path.Block

/-!
# One sector: all blocks of labels

The unknown labels of a sector have the numbers `0, ..., N - 1`, in the order in which the blocks
determine them; the labels that come from other sectors have the numbers from `N` on.
-/

@[expose] public section

open Filter Topology QED.DimReg
open QED.Algebra.RowCert (Poly)

namespace QED.FourLoop.GroupV.Path

open QED.Algebra.RatCert.Elim (testRelations testRelations_eq)
open QED.Algebra.CompactCert (rec_eq)
open QED.Algebra.RatCert.Replay (PackParams Label GroupValues Relation ShortTerms checkRelation
    checkRelations tableValue ShortTerms.list Relation.list lazyAnd lazyAnd_eq)

/-- The relations that determine one block, with the operations of the elimination, and their
number. -/
abbrev RelationBlock := ℕ × List (Relation × List ℕ)

/-- The number of a label inside the block that starts with the number `s`: the labels from `s` on
come first. All numbers are below `M`. -/
def blockStart (M s i : ℕ) : ℕ := Nat.mod (Nat.add i (Nat.sub M s)) M

/-- Each label of `l` has a number below `e`, or one from `N` on and below `M`. -/
noncomputable def termsInOrder (e N M : ℕ) (l : ShortTerms) : Bool := ShortTerms.rec true
  (fun L _ s => cif Nat.ble (Nat.succ L.id) e then s else cif Nat.ble N L.id then cif Nat.ble
      (Nat.succ L.id) M then s else false else false)
  (fun _ L _ s => cif Nat.ble (Nat.succ L.id) e then s else cif Nat.ble N L.id then cif Nat.ble
      (Nat.succ L.id) M then s else false else false) l

/-- The numbers of the labels in the relations of a block. -/
noncomputable def numbersInOrder (e N M : ℕ) (l : List (Relation × List ℕ)) : Bool :=
  List.rec true (fun x _ s =>
    lazyAnd (termsInOrder e N M x.1.p) (lazyAnd (termsInOrder e N M x.1.n) s)) l

/-- The test of the order of the labels and of all eliminations. -/
noncomputable def sectorInOrder (a b N M : ℕ) (l : List RelationBlock) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun s => Nat.beq s N) (fun B _ ih s =>
    cif Nat.ble (Nat.add s B.1) N then
      cif numbersInOrder (Nat.add s B.1) N M B.2 then
        cif testRelations a b B.1 M (Nat.sub M s) B.2 then ih (Nat.add s B.1) else false
      else false
    else false) l

/-- What `termsInOrder` says for one term. -/
theorem termsInOrder_mem {e N M : ℕ} : ∀ {l : ShortTerms}, termsInOrder e N M l = true →
    ∀ u ∈ l.list, u.2.id < e ∨ N ≤ u.2.id ∧ u.2.id < M
  | .z, _, u, hu => by simp [ShortTerms.list] at hu
  | .o L l, h, u, hu => by
    have h1 : (cif Nat.ble (Nat.succ L.id) e then termsInOrder e N M l else cif Nat.ble N L.id then
      cif Nat.ble (Nat.succ L.id) M then termsInOrder e N M l else false else false) = true := h
    rcases List.mem_cons.1 hu with rfl | hu
    · simp only [rec_eq] at h1
      split_ifs at h1 with h2 h3 h4
      exacts [.inl (Nat.le_of_ble_eq_true h2), .inr ⟨Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true
          h4⟩]
    · refine termsInOrder_mem (l := l) ?_ u hu
      simp only [rec_eq] at h1
      split_ifs at h1 <;> assumption
  | .c k L l, h, u, hu => by
    have h1 : (cif Nat.ble (Nat.succ L.id) e then termsInOrder e N M l else cif Nat.ble N L.id then
      cif Nat.ble (Nat.succ L.id) M then termsInOrder e N M l else false else false) = true := h
    rcases List.mem_cons.1 hu with rfl | hu
    · simp only [rec_eq] at h1
      split_ifs at h1 with h2 h3 h4
      exacts [.inl (Nat.le_of_ble_eq_true h2), .inr ⟨Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true
          h4⟩]
    · refine termsInOrder_mem (l := l) ?_ u hu
      simp only [rec_eq] at h1
      split_ifs at h1 <;> assumption

/-- What `numbersInOrder` says for one relation. -/
theorem numbersInOrder_mem {e N M : ℕ} : ∀ {l : List (Relation × List ℕ)}, numbersInOrder e N M l =
    true →
    ∀ x ∈ l, ∀ u ∈ x.1.list, u.2.2.id < e ∨ N ≤ u.2.2.id ∧ u.2.2.id < M
  | [], _, x, hx => by simp at hx
  | y :: l, h, x, hx => by
    have h1 : lazyAnd (termsInOrder e N M y.1.p) (lazyAnd (termsInOrder e N M y.1.n)
        (numbersInOrder e N M l)) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1
    obtain ⟨h2, h3, h1⟩ := h1
    rcases List.mem_cons.1 hx with rfl | hx
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      exacts [termsInOrder_mem h2 v hv, termsInOrder_mem h3 v hv]
    · exact numbersInOrder_mem h1 x hx

/-- **One sector.** If the relations are true for the integrals (`htrue`) and the table is right for
the labels that come from other sectors (`hin`), then it is right for all labels of the sector. -/
theorem sector_right {l : Filter ℝ} (hl : l ≤ 𝓝 4) (h4 : ∀ᶠ d in l, d ≠ 4)
    -- the tests
    {dz de : ℕ} {p : ℕ → PackParams} {a b N M : ℕ} {Tb : ℕ → Label} {bs : List RelationBlock}
        {s : ℕ} (hs : sectorInOrder a b N M bs s = true)
    (hok : ∀ B ∈ bs, ∀ x ∈ B.2, checkRelation dz de p x.1 = true)
    (htb : ∀ B ∈ bs, ∀ x ∈ B.2, ∀ u ∈ x.1.list, Tb u.2.2.id = u.2.2)
    -- the values
    (G : ℕ) (I : ℕ → ℕ → ℝ → ℝ → ℂ) (val : ℕ → ℝ → ℝ → ℂ)
    (htrue : ∀ B ∈ bs, ∀ x ∈ B.2, Gen l fun d z =>
      ((x.1.rel id).map fun u => pv u.2 d z * val u.1 d z).sum = 0)
    (hin : ∀ i, i < s ∨ N ≤ i ∧ i < M → Gen l fun d z =>
      val i d z = tableValue p G (I · · d z) z ((d : ℂ) - 4) (Tb i)) (hNM : N ≤ M) :
    ∀ i, i < N ∨ N ≤ i ∧ i < M → Gen l fun d z =>
      val i d z = tableValue p G (I · · d z) z ((d : ℂ) - 4) (Tb i) := by
  induction bs generalizing s with
  | nil =>
    obtain rfl : s = N := Nat.eq_of_beq_eq_true hs
    exact hin
  | cons B bs ih =>
    have h1 : (cif Nat.ble (Nat.add s B.1) N then cif numbersInOrder (Nat.add s B.1) N M B.2 then
        cif testRelations a b B.1 M (Nat.sub M s) B.2 then
          sectorInOrder a b N M bs (Nat.add s B.1) else false else false else false) = true := hs
    simp only [rec_eq] at h1
    split_ifs at h1 with h2 h3 h5
    rw [testRelations_eq] at h5
    have h2 : s + B.1 ≤ N := Nat.le_of_ble_eq_true h2
    refine ih h1 (fun C hC => hok C (List.mem_cons_of_mem _ hC)) (fun C hC =>
        htb C (List.mem_cons_of_mem _ hC))
      (fun C hC => htrue C (List.mem_cons_of_mem _ hC)) fun i hi => ?_
    by_cases hi1 : i < s ∨ N ≤ i ∧ i < M
    · exact hin i hi1
    have hi2 : s ≤ i ∧ i < s + B.1 := by
      have : i < s + B.1 ∨ N ≤ i ∧ i < M := hi
      omega
    -- back from the numbers in the block
    set g : ℕ → ℕ := fun j => (j + s) % M with hg
    have hgl (j : ℕ) (hj : j < M) : g (blockStart M s j) = j := by
      change ((j + (M - s)) % M + s) % M = j
      rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
    have hlt (x) (hx : x ∈ B.2) (u) (hu : u ∈ x.1.list) : u.2.2.id < M := by
      have := numbersInOrder_mem h3 x hx u hu
      have h9 : Nat.add s B.1 = s + B.1 := rfl
      omega
    have h6 := block_right hl h4 (p := p) (f := blockStart M s) (Tb := fun j => Tb (g j)) h5
      (hok B List.mem_cons_self) (fun x hx u hu => by
        rw [hgl _ (hlt x hx u hu)]; exact htb B List.mem_cons_self x hx u hu) G I (fun j =>
            val (g j))
      (fun x hx => (htrue B List.mem_cons_self x hx).mono fun d z h => by
        rw [← h, Relation.rel, Relation.rel, List.map_map, List.map_map]
        refine congrArg _ (List.map_congr_left fun u hu => ?_)
        simp only [Function.comp_apply, hgl _ (hlt x hx u hu), id])
      (fun x hx v hv hn => ?_) (i - s) (by omega)
    · have h7 : g (i - s) = i := by
        simp only [hg]
        rw [Nat.sub_add_cancel hi2.1, Nat.mod_eq_of_lt (by omega)]
      simpa only [h7] using h6
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      simp only [hgl _ (hlt x hx u hu)]
      refine hin _ ?_
      have h8 := numbersInOrder_mem h3 x hx u hu
      have h9 : Nat.add s B.1 = s + B.1 := rfl
      by_contra hc
      have h10 : blockStart M s u.2.2.id = u.2.2.id - s := by
        change (u.2.2.id + (M - s)) % M = _
        rw [show u.2.2.id + (M - s) = u.2.2.id - s + M by
            omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h10] at hn
      omega

/-! ### The other tests -/

/-- The relation test for all blocks. -/
noncomputable def checkBlockRelations (dz de : ℕ) (p : ℕ → PackParams) (l : List RelationBlock) :
    Bool :=
  List.rec true (fun B _ s => lazyAnd (checkRelations dz de p (B.2.map Prod.fst)) s) l

/-- A relation of an accepted list passes the test. -/
theorem checkRelations_mem {dz de : ℕ} {p : ℕ → PackParams} : ∀ {l : List Relation}, checkRelations
    dz de p l = true → ∀ r ∈ l, checkRelation dz de p r = true
  | [], _, r, hr => by simp at hr
  | r' :: l, h, r, hr => by
    have h1 : lazyAnd (checkRelation dz de p r') (checkRelations dz de p l) = true := h
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1
    rcases List.mem_cons.1 hr with rfl | hr
    exacts [h1.1, checkRelations_mem h1.2 r hr]

/-- A relation of an accepted block passes the test. -/
theorem checkBlockRelations_mem {dz de : ℕ} {p : ℕ → PackParams} : ∀ {l : List RelationBlock},
    checkBlockRelations dz de p l = true →
    ∀ B ∈ l, ∀ x ∈ B.2, checkRelation dz de p x.1 = true
  | [], _, B, hB => by simp at hB
  | B' :: l, h, B, hB => by
    have h1 : lazyAnd (checkRelations dz de p (B'.2.map Prod.fst)) (checkBlockRelations dz de p l) =
        true := h
    simp only [lazyAnd_eq, Bool.and_eq_true] at h1
    rcases List.mem_cons.1 hB with rfl | hB
    exacts [fun x hx => checkRelations_mem h1.1 _ (List.mem_map_of_mem hx), checkBlockRelations_mem
        h1.2 B hB]

/-- The images under `f` of the labels in the relations, in their order, followed by `K`. -/
noncomputable def termLabels (f : Label → Label) (l : ShortTerms) : List Label → List Label :=
  ShortTerms.rec (motive := fun _ => List Label → List Label) (fun K => K) (fun L _ ih K =>
      f L :: ih K)
    (fun _ L _ ih K => f L :: ih K) l

/-- The same for all blocks. -/
noncomputable def sectorLabels (f : Label → Label) (l : List RelationBlock) : List Label :=
  List.rec [] (fun B _ s => List.rec s (fun x _ s => termLabels f x.1.p (termLabels f x.1.n s)) B.2)
      l

/-- A table of labels. -/
inductive LabelTable where
  | nil
  | node (v : Label) (l r : LabelTable)

/-- The entry with the number `i`. -/
noncomputable def LabelTable.get (T : LabelTable) : ℕ → Label :=
  LabelTable.rec (motive := fun _ => ℕ → Label) (fun _ => ⟨0, 0, .z⟩) (fun v _ _ gl gr i =>
      cif Nat.beq i 0 then v
    else cif Nat.beq (Nat.mod (Nat.pred i) 2) 0 then gl (Nat.div (Nat.pred i) 2)
      else gr (Nat.div (Nat.pred i) 2)) T

/-- `termLabels` as a mapped list. -/
theorem termLabels_eq (f : Label → Label) : ∀ (l : ShortTerms) (K : List Label),
    termLabels f l K = (l.list.map fun u => f u.2) ++ K
  | .z, _ => rfl
  | .o L l, K => congrArg (f L :: ·) (termLabels_eq f l K)
  | .c _ L l, K => congrArg (f L :: ·) (termLabels_eq f l K)

/-- `sectorLabels` in terms of lists. -/
theorem sectorLabels_eq (f : Label → Label) : ∀ l : List RelationBlock,
    sectorLabels f l = l.flatMap fun B => B.2.flatMap fun x => x.1.list.map fun u => f u.2.2
  | [] => rfl
  | B :: l => by
    have h1 : sectorLabels f (B :: l) = List.rec (sectorLabels f l) (fun x _ s => termLabels f x.1.p
        (termLabels f x.1.n s)) B.2 := rfl
    rw [h1, sectorLabels_eq f l, List.flatMap_cons]
    generalize (l.flatMap _) = K
    induction B.2 with
    | nil => rfl
    | cons x r ih =>
      rw [List.flatMap_cons, List.append_assoc, ← ih, Relation.list, List.map_append, List.map_map,
          List.map_map,
        List.append_assoc]
      exact (termLabels_eq f x.1.p _).trans (congrArg _ (termLabels_eq f x.1.n _))

/-- Each label of the relations is the entry of the table at its number, so two labels with the same
number are equal. The assumption is one equality of lists. -/
theorem sectorLabels_mem {Tb : ℕ → Label} {l : List RelationBlock} (h : sectorLabels (fun L =>
    Tb L.id) l = sectorLabels (fun L => L) l) :
    ∀ B ∈ l, ∀ x ∈ B.2, ∀ u ∈ x.1.list, Tb u.2.2.id = u.2.2 := by
  intro B hB x hx u hu
  let A := l.flatMap fun B => B.2.flatMap fun x => x.1.list.map fun u => u.2.2
  have h2 (f : Label → Label) : sectorLabels f l = A.map f := by
    simp [sectorLabels_eq, A, List.map_flatMap, Function.comp_def]
  rw [h2, h2] at h
  exact List.map_inj_left.1 h _ (List.mem_flatMap.2 ⟨B, hB, List.mem_flatMap.2 ⟨x, hx,
      List.mem_map.2 ⟨u, hu, rfl⟩⟩⟩)

end QED.FourLoop.GroupV.Path

end

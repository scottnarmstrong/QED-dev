/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Expansion

/-!
# The quotient of the graph series is that of the word series
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open QED.DimReg.DilVal (orth)
open QED.OpenCatalogue.Routing (Soft)
open MeasureTheory Filter Topology Set
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The graphs of a set are among the four-loop graphs whose external vertex carries no
counterterm. -/
private theorem mem_coreEntries_of_mem_setEntries {s : SetIndex} {e} (he : e ∈ setEntries s) :
    e ∈ coreEntries 4 := by
  have ha : ∀ s : SetIndex, 0 < (setSideData s).1 := by decide
  obtain ⟨hv, hb⟩ := List.mem_filter.mp he
  obtain ⟨hp, hc⟩ := (Bool.and_eq_true _ _).mp hb
  have hz : 0 < (sideData e).1 := (eq_of_beq hc).symm ▸ ha s
  exact List.mem_filter.mpr ⟨hv, (Bool.and_eq_true _ _).mpr ⟨hp, decide_eq_true hz⟩⟩

private theorem mem_chargeLists {k n : ℕ} {l} (h : l ∈ chargeLists k n) {b} (hb : b ∈ l) :
    1 ≤ b.1 ∧ b.1 ≤ n ∧ b.2 ∈ coreEntries b.1 := by
  induction k generalizing n l with
  | zero =>
    cases n <;> simp [chargeLists] at h
    subst l
    contradiction
  | succ k ih =>
    cases n with
    | zero =>
      simp [chargeLists] at h
      subst l
      contradiction
    | succ n =>
      rw [chargeLists] at h
      obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
      obtain ⟨e,he,h⟩ := List.mem_flatMap.mp h
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨Nat.succ_le_succ (Nat.zero_le _), List.mem_range.mp hi, he⟩
      · obtain ⟨h1,h2,h3⟩ := ih hl hmem
        exact ⟨h1, by omega, h3⟩

private theorem isValueOnSet_of_areValues {P : Params} {D : Ct} {Y : ProjectedValues} (h :
    AreValues P D Y) (s : SetIndex) :
    IsValueOnSet s P D Y := by
  refine ⟨fun e he => h.1 4 (by decide) le_rfl e (mem_coreEntries_of_mem_setEntries he), ?_⟩
  intro a ha
  obtain ⟨i, hi, h'⟩ := List.mem_flatMap.mp (List.mem_filter.mp ha).1
  obtain ⟨e, he, h'⟩ := List.mem_flatMap.mp h'
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h'
  have hi' := List.mem_range.mp hi
  refine ⟨h.1 (i+1) (by omega) (by omega) e he, ?_⟩
  intro b hb
  obtain ⟨hb1,hb2,hb3⟩ := mem_chargeLists hl hb
  exact h.2 b.1 hb1 (by omega) b.2 hb3

/-- Each graph has a magnetic moment and a charge. -/
private theorem exists_projection (h3 : GraphSumEqWordSum) (hd : TotalEntryOrders) (P :
    Params) (D : Ct) (hp : Physical P)
    (m : Bool) :
    ∃ Y, ∀ n, 1 ≤ n → n ≤ (if m then 4 else 3) →
      ∀ e ∈ coreEntries n, HasProjection P D m Y e := by
  let R := fun e : CatalogueEntry 1 => ∃ n, 1 ≤ n ∧ n ≤ (if m then 4 else 3) ∧ e ∈ coreEntries n
  have he (e : CatalogueEntry 1) : ∃ y, R e → HasProjection P D m (fun _ => y) e := by
    by_cases hr : R e
    · obtain ⟨n,hl,hu,hmem⟩ := hr
      have h4 : n ≤ 4 := by split at hu <;> omega
      have hg := hd n hl h4 e hmem
      have hx : IsRelevant m (entryOrders e) := ⟨crossing_pos_of_mem_coreEntries hmem, hg ▸ hu⟩
      have hprof : e ∈ entriesWith (entryOrders e) := by
        rw [entriesWith, hg]
        exact List.mem_filter.mpr ⟨hmem, beq_self_eq_true _⟩
      obtain ⟨Y,hY⟩ := (h3 P D hp m _ hx).1
      exact ⟨Y e, fun _ => hY e hprof⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose Y hy using he
  exact ⟨Y, fun n h1 h2 e h => hy e ⟨n,h1,h2,h⟩⟩

/-- All graphs have magnetic moments and charges, and these give the values on each set; from the
statements it depends on. -/
theorem exists_values_of (h3 : GraphSumEqWordSum) (hd : TotalEntryOrders) : ExistsValues := by
  intro P D hp
  obtain ⟨M,hM⟩ := exists_projection h3 hd P D hp true
  obtain ⟨C,hC⟩ := exists_projection h3 hd P D hp false
  exact ⟨⟨⟨M,C⟩, hM, hC⟩, fun _ h => isValueOnSet_of_areValues h⟩

/-- If two pairs of series agree below `p` and the numerators differ at `p` by `δ`, the quotients
differ at `p` by `δ`. -/
private theorem mul_inv_eq_add (a b c d : OrderSeries) (p : SideOrders) (δ : ℂ) (hd :
    SideOrders.total p = 4)
    (ha0 : ∀ q, q.1 = 0 → a q = 0) (hb0 : b 0 = 0)
    (hm : ∀ q ≤ p, a q = c q + if q = p then δ else 0)
    (hc : ∀ q ≤ p, SideOrders.total q ≤ 3 → b q = d q) :
    OrderSeries.mul a (OrderSeries.inv (OrderSeries.one + b)) p =
        OrderSeries.mul c (OrderSeries.inv (OrderSeries.one + d)) p + δ := by
  have hp : p ∈ SideOrders.below p := mem_below.mpr le_rfl
  have hx : δ = ∑ q ∈ SideOrders.below p, if q = p then δ else 0 := by
    rw [Finset.sum_ite_eq' _ p, ite_eq_left hp]
  unfold OrderSeries.mul
  conv_rhs => rhs; rw [hx]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have h := mem_below.mp hq
  by_cases he : q = p
  · subst q
    have hd0 : d 0 = 0 := (hc 0 ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
      (by unfold SideOrders.total; decide)).symm.trans hb0
    rw [show p - p = 0 from Prod.ext (Nat.sub_self _) (Prod.ext (Nat.sub_self _) (Nat.sub_self _)),
      inv_apply_zero _ hb0, inv_apply_zero _ hd0, mul_one, mul_one, hm p le_rfl]
  · have heq : a q = c q := by rw [hm q h, ite_eq_right he, add_zero]
    rw [ite_eq_right he, add_zero, ← heq]
    by_cases hz : q.1 = 0
    · rw [ha0 q hz, zero_mul, zero_mul]
    have hs : SideOrders.total (p-q) ≤ 3 := by
      have h₁ := h.1
      have h₂ := h.2.1
      have h₃ := h.2.2
      unfold SideOrders.total at hd
      change (p.1-q.1)+(p.2.1-q.2.1)+(p.2.2-q.2.2) ≤ 3
      omega
    rw [inv_congr (a := b) (b := d) (p := p-q)
      (fun r hr => hc r (hr.trans (sub_le_orders _ _)) ((total_mono hr).trans hs))]

private theorem orderDefect_eq_zero (P : Params) (D : Ct) (p : SideOrders) (h :
    SideOrders.total p ≤ 3) :
    orderDefect P D p = 0 := by
  refine ite_eq_right ?_
  rintro (rfl | rfl) <;> unfold SideOrders.total at h <;> norm_num at h

/-- Restrict the graph theorem to the one direction being evaluated. No coefficient outside the
componentwise box is compared. -/
private theorem graphQuotient_eq_of_bounds {P : Params} {D : Ct} {Y : ProjectedValues} {p :
    SideOrders}
    {k : ℕ} (hp : Physical P) (hy : AreValues P D Y) (hd : SideOrders.total p = 4)
    (hl : p.2.1 ≤ k) (hr : p.2.2 ≤ k)
    (hm : HasLowerWard D ∧ AgreeUpTo k (massSeries D) (bareMassSeries P)) (h3 :
        GraphSumEqWordSum) (h6 : WordSumEq k) :
    graphQuotient P Y p = momentQuotient P p + orderDefect P D p := by
  apply mul_inv_eq_add _ _ _ _ _ _ hd (fun _ h => graphSum_eq_zero h _ _) (graphSum_eq_zero rfl _ _)
  · intro q hq
    have h4 := (total_mono hq).trans hd.le
    have hsmall : orderDefect P D q = if q = p then orderDefect P D p else 0 := by
      split
      · next h => rw [h]
      · next h => exact orderDefect_eq_zero P D q (by have := total_lt hq h; omega)
    rw [← hsmall]
    by_cases hz : q.1 = 0
    · have hzero : orderDefect P D q = 0 := by
        apply ite_eq_right
        rintro (rfl | rfl) <;> norm_num at hz
      rw [graphSum_eq_zero hz, (no_crossing_no_graph q hz).2, hzero, add_zero]
    have hq1 := Nat.pos_of_ne_zero hz
    have hi : IsRelevant true q := ⟨hq1, h4⟩
    have h1 : 1 ≤ SideOrders.total q := by unfold SideOrders.total; omega
    rw [(h3 P D hp true q hi).2 Y.pauli (fun e he =>
      hy.1 _ h1 h4 e (List.mem_filter.mp he).1)]
    exact h6 P D hp hm.1 hm.2 true q hi (hq.2.1.trans hl) (hq.2.2.trans hr)
  · intro q hq hq3
    by_cases hz : q.1 = 0
    · rw [graphSum_eq_zero hz, (no_crossing_no_graph q hz).2]
    have hq1 := Nat.pos_of_ne_zero hz
    have hi : IsRelevant false q := ⟨hq1, hq3⟩
    have h1 : 1 ≤ SideOrders.total q := by unfold SideOrders.total; omega
    rw [(h3 P D hp false q hi).2 Y.charge (fun e he =>
      hy.2 _ h1 hq3 e (List.mem_filter.mp he).1),
      h6 P D hp hm.1 hm.2 false q hi (hq.2.1.trans hl) (hq.2.2.trans hr),
      orderDefect_eq_zero P D q hq3, add_zero]

/-- On the side orders of the set `s`, the quotient from the graphs is the quotient from the words,
up to the term with the difference of `δ₁` and `δ₂`. -/
def QuotientMatches (s : SetIndex) : Prop := ∀ P D, Physical P → SetConditions s P D → ∀ Y,
    AreValues P D Y →
  ∀ p ∈ setOrders s, graphQuotient P Y p = momentQuotient P p + orderDefect P D p

/-- The quotient of the graph series is that of the word series, up to the term with the difference
of `δ₁` and `δ₂`. -/
theorem quotientMatches_of {s : SetIndex} (h3 : GraphSumEqWordSum) (hm : MassAgrees (shellOrder s))
    (hg : WordSumEq (shellOrder s)) : QuotientMatches s := by
  intro P D hp hj Y hy p he
  obtain ⟨hd,_,hl,hr,_⟩ := mem_setOrders he
  have ht : ShellConditions P D (shellOrder s) := by
    by_cases h : s = 0 <;> simpa [shellOrder, ShellConditions, SetConditions, h] using hj
  exact graphQuotient_eq_of_bounds hp hy hd hl hr (hm P D hp ht) h3 hg

end

end QED.FourLoop.GroupV.Link

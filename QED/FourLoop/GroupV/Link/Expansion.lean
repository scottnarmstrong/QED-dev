/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# The quotient of the graph series, order by order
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

/-- The total order is monotone. -/
theorem total_mono {p q : SideOrders} (h : q ≤ p) : SideOrders.total q ≤ SideOrders.total p :=
  Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2

/-- The total order is strictly monotone. -/
theorem total_lt {p q : SideOrders} (h : q ≤ p) (hne : q ≠ p) :
    SideOrders.total q < SideOrders.total p := by
  obtain ⟨a,b,c⟩ := h
  unfold SideOrders.total
  by_contra hh
  apply hne
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-- A difference is at most the first triple. -/
theorem sub_le_orders (p q : SideOrders) : p - q ≤ p :=
  ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩

/-- The inverse at the side orders `p` depends only on the coefficients up to `p`. -/
theorem inv_congr {a b : OrderSeries} {p : SideOrders} (h : ∀ r ≤ p, a r = b r) :
    OrderSeries.inv (OrderSeries.one + a) p = OrderSeries.inv (OrderSeries.one + b) p := by
  have aux (j : ℕ) (q : SideOrders) (hq : q ≤ p) :
      OrderSeries.pow (OrderSeries.one - (OrderSeries.one+a)) j q =
          OrderSeries.pow (OrderSeries.one - (OrderSeries.one+b)) j q := by
    induction j generalizing q with
    | zero => rfl
    | succ j ih =>
      rw [OrderSeries.pow, OrderSeries.pow]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply, h r ((mem_below.mp hr).trans hq),
        ih _ ((sub_le_orders _ _).trans hq)]
  rw [OrderSeries.inv, OrderSeries.inv, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => aux j p le_rfl

private theorem below_zero : SideOrders.below 0 = {0} := by
  ext p
  rw [mem_below, Finset.mem_singleton]
  exact ⟨fun h => le_antisymm h (show (0:SideOrders) ≤ p from
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩), fun h => h.le⟩

/-- The constant term of the inverse is one. -/
theorem inv_apply_zero (a : OrderSeries) (ha : a 0 = 0) : OrderSeries.inv (OrderSeries.one + a) 0 =
    1 := by
  have step (k : ℕ) : OrderSeries.pow (OrderSeries.one - (OrderSeries.one + a)) (k+1) 0 = 0 := by
    rw [OrderSeries.pow, OrderSeries.mul, below_zero, Finset.sum_singleton, Pi.sub_apply,
        Pi.add_apply, ha,
      add_zero, sub_self, zero_mul]
  rw [OrderSeries.inv, Finset.sum_apply, Finset.sum_eq_single_of_mem 0 (by decide)]
  · simp only [OrderSeries.pow, OrderSeries.one, ↓reduceIte]
  · intro j _ hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    exact step i

/-- The number of orders of the conditions that the set `s` needs. -/
def shellOrder (s : SetIndex) : ℕ := if s = 0 then 3 else 2

/-- The side orders of a set: total order four, a crossing photon, and the sides bounded by
`shellOrder`. -/
theorem mem_setOrders {s : SetIndex} {p : SideOrders} (hp : p ∈ setOrders s) :
    SideOrders.total p = 4 ∧ 0 < p.1 ∧ p.2.1 ≤ shellOrder s ∧ p.2.2 ≤ shellOrder s ∧
        SideOrders.sort p = setType s := by
  have hs : ∀ v : SetIndex, SideOrders.total (setType v) = 4 ∧ 0 < (setType v).1 ∧
      (setType v).2.1 ≤ (setType v).2.2 ∧ (setType v).2.2 ≤ shellOrder v := by
    decide
  obtain ⟨hd, hz, hl, hr⟩ := hs s
  change p ∈ ({setType s, ((setType s).1, (setType s).2.2, (setType s).2.1)} :
    Finset SideOrders) at hp
  rcases Finset.mem_insert.mp hp with rfl | h
  · exact ⟨hd, hz, hl.trans hr, hr, by rw [SideOrders.sort, min_eq_left hl, max_eq_right hl]⟩
  · rw [Finset.mem_singleton.mp h]
    refine ⟨?_, hz, hr, hl.trans hr, ?_⟩
    · unfold SideOrders.total at hd ⊢
      simp only
      omega
    · simp only [SideOrders.sort, min_eq_right hl, max_eq_left hl]

/-- The regulated integral of the set `s` is its coefficient in the quotient of the magnetic moment
and the charge, and the density is integrable; from the statements it depends on. -/
theorem regulatedValue_eq_quotient_of : (RegulatedValueEqSetCoefficient →
    (HasCoefficientsVertexSeries Reference.values → HasCoefficientsMul → HasCoefficientsPowInv →
        ∀ s, RegulatedValueEqQuotient Reference.values s)) := by
  intro collect h11 h5 h6 s P hp
  refine collect P hp s (fun c t => renormalizedMoment Reference.values 4 t c) (momentQuotient P)
      ?_ _
    (fun _ _ _ _ => rfl)
  intro b hb
  obtain ⟨hm, hc⟩ := h11 P hp b (mem_setOrders hb).1.le
  have hi := (h6 P hp b).2 _ _ hc
  exact h5 P hp b 1 0 4 4 4 _ _ _ _ hm hi (by decide) (by decide)

/-- The mass condition has only one solution, order by order; from the statements it depends on. -/
theorem bareMassSeries_unique_of (hi : WithMassCongr) : BareMassSeriesUnique := by
  intro P hp h hh a ha
  let F := fun b : Coefficients => -withMass P .self 1 b
  have iter_eq : ∀ k : ℕ, ∀ i < k, i ≤ h → a i = (F^[k] 0) i := by
    intro k
    induction k with
    | zero => intro i hlt; exact (Nat.not_lt_zero _ hlt).elim
    | succ k ih =>
      intro i hlt hih
      rw [Function.iterate_succ_apply', ha i hih]
      exact congrArg Neg.neg (hi P hp a (F^[k] 0) i (hih.trans hh)
        (fun j hj => ih j (by omega) (by omega)) i le_rfl)
  exact fun i hih => iter_eq 4 i (by omega) hih

/-- Each of these graphs has a crossing photon. -/
theorem crossing_pos_of_mem_coreEntries {n} {e} (h : e ∈ coreEntries n) : 0 < (entryOrders e).1 :=
  of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2

private theorem vertexJet_eq_zero {p : SideOrders} (hp : p.1 = 0) (P : Params) (m : Bool) (j k :
    ℕ) :
    vertexJet P m j k p = 0 := by
  unfold vertexJet
  split
  · apply Finset.sum_eq_zero
    intro u hu
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hu
    have hh := crossing_pos_of_mem_placedWords h
    rw [he, hp] at hh
    exact (Nat.lt_irrefl _ hh).elim
  · rfl

/-- Without a crossing photon there are no graphs and no words. -/
theorem no_crossing_no_graph : NoCrossingNoGraph := by
  intro p hp
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro e he
    have h := crossing_pos_of_mem_coreEntries he
    intro h'
    rw [eq_of_beq h', hp] at h
    exact Nat.lt_irrefl _ h
  · intro P m
    unfold withSideMasses
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro q hq
    have hz := (mem_below.mp hq).1
    rw [vertexJet_eq_zero (Nat.eq_zero_of_le_zero (hz.trans_eq hp)), zero_mul]

/-- Without a crossing photon the sum is empty. -/
theorem graphSum_eq_zero {p : SideOrders} (hp : p.1 = 0) (P : Params) (Y : EntryValues) :
    graphSum P Y p = 0 := by
  rw [graphSum, (no_crossing_no_graph p hp).1]
  rfl

/-- Each product has at least two crossing photons. -/
private theorem two_le_crossing_of_mem_chargeProducts {a : EntryProduct} (ha :
    a ∈ chargeProducts) : 1 < a.orders.1 := by
  obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
  have hi' := List.mem_range.mp hi
  obtain ⟨n,hn⟩ : ∃ n, 3 - i = n+1 := ⟨2-i, by omega⟩
  rw [hn, chargeLists] at hl
  obtain ⟨j, _, hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨f, hf, hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hl
  have he' := crossing_pos_of_mem_coreEntries he
  have hf' := crossing_pos_of_mem_coreEntries hf
  simp only [EntryProduct.orders, List.map_cons, List.sum_cons, Prod.fst_add]
  omega

/-- A set with one crossing photon has no products. -/
theorem setProducts_eq_nil {s : SetIndex} (hs : (setType s).1 = 1) : setProducts s = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha h
  have hz : a.orders.1 = 1 := (congrArg Prod.fst (eq_of_beq h)).trans hs
  exact (two_le_crossing_of_mem_chargeProducts ha).ne hz.symm

/-- The sum over a list of lists. -/
theorem flat_sum {α β : Type} (L : List α) (F : α → List β) (g : β → ℂ) :
    ((L.flatMap F).map g).sum = (L.map fun e => ((F e).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The sum over lists that are indexed by a range. -/
theorem range_flat {α : Type} (n : ℕ) (F : ℕ → List α) (g : α → ℂ) :
    (((List.range n).flatMap F).map g).sum =
      ∑ i ∈ Finset.range n, ((F i).map g).sum := by
  rw [flat_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The sum over a filtered list. -/
theorem filter_sum {α : Type} (L : List α) (p : α → Bool) (f : α → ℂ) :
    ((L.filter p).map f).sum = (L.map fun e => if p e then f e else 0).sum := by
  induction L with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h, ih]

private theorem sum_by_profile (L : List (CatalogueEntry 1)) (f : CatalogueEntry 1 → ℂ) (a :
    OrderSeries) (p : SideOrders) :
    (∑ r ∈ SideOrders.below p, (((L.filter fun e => entryOrders e == r).map f).sum * a (p-r))) =
      (L.map fun e => if entryOrders e ≤ p then f e * a (p - entryOrders e) else 0).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [filter_sum] at ih ⊢
    simp only [List.map_cons, List.sum_cons, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, beq_iff_eq] at ih ⊢
    rw [ih, Finset.sum_ite_eq (SideOrders.below p) (entryOrders e)]
    simp only [mem_below]

private theorem eq_zero_of_total {p : SideOrders} (h : SideOrders.total p = 0) : p = 0 := by
  unfold SideOrders.total at h
  exact Prod.ext (show p.1 = 0 by omega)
    (Prod.ext (show p.2.1 = 0 by omega) (show p.2.2 = 0 by omega))

/-- The total order of a difference. -/
theorem total_sub {r p : SideOrders} (h : r ≤ p) : SideOrders.total (p-r) =
    SideOrders.total p - SideOrders.total r := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [SideOrders.total, Prod.fst_sub, Prod.snd_sub]
  omega

private theorem add_eq_iff {p r t : SideOrders} : r + t = p ↔ r ≤ p ∧ t = p - r := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  change _ ↔ (r.1 ≤ p.1 ∧ r.2.1 ≤ p.2.1 ∧ r.2.2 ≤ p.2.2) ∧ _
  omega

/-- One graph of order `n` times the remaining factor `a`, as a contribution to the side orders
`p`. -/
def orderTerm (P : Params) (Y : EntryValues) (a : OrderSeries) (p : SideOrders) (n : ℕ) (e :
    CatalogueEntry 1) : ℂ :=
  if entryOrders e ≤ p then entryCoefficient P Y (n,e) * a (p - entryOrders e) else 0

/-- The sum of the graphs of order `n` with the side orders `r`. -/
private def orderLayer (P : Params) (Y : EntryValues) (n : ℕ) (r : SideOrders) :=
  (((coreEntries n).filter fun e => entryOrders e == r).map fun e => entryCoefficient P Y (n,e)).sum

private theorem orderLayer_eq_zero (hd : TotalEntryOrders) (P : Params) (Y : EntryValues) {n : ℕ}
    (hn : 1 ≤ n) (hn' : n ≤ 4) (r : SideOrders) (h : n ≠ SideOrders.total r) : orderLayer P Y n r =
        0 := by
  have he : ((coreEntries n).filter fun e => entryOrders e == r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he hr
    exact h ((hd n hn hn' e he).symm.trans (congrArg SideOrders.total (eq_of_beq hr)))
  rw [orderLayer, he]
  rfl

private theorem graphSum_eq_sum_orderLayer (hd : TotalEntryOrders) (P : Params) (Y :
    EntryValues) (p : SideOrders) (h : SideOrders.total p ≤ 4)
    (r : SideOrders) (hr : r ∈ SideOrders.below p) :
    graphSum P Y r = ∑ i ∈ Finset.range (SideOrders.total p), orderLayer P Y (i+1) r := by
  have hle := total_mono (mem_below.mp hr)
  by_cases hz : SideOrders.total r = 0
  · rw [graphSum_eq_zero ((congrArg Prod.fst (eq_zero_of_total hz)) : r.1 = 0)]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    exact orderLayer_eq_zero hd P Y (by omega) (by omega) r (by omega)
  rw [Finset.sum_eq_single_of_mem (SideOrders.total r - 1) (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ SideOrders.total r)]
    rfl
  · intro i hi hi'
    have := Finset.mem_range.mp hi
    exact orderLayer_eq_zero hd P Y (by omega) (by omega) r (by omega)

/-- The product of the graph series with a series, as a sum over the graphs. -/
theorem mul_eq_sum_orderTerm (hd : TotalEntryOrders) (P : Params) (Y : EntryValues) (a :
    OrderSeries)
    (p : SideOrders) (hp : SideOrders.total p ≤ 4) :
    OrderSeries.mul (graphSum P Y) a p =
      ∑ i ∈ Finset.range (SideOrders.total p), ((coreEntries (i+1)).map (orderTerm P Y a p
          (i+1))).sum := by
  unfold OrderSeries.mul
  calc
    _ = ∑ r ∈ SideOrders.below p, ∑ i ∈ Finset.range (SideOrders.total p),
        orderLayer P Y (i+1) r * a (p-r) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [graphSum_eq_sum_orderLayer hd P Y p hp r hr, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ =>
        sum_by_profile _ (fun e => entryCoefficient P Y (i+1,e)) a p

/-- The side orders of a list of charge factors. -/
def chargeOrders (l : List OrderedEntry) : SideOrders := (l.map fun b => entryOrders b.2).sum

/-- The product of the charges of a list, with the sign of the inverse. -/
def chargeWeight (P : Params) (C : EntryValues) (l : List OrderedEntry) :=
  (-1:ℂ)^l.length * (l.map (entryCoefficient P C)).prod

/-- The sum over the lists with at most `k` charge factors. -/
def chargeListSum (P : Params) (C : EntryValues) (k : ℕ) : OrderSeries := fun p =>
  ((chargeLists k (SideOrders.total p)).map fun l => if chargeOrders l =
      p then chargeWeight P C l else 0).sum

private theorem chargeWeight_cons (P : Params) (C : EntryValues) (b : OrderedEntry) (l :
    List OrderedEntry) :
    chargeWeight P C (b :: l) = (-1) * entryCoefficient P C b * chargeWeight P C l := by
  simp only [chargeWeight, List.length_cons, List.map_cons, List.prod_cons, pow_succ]
  ring

/-- A sum over lists with given side orders, after one factor is taken out. -/
theorem sum_shift (p r : SideOrders) (x : ℂ) (L : List (List OrderedEntry)) (f :
    List OrderedEntry → ℂ) :
    (L.map fun l => if r + chargeOrders l = p then x * f l else 0).sum =
      if r ≤ p then x * (L.map fun l => if chargeOrders l = p-r then f l else 0).sum else 0 := by
  by_cases h : r ≤ p
  · simp only [add_eq_iff, h, true_and, ↓reduceIte, ← List.sum_map_mul_left, mul_ite, mul_zero]
  · simp [add_eq_iff, h]

private theorem sum_chargeLists_cons (hd : TotalEntryOrders) (P : Params) (C :
    EntryValues) (k n i : ℕ)
    (hn : n+1 ≤ 4) (hi : i < n+1) (p : SideOrders) (hp : SideOrders.total p = n+1)
    (e : CatalogueEntry 1) (he : e ∈ coreEntries (i+1)) :
    (((chargeLists k (n-i)).map fun l => (i+1,e) :: l).map
      fun l => if chargeOrders l = p then chargeWeight P C l else 0).sum =
      -1 * orderTerm P C (chargeListSum P C k) p (i+1) e := by
  simp only [List.map_map, Function.comp_def, chargeWeight_cons,
    show ∀ x : OrderedEntry, ∀ l, chargeOrders (x :: l) = entryOrders x.2 + chargeOrders l by
      intros; rw [chargeOrders, List.map_cons, List.sum_cons]; rfl]
  rw [sum_shift, orderTerm]
  by_cases h : entryOrders e ≤ p
  · rw [ite_eq_left h, ite_eq_left h, chargeListSum, total_sub h, hp,
      hd (i+1) (by omega) (by omega) e he, Nat.succ_sub_succ_eq_sub, mul_assoc]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private theorem chargeListSum_zero (P : Params) (C : EntryValues) (k : ℕ) : chargeListSum P C k 0 =
    1 := by
  change ((chargeLists k 0).map _).sum = _
  rw [chargeLists]
  simp [chargeOrders, chargeWeight]

private theorem chargeListSum_succ (hd : TotalEntryOrders) (P : Params) (C : EntryValues) (k : ℕ)
    (p : SideOrders) (hp : SideOrders.total p ≤ 4) :
    chargeListSum P C (k+1) p = OrderSeries.one p - OrderSeries.mul (graphSum P C) (chargeListSum P
        C k) p := by
  rw [mul_eq_sum_orderTerm hd P C _ p hp]
  cases hh : SideOrders.total p with
  | zero =>
    rw [eq_zero_of_total hh, chargeListSum_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
    simp [OrderSeries.one]
  | succ n =>
    have h0 : p ≠ 0 := by intro he; rw [he] at hh; exact Nat.succ_ne_zero _ hh.symm
    rw [OrderSeries.one, ite_eq_right h0, zero_sub, ← neg_one_mul, Finset.mul_sum,
      chargeListSum, hh, chargeLists, range_flat]
    apply Finset.sum_congr rfl
    intro i hi
    rw [flat_sum, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left (sum_chargeLists_cons hd P C k n i
      (hh ▸ hp) (Finset.mem_range.mp hi) p hh))

/-- The geometric series up to the power `k`. -/
private def geometric (a : OrderSeries) (k : ℕ) : OrderSeries := fun p => ∑ j ∈ Finset.range (k+1),
    OrderSeries.pow (-a) j p

private theorem geometric_succ (a : OrderSeries) (k : ℕ) (p : SideOrders) :
    geometric a (k+1) p = OrderSeries.one p - OrderSeries.mul a (geometric a k) p := by
  rw [geometric, Finset.sum_range_succ', OrderSeries.pow, add_comm, sub_eq_add_neg]
  congr 1
  simp only [OrderSeries.pow, OrderSeries.mul, geometric, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem chargeListSum_eq_geometric (hd : TotalEntryOrders) (P : Params) (C :
    EntryValues) (k : ℕ)
    (p : SideOrders) (hp : SideOrders.total p ≤ 4) : chargeListSum P C k p =
        geometric (graphSum P C) k p := by
  induction k generalizing p with
  | zero =>
    simp only [geometric, Nat.zero_add, Finset.sum_range_one, OrderSeries.pow, OrderSeries.one]
    by_cases h : p = 0
    · rw [h, chargeListSum_zero, ite_eq_left rfl]
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (mt eq_zero_of_total h)
    rw [chargeListSum, hi, chargeLists, ite_eq_right h]
    rfl
  | succ k ih =>
    rw [chargeListSum_succ hd P C _ p hp, geometric_succ]
    congr 1
    exact Finset.sum_congr rfl fun r _ =>
      congrArg (graphSum P C r * ·) (ih (p-r) ((total_mono (sub_le_orders p r)).trans hp))

private theorem iter_vanish (a : OrderSeries) (ha : a 0 = 0) {p : SideOrders} {k : ℕ}
    (h : SideOrders.total p < k) : OrderSeries.pow a k p = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [OrderSeries.pow, OrderSeries.mul]
    apply Finset.sum_eq_zero
    intro r hr
    by_cases hz : SideOrders.total r = 0
    · rw [eq_zero_of_total hz, ha, zero_mul]
    · rw [ih (p := p-r) (by
        have := total_mono (mem_below.mp hr)
        rw [total_sub (mem_below.mp hr)]
        omega), mul_zero]

/-- **The inverse of the charge series is the sum over the lists of charge factors.** -/
theorem inv_eq_chargeListSum (hd : TotalEntryOrders) (P : Params) (C : EntryValues)
    (p : SideOrders) (hp : SideOrders.total p ≤ 3) :
    OrderSeries.inv (OrderSeries.one + graphSum P C) p = chargeListSum P C 3 p := by
  have h0 : (-graphSum P C) 0 = 0 := by
    rw [Pi.neg_apply, graphSum_eq_zero (p := 0) rfl, neg_zero]
  rw [OrderSeries.inv, sub_add_cancel_left, Finset.sum_apply, Finset.sum_range_succ,
    iter_vanish _ h0 (show SideOrders.total p < 4 by omega), add_zero,
        chargeListSum_eq_geometric hd P C 3 p (by omega)]
  rfl

end

end QED.FourLoop.GroupV.Link

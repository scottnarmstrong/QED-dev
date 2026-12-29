/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.Expansion

/-!
# The products of a set and the quotient of the graph series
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

/-- The contribution of the set `s` is its coefficient in the quotient of the two graph series. -/
def SetValueIsQuotient (s : SetIndex) : Prop := ∀ P, Physical P → ∀ Y,
  setGraphValue P Y s = setCoefficient s (graphQuotient P Y)

private theorem sum_filter_add_sum_filter_not {α : Type} (L : List α) (p : α → Bool) (f : α → ℂ) :
    (L.map f).sum = ((L.filter p).map f).sum + ((L.filter fun x => !p x).map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h, ih, add_assoc, add_left_comm]

/-- The normalized sum over the graphs of a set. -/
theorem momentUnit_sum (P : Params) (Y : EntryValues) (s : SetIndex) :
    momentUnit P (((setEntries s).map Y).sum) = setMoment P Y s := by
  have hl (L : List (CatalogueEntry 1)) : momentUnit P ((L.map Y).sum) = listMoment P Y L := by
    induction L with
    | nil => simp [listMoment, momentUnit]
    | cons e l ih =>
      rw [List.map_cons, List.sum_cons]
      change _ = momentUnit P (Y e) + listMoment P Y l
      rw [← ih, momentUnit, mul_add, add_div]
      rfl
  rw [hl]
  exact sum_filter_add_sum_filter_not _ _ _

private theorem momentUnit_entryCoefficient {P : Params} (hp : Physical P) (Y : EntryValues) (e :
    CatalogueEntry 1) :
    momentUnit P (Y e) = entryCoefficient P Y (4,e) / 256 := by
  have he := Complex.ofReal_ne_zero.mpr hp.he
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold entryCoefficient momentUnit OpenCatalogue.Routing.unit4 loopFactor
  dsimp only
  field_simp
  ring

private theorem setMoment_eq_setCoefficient {s : SetIndex} {P : Params} (hp : Physical P) (Y :
    EntryValues)
    (h : SetEntriesPerm s) : setMoment P Y s = setCoefficient s (graphSum P Y) := by
  have hl (L : List (CatalogueEntry 1)) :
      momentUnit P (L.map Y).sum = (L.map fun e => entryCoefficient P Y (4,e)).sum / 256 := by
    induction L with
    | nil => simp [momentUnit]
    | cons e L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_div,
        ← ih, ← momentUnit_entryCoefficient hp]
      simp only [momentUnit, mul_add, add_div]
  rw [← momentUnit_sum, hl, (h.map _).sum_eq, flat_sum,
    ← List.sum_toFinset _ (setOrders s).nodup_toList, Finset.toList_toFinset]
  apply congrArg (· / (256:ℂ))
  apply Finset.sum_congr rfl
  intro p hmem
  rw [graphSum, (mem_setOrders hmem).1]

/-- The value of a product before the normalization. -/
private def productValue (P : Params) (Y : ProjectedValues) (a : EntryProduct) :=
  entryCoefficient P Y.pauli a.main * chargeWeight P Y.charge a.other

/-- The contribution of a product to the side orders `p`. -/
private def productTerm (P : Params) (Y : ProjectedValues) (p : SideOrders) (a : EntryProduct) :=
  if a.orders = p then productValue P Y a else 0

private theorem sum_chargeLists (hd : TotalEntryOrders) (P : Params) (Y : ProjectedValues) (p :
    SideOrders) (hp : SideOrders.total p = 4)
    (i : ℕ) (hi : i ∈ Finset.range 3) (e : CatalogueEntry 1) (he : e ∈ coreEntries (i+1)) :
    (((chargeLists 3 (3-i)).map fun l => (⟨(i+1,e),l⟩ :
        EntryProduct)).map (productTerm P Y p)).sum =
      orderTerm P Y.pauli (OrderSeries.inv (OrderSeries.one + graphSum P Y.charge)) p (i+1) e := by
  have hi' := Finset.mem_range.mp hi
  simp only [List.map_map, Function.comp_def, productTerm, EntryProduct.orders, productValue]
  change ((chargeLists 3 (3-i)).map fun l =>
    if entryOrders e + chargeOrders l = p then entryCoefficient P Y.pauli (i+1,e) * chargeWeight P
        Y.charge l else 0).sum = _
  rw [sum_shift, orderTerm]
  by_cases h : entryOrders e ≤ p
  · have hg : SideOrders.total (p - entryOrders e) = 3-i := by
      rw [total_sub h, hp, hd (i+1) (by omega) (by omega) e he]
      omega
    rw [ite_eq_left h, ite_eq_left h, inv_eq_chargeListSum hd _ _ _ (by omega), chargeListSum, hg]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem sum_chargeProducts (hd : TotalEntryOrders) (P : Params) (Y : ProjectedValues) (p :
    SideOrders) (hp : SideOrders.total p = 4) :
    (chargeProducts.map (productTerm P Y p)).sum =
      ∑ i ∈ Finset.range 3, ((coreEntries (i+1)).map
        (orderTerm P Y.pauli (OrderSeries.inv (OrderSeries.one +
            graphSum P Y.charge)) p (i+1))).sum := by
  rw [chargeProducts, range_flat]
  apply Finset.sum_congr rfl
  intro i hi
  rw [flat_sum]
  exact congrArg List.sum (List.map_congr_left (sum_chargeLists hd P Y p hp i hi))

private theorem sum_orderTerm_four (hd : TotalEntryOrders) (P : Params) (Y : ProjectedValues) (p :
    SideOrders) (hp : SideOrders.total p = 4) :
    ((coreEntries 4).map
      (orderTerm P Y.pauli (OrderSeries.inv (OrderSeries.one + graphSum P Y.charge)) p 4)).sum =
      graphSum P Y.pauli p := by
  rw [graphSum, entriesWith, hp, filter_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have hh := hd 4 (by decide) le_rfl e he
  rw [orderTerm]
  by_cases h : entryOrders e = p
  · have hs : p - p = 0 := Prod.ext (Nat.sub_self _) (Prod.ext (Nat.sub_self _) (Nat.sub_self _))
    rw [h, ite_eq_left le_rfl, hs, inv_apply_zero _ (graphSum_eq_zero rfl _ _), mul_one]
    simp
  · have hn : ¬entryOrders e ≤ p := fun hl => (total_lt hl h).ne (hh.trans hp.symm)
    simp [hn,h]

private theorem graphQuotient_eq_sum (hd : TotalEntryOrders) (P : Params) (Y :
    ProjectedValues) (p : SideOrders) (hp : SideOrders.total p = 4) :
    graphQuotient P Y p = graphSum P Y.pauli p + (chargeProducts.map (productTerm P Y p)).sum := by
  rw [graphQuotient, mul_eq_sum_orderTerm hd _ _ _ p hp.le, hp, Finset.sum_range_succ,
    sum_chargeProducts hd P Y p hp, sum_orderTerm_four hd P Y p hp, add_comm]

private theorem mem_setOrders_iff (p : SideOrders) (s : SetIndex) : p ∈ setOrders s ↔
    SideOrders.sort p = setType s := by
  refine ⟨fun h => (mem_setOrders h).2.2.2.2, ?_⟩
  intro h
  change p ∈ ({setType s, ((setType s).1,(setType s).2.2,(setType s).2.1)} :
    Finset SideOrders)
  rw [← h]
  rcases le_total p.2.1 p.2.2 with he | he
  · simp [SideOrders.sort, min_eq_left he, max_eq_right he]
  · simp [SideOrders.sort, min_eq_right he, max_eq_left he]

private theorem sum_productTerm (P : Params) (Y : ProjectedValues) (s : SetIndex) (L :
    List EntryProduct) :
    (∑ p ∈ setOrders s, (L.map (productTerm P Y p)).sum) =
      ((L.filter fun a => SideOrders.sort a.orders == setType s).map (productValue P Y)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [filter_sum] at ih ⊢
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    congr 1
    simp only [productTerm, Finset.sum_ite_eq, mem_setOrders_iff, beq_iff_eq]

private theorem sum_value_eq (P : Params) (Y : ProjectedValues) (L : List EntryProduct) :
    (L.map (EntryProduct.value P Y)).sum = (L.map (productValue P Y)).sum / 256 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, add_div]
    congr 1
    unfold EntryProduct.value productValue chargeWeight
    ring

/-- **The graphs and products of a set give its coefficient in the quotient of the two graph
series.** -/
theorem setValueIsQuotient {s : SetIndex} (hd : TotalEntryOrders) (hg : SetEntriesPerm s) :
    SetValueIsQuotient s := by
  intro P hp Y
  rw [setGraphValue, setMoment_eq_setCoefficient hp Y.pauli hg, setCoefficient, setCoefficient,
    Finset.sum_congr rfl (fun p h => graphQuotient_eq_sum hd P Y p (mem_setOrders h).1),
    Finset.sum_add_distrib, add_div, sum_value_eq,
    sum_productTerm P Y s chargeProducts]
  rfl

end

end QED.FourLoop.GroupV.Link

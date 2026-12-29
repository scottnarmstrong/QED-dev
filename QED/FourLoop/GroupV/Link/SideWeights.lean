/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import QED.FourLoop.GroupV.Link.CodeOrders

/-!
# The sum over the counterterms on each side
-/

@[expose] public section

open QED.OrderNine (Ct)
open PowerSeries (coeff)

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- Read a product of power series as the convolution of their coefficients. -/
private theorem coeff_mul_range (A B : PowerSeries ℂ) (d : ℕ) :
    coeff d (A * B) = ∑ i ∈ Finset.range (d + 1), coeff i A * coeff (d - i) B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The convolution in the plan maps to multiplication of power series. -/
private theorem mk_conv_aux (a b : Coefficients) :
    PowerSeries.mk (convolution a b) = PowerSeries.mk a * PowerSeries.mk b := by
  apply PowerSeries.ext
  intro d
  simp [coeff_mul_range, convolution]

/-- Repeated convolution maps to powers of power series. -/
private theorem mk_power (a : Coefficients) (n : ℕ) :
    PowerSeries.mk (convolutionPower a n) = PowerSeries.mk a ^ n := by
  induction n with
  | zero =>
    apply PowerSeries.ext
    intro d
    simp [convolutionPower, unitCoefficients]
  | succ n ih =>
    rw [convolutionPower, mk_conv_aux, ih, pow_succ']

/-- The coefficients of `1 + δ₁`. -/
private def vertexSeries_aux (D : Ct) : PowerSeries ℂ := PowerSeries.mk (vertexSeries D)

/-- A line with `k` mass insertions, as a power series. -/
private def gapSeries (D : Ct) (k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk (reciprocal (kineticSeries D)) * PowerSeries.mk (massSeries D) ^ k

/-- One side of the external vertex, as a power series. -/
private def sideSeries (D : Ct) (n j : ℕ) : PowerSeries ℂ :=
  (vertexSeries_aux D * PowerSeries.mk (reciprocal (kineticSeries D))) ^ n * PowerSeries.mk
      (massSeries D) ^ j

/-- The coefficients of a side series are the factors in the stated goal. -/
private theorem coeff_sideSeries (D : Ct) (n j d : ℕ) :
    coeff d (sideSeries D n j) = sideWeight D n j d := by
  rw [← PowerSeries.coeff_mk d (sideWeight D n j)]
  simp only [sideWeight, mk_conv_aux, mk_power, sideSeries, vertexSeries_aux]

/-- A vertex and one gap add one site and the gap's mass insertions. -/
private theorem sideSeries_succ (D : Ct) (n j k : ℕ) :
    (vertexSeries_aux D * gapSeries D k) * sideSeries D n j = sideSeries D (n + 1) (k + j) := by
  simp only [gapSeries, sideSeries, pow_succ, pow_add]
  ac_rfl

/-- The sum of a function over a list. -/
private def listSum {α : Type} (xs : List α) (f : α → ℂ) : ℂ := (xs.map f).sum

/-- Replace the summand on the elements that occur in the list. -/
private theorem listSum_congr {α : Type} {xs : List α} {f g : α → ℂ}
    (h : ∀ x ∈ xs, f x = g x) : listSum xs f = listSum xs g :=
  congrArg List.sum (List.map_congr_left h)

private theorem listSum_map {α β : Type} (xs : List α) (f : α → β) (w : β → ℂ) :
    listSum (xs.map f) w = listSum xs (fun x => w (f x)) := by
  rw [listSum, List.map_map]
  rfl

/-- Sum over the outer list after summing over each inner list. -/
private theorem listSum_flatMap {α β : Type} (xs : List α) (f : α → List β) (w : β → ℂ) :
    listSum (xs.flatMap f) w = listSum xs (fun x => listSum (f x) w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [listSum, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] using congrArg ((listSum (f x) w) + ·) ih

/-- Summing over a list range agrees with summing over the corresponding finset. -/
private theorem listSum_range (n : ℕ) (w : ℕ → ℂ) :
    listSum (List.range n) w = ∑ i ∈ Finset.range n, w i := by
  induction n with
  | zero => simp [listSum]
  | succ n ih =>
    rw [List.range_succ, Finset.sum_range_succ, ← ih]
    simp [listSum]

/-- List sums with a degree bound can be grouped by degree. -/
private theorem listSum_by_degree {α : Type} (xs : List α) (degree : α → ℕ)
    (w : α → ℂ) (f : Coefficients) (d : ℕ) :
    listSum (xs.filter fun x => degree x ≤ d) (fun x => w x * f (d - degree x)) =
      ∑ i ∈ Finset.range (d + 1),
        listSum (xs.filter fun x => degree x == i) w * f (d - i) := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    have hhead :
        (∑ i ∈ Finset.range (d + 1), if degree x = i then w x * f (d - i) else 0) =
          if degree x ≤ d then w x * f (d - degree x) else 0 := by
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range, Nat.lt_succ_iff]
    have hstep (i : ℕ) :
        listSum ((x :: xs).filter fun y => degree y == i) w * f (d - i) =
          (if degree x = i then w x * f (d - i) else 0) +
            listSum (xs.filter fun y => degree y == i) w * f (d - i) := by
      by_cases hx : degree x = i <;> simp [listSum, hx, add_mul]
    simp_rw [hstep, Finset.sum_add_distrib, hhead, ← ih]
    by_cases hx : degree x ≤ d <;> simp [listSum, hx]

/-- The factor of a vertex and of the line after it. -/
private def tileWeight (D : Ct) (k : ℕ) (t : SiteContacts) : ℂ :=
  vertexSeries D t.1 * insertionCoeff D t.2 k

/-- The outgoing gap at a site consumes part of the available degree. -/
private theorem sum_contacts (hgap : SumInsertionCoeff) (D : Ct) (k d : ℕ) (B : PowerSeries ℂ)
    (hd : d ≤ 3) :
    listSum (lineContacts.filter fun L => L.sum ≤ d)
      (fun L => insertionCoeff D L k * coeff (d - L.sum) B) = coeff d (gapSeries D k * B) := by
  rw [listSum_by_degree lineContacts List.sum (fun L => insertionCoeff D L k) (fun i => coeff i B),
    coeff_mul_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 3 := by
    have := Finset.mem_range.mp hi
    omega
  rw [show listSum (lineContacts.filter fun L => L.sum == i) (fun L => insertionCoeff D L k) =
      convolution (reciprocal (kineticSeries D)) (convolutionPower (massSeries D) k) i from hgap D
          i k hi']
  simp only [gapSeries, ← mk_power, ← mk_conv_aux, PowerSeries.coeff_mk]

/-- A tile adds a vertex and its gap before the remaining sites. -/
private theorem sum_tiles (hgap : SumInsertionCoeff) (D : Ct) (k d : ℕ) (B : PowerSeries ℂ)
    (hd : d ≤ 3) :
    listSum (siteContactsUpTo d) (fun t => tileWeight D k t * coeff (d - spend t) B) =
      coeff d ((vertexSeries_aux D * gapSeries D k) * B) := by
  change listSum (((List.range (d + 1)).flatMap fun v => lineContacts.map fun L => (v, L)).filter
      fun t => spend t ≤ d) _ = _
  rw [List.filter_flatMap, listSum_flatMap, listSum_range, mul_assoc, coeff_mul_range]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' : v ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  rw [List.filter_map]
  have hfilter : lineContacts.filter ((fun t : SiteContacts => decide (spend t ≤ d)) ∘ fun L => (v,
      L)) =
      lineContacts.filter (fun L => L.sum ≤ d - v) := by
    apply List.filter_congr
    intro L _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, decide_eq_true_eq]
    change v + L.sum ≤ d ↔ L.sum ≤ d - v
    exact (Nat.le_sub_iff_add_le' hv').symm
  have hdegrees (L : List ℕ) : d - (v + L.sum) = d - v - L.sum := by omega
  rw [hfilter, listSum_map]
  simp only [vertexSeries_aux, PowerSeries.coeff_mk]
  change listSum (lineContacts.filter fun L => L.sum ≤ d - v)
      (fun L => vertexSeries D v * insertionCoeff D L k * coeff (d - (v + L.sum)) B) = _
  simp only [listSum, hdegrees, mul_assoc, List.sum_map_mul_left]
  exact congrArg (vertexSeries D v * ·) (sum_contacts hgap D k (d - v) B (by omega))

/-- The tile enumerator spends at most the given degree at its first site. -/
private theorem grade_le_of_mem_tiles {d : ℕ} {t : SiteContacts} (h : t ∈ siteContactsUpTo d) :
    spend t ≤ d :=
  of_decide_eq_true (List.mem_filter.mp h).2

/-- Extend the powers to natural indices to work directly with the list recursion. -/
private def rowWeight (D : Ct) (n : ℕ) (a : ℕ → ℕ) (row : Contacts) : ℂ :=
  ∏ i ∈ Finset.range n, tileWeight D (a i) (contactsAt row i)

private theorem atSite_cons_zero (t : SiteContacts) (row : Contacts) : contactsAt (t :: row) 0 =
    t := rfl

private theorem atSite_cons_succ (t : SiteContacts) (row : Contacts) (i : ℕ) :
    contactsAt (t :: row) (i + 1) = contactsAt row i := rfl

/-- Separate the first tile from the product of the remaining weights. -/
private theorem rowWeight_cons (D : Ct) (n : ℕ) (a : ℕ → ℕ) (t : SiteContacts) (row : Contacts) :
    rowWeight D (n + 1) a (t :: row) =
      tileWeight D (a 0) t * rowWeight D n (fun i => a (i + 1)) row := by
  rw [rowWeight, Finset.prod_range_succ', mul_comm]
  rfl

/-- With a fixed first tile, its weight comes out of the sum over tails. -/
private theorem sum_cons_rows (D : Ct) (n : ℕ) (a : ℕ → ℕ) (t : SiteContacts) (rows :
    List Contacts) :
    listSum (rows.map (t :: ·)) (rowWeight D (n + 1) a) =
      tileWeight D (a 0) t * listSum rows (rowWeight D n (fun i => a (i + 1))) := by
  simp only [listSum, List.map_map, Function.comp_def, rowWeight_cons, List.sum_map_mul_left]

/-- The number of mass insertions on the first `n` lines. -/
private def insertions (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, a i

/-- Separate the first gap's insertions from the sum on the remaining gaps. -/
private theorem insertions_succ (a : ℕ → ℕ) (n : ℕ) :
    insertions a (n + 1) = a 0 + insertions (fun i => a (i + 1)) n := by
  rw [insertions, Finset.sum_range_succ', add_comm]
  rfl

/-- An ordinary segment with n gaps has one extra vertex at the end. -/
private theorem sum_segment (hgap : SumInsertionCoeff) (D : Ct) (n : ℕ) (a : ℕ → ℕ) (d : ℕ)
    (ha : a n = 0) (hd : d ≤ 3) :
    listSum (contactsOfOrder (n + 1) d) (rowWeight D (n + 1) a) =
      coeff d (sideSeries D n (insertions a (n + 1)) * vertexSeries_aux D) := by
  induction n generalizing a d with
  | zero =>
    simp [contactsOfOrder, listSum, rowWeight, tileWeight, atSite_cons_zero, insertions, ha,
        insertionCoeff,
      unitCoefficients, sideSeries, vertexSeries_aux]
  | succ n ih =>
    rw [contactsOfOrder, listSum_flatMap]
    simp only [sum_cons_rows]
    let B := sideSeries D n (insertions (fun i => a (i + 1)) (n + 1)) * vertexSeries_aux D
    change listSum (siteContactsUpTo d) (fun t => tileWeight D (a 0) t *
      listSum (contactsOfOrder (n + 1) (d - spend t)) (rowWeight D (n + 1) (fun i => a (i + 1)))) =
          _
    calc
      _ = listSum (siteContactsUpTo d) (fun t => tileWeight D (a 0) t * coeff (d - spend t) B) := by
        apply listSum_congr
        intro t _
        rw [ih (fun i => a (i + 1)) (d - spend t) ha (by omega)]
      _ = _ := by
        rw [sum_tiles hgap D (a 0) d B hd]
        dsimp only [B]
        rw [← mul_assoc, sideSeries_succ, insertions_succ a (n + 1)]

/-- The degree of the first c tiles, including the gap after each tile. -/
private def prefixGrade (c : ℕ) (row : Contacts) : ℕ :=
  ∑ i ∈ Finset.range c, spend (contactsAt row i)

private theorem prefixGrade_cons (c : ℕ) (t : SiteContacts) (row : Contacts) :
    prefixGrade (c + 1) (t :: row) = prefixGrade c row + spend t := by
  simp only [prefixGrade, Finset.sum_range_succ', atSite_cons_zero, atSite_cons_succ]

/-- Every enumerated row spends its full degree budget. -/
private theorem grade_decs (n d : ℕ) (row : Contacts) (hrow : row ∈ contactsOfOrder (n + 1) d) :
    prefixGrade (n + 1) row = d := by
  induction n generalizing row d with
  | zero =>
    change row ∈ [[(d, [])]] at hrow
    rw [List.mem_singleton.mp hrow]
    simp [prefixGrade, spend, atSite_cons_zero]
  | succ n ih =>
    rw [contactsOfOrder] at hrow
    obtain ⟨t, ht, hmap⟩ := List.mem_flatMap.mp hrow
    obtain ⟨tail, ht_mem, hcons⟩ := List.mem_map.mp hmap
    subst row
    rw [prefixGrade_cons, ih _ _ ht_mem]
    change d - spend t + spend t = d
    exact Nat.sub_add_cancel (grade_le_of_mem_tiles ht)

/-- Lowering the degree bound filters the enumerator in its original order. -/
private theorem filter_tiles (l d : ℕ) (h : l ≤ d) :
    (siteContactsUpTo d).filter (fun t => spend t ≤ l) = siteContactsUpTo l := by
  unfold siteContactsUpTo
  rw [List.filter_filter]
  have hp (t : SiteContacts) : (decide (spend t ≤ l) && decide (spend t ≤ d)) =
      decide (spend t ≤ l) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  change ((List.range (d + 1)).flatMap fun v => lineContacts.map fun L => (v, L)).filter
    (fun t => decide (spend t ≤ l) && decide (spend t ≤ d)) = _
  simp only [hp]
  have he : d + 1 = l + 1 + (d - l) := by omega
  rw [he, List.range_add, List.flatMap_append, List.filter_append]
  have hnil :
      (((List.range (d - l)).map ((l + 1) + ·)).flatMap
        fun v => lineContacts.map fun L => (v, L)).filter (fun t => spend t ≤ l) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    obtain ⟨v, hv, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨L, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    simp only [decide_eq_true_eq]
    change ¬ l + 1 + i + L.sum ≤ l
    omega
  rw [hnil, List.append_nil]
  rfl

/-- At the probe there are only gap contacts to enumerate. -/
private theorem probe_tiles (d : ℕ) :
    (siteContactsUpTo d).filter (fun t => t.1 == 0) =
      (lineContacts.filter fun L => L.sum ≤ d).map fun L => (0, L) := by
  unfold siteContactsUpTo
  rw [List.filter_filter, List.filter_flatMap, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map]
  simp [List.filter_map, Function.comp_def]

private theorem flatMap_filter_eq {α β : Type} (xs : List α) (p : α → Bool) (f : α → List β) :
    (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : p x <;> simp [hx, ih]

/-- Select the probe vertex and the left budget from rows with a fixed total degree. -/
private def selected (n c l r : ℕ) : List Contacts :=
  (contactsOfOrder n (l + r)).filter fun row => (contactsAt row c).1 == 0 && prefixGrade c row == l

/-- At a left site, the tile uses only the left budget. -/
private theorem selected_cons (n c l r : ℕ) :
    selected (n + 2) (c + 1) l r =
      (siteContactsUpTo l).flatMap fun t => (selected (n + 1) c (l - spend t) r).map (t :: ·) := by
  unfold selected
  rw [contactsOfOrder, List.filter_flatMap, ← filter_tiles l (l + r) (by omega), flatMap_filter_eq]
  apply congrArg ((siteContactsUpTo (l + r)).flatMap)
  funext t
  rw [List.filter_map]
  by_cases ht : spend t ≤ l
  · have hd : l + r - (t.1 + t.2.sum) = l - spend t + r := by
      change l + r - spend t = l - spend t + r
      omega
    rw [ite_eq_left (decide_eq_true ht), hd]
    apply congrArg (List.map (t :: ·))
    apply List.filter_congr
    intro row _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, atSite_cons_succ, prefixGrade_cons, Bool.and_eq_true,
      beq_iff_eq]
    omega
  · rw [ite_eq_right (by simpa using ht)]
    apply List.map_eq_nil_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro row _
    simp only [Function.comp_apply, atSite_cons_succ, prefixGrade_cons, Bool.and_eq_true,
      beq_iff_eq]
    omega

/-- With no left sites, the first tile contributes the probe's outgoing gap. -/
private theorem selected_probe (n r : ℕ) :
    selected (n + 2) 0 0 r =
      (lineContacts.filter fun L => L.sum ≤ r).flatMap fun L =>
        (contactsOfOrder (n + 1) (r - L.sum)).map ((0, L) :: ·) := by
  have hprefix (row : Contacts) : prefixGrade 0 row = 0 := by simp [prefixGrade]
  simp only [selected, Nat.zero_add, hprefix, beq_self_eq_true, Bool.and_true]
  rw [contactsOfOrder, List.filter_flatMap]
  have hfilter (t : SiteContacts) :
      ((contactsOfOrder (n + 1) (r - (t.1 + t.2.sum))).map (t :: ·)).filter
          (fun row => (contactsAt row 0).1 == 0) =
        if t.1 == 0 then (contactsOfOrder (n + 1) (r - (t.1 + t.2.sum))).map (t :: ·) else [] := by
    rw [List.filter_map]
    by_cases ht : t.1 = 0 <;> simp [Function.comp_def, atSite_cons_zero, ht]
  simp_rw [hfilter]
  rw [← flatMap_filter_eq, probe_tiles, List.flatMap_map]
  simp only [Nat.zero_add]

private theorem vertex_zero (D : Ct) : vertexSeries D 0 = 1 := by
  simp [vertexSeries, unitCoefficients, countertermCoeff]

/-- Multiply the probe gap and the segment strictly to its right. -/
private theorem sum_right (hgap : SumInsertionCoeff) (D : Ct) (s : ℕ) (a : ℕ → ℕ) (r : ℕ)
    (ha : a (s + 1) = 0) (hr : r ≤ 3) :
    listSum (selected (s + 2) 0 0 r) (rowWeight D (s + 2) a) =
      coeff r (sideSeries D (s + 1) (insertions a (s + 2))) := by
  rw [selected_probe, listSum_flatMap]
  simp only [sum_cons_rows, tileWeight, vertex_zero, one_mul]
  let B := sideSeries D s (insertions (fun i => a (i + 1)) (s + 1)) * vertexSeries_aux D
  calc
    _ = listSum (lineContacts.filter fun L => L.sum ≤ r)
        (fun L => insertionCoeff D L (a 0) * coeff (r - L.sum) B) := by
      apply listSum_congr
      intro L _
      rw [sum_segment hgap D s (fun i => a (i + 1)) (r - L.sum) ha (by omega)]
    _ = coeff r (gapSeries D (a 0) * B) := sum_contacts hgap D (a 0) r B hr
    _ = _ := by
      rw [insertions_succ a (s + 1), ← sideSeries_succ]
      dsimp only [B]
      congr 1
      ac_rfl

/-- Recursing over the left sites leaves the right coefficient fixed. -/
private theorem sum_selected (hgap : SumInsertionCoeff) (D : Ct) (c s : ℕ) (a : ℕ → ℕ) (l r : ℕ)
    (ha : a (c + (s + 1)) = 0) (hd : l + r ≤ 3) :
    listSum (selected (c + (s + 2)) c l r) (rowWeight D (c + (s + 2)) a) =
      coeff l (sideSeries D c (insertions a c)) *
        coeff r (sideSeries D (s + 1) (insertions (fun i => a (c + i)) (s + 2))) := by
  induction c generalizing a l with
  | zero =>
    simp only [Nat.zero_add] at ha ⊢
    have hunit : sideSeries D 0 (insertions a 0) = 1 := by simp [sideSeries, insertions]
    rw [hunit]
    by_cases hl : l = 0
    · subst l
      simpa only [PowerSeries.coeff_zero_one, one_mul] using sum_right hgap D s a r ha (by omega)
    · have hz : ((0 : ℕ) == l) = false := beq_eq_false_iff_ne.mpr (Ne.symm hl)
      simp [selected, prefixGrade, listSum, hl, hz]
  | succ c ih =>
    have hn : (c + 1) + (s + 2) = (c + (s + 2)) + 1 := by omega
    have hselect : selected ((c + (s + 2)) + 1) (c + 1) l r =
        (siteContactsUpTo l).flatMap fun t => (selected (c + (s +
            2)) c (l - spend t) r).map (t :: ·) :=
      selected_cons (c + (s + 1)) c l r
    rw [hn, hselect, listSum_flatMap]
    simp only [sum_cons_rows]
    let B := sideSeries D c (insertions (fun i => a (i + 1)) c)
    let R := coeff r (sideSeries D (s + 1) (insertions (fun i => a ((c + 1) + i)) (s + 2)))
    have ha' : a (c + (s + 1) + 1) = 0 := by
      rwa [show c + (s + 1) + 1 = (c + 1) + (s + 1) by omega]
    have hshift : (fun i => a (c + i + 1)) = (fun i => a ((c + 1) + i)) := by
      funext i
      congr 1
      omega
    calc
      _ = listSum (siteContactsUpTo l) (fun t => (tileWeight D (a 0) t * coeff (l - spend t) B) *
          R) := by
        apply listSum_congr
        intro t _
        rw [ih (fun i => a (i + 1)) (l - spend t) ha' (by omega)]
        simp only [B, R, hshift, mul_assoc]
      _ = coeff l ((vertexSeries_aux D * gapSeries D (a 0)) * B) * R := by
        have hs := List.sum_map_mul_right (siteContactsUpTo l)
          (fun t => tileWeight D (a 0) t * coeff (l - spend t) B) R
        change listSum (siteContactsUpTo l) _ = _
        rw [show listSum (siteContactsUpTo l) _ =
          listSum (siteContactsUpTo l) (fun t => tileWeight D (a 0) t * coeff (l - spend t) B) * R
              from hs,
          sum_tiles hgap D (a 0) l B (by omega)]
      _ = _ := by
        dsimp only [B, R]
        rw [sideSeries_succ, insertions_succ a c]

/-- An ordinary probe lets the left and right degrees account for the full row. -/
private theorem prefix_add_right (u : PlacedWord) (row : Contacts) (hcut : u.cut < u.sites.length)
    (hprobe : (contactsAt row u.cut).1 = 0) :
    prefixGrade u.cut row + outgoingContacts u row = prefixGrade u.sites.length row := by
  have hv :
      (∑ i ∈ Finset.Ico (u.cut + 1) u.sites.length, (contactsAt row i).1) =
        ∑ i ∈ Finset.Ico u.cut u.sites.length, (contactsAt row i).1 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hcut, hprobe, zero_add]
  rw [outgoingContacts, hv, ← Finset.sum_add_distrib]
  exact Finset.sum_range_add_sum_Ico (fun i => spend (contactsAt row i)) hcut.le

/-- Once the total and the left budget are fixed, the right budget follows. -/
private theorem filter_grades_eq_selected (u : PlacedWord) (l r : ℕ) (hcut :
    u.cut < u.sites.length) :
    (contactsOfOrder u.sites.length (l + r)).filter
        (fun row => isCore u row && incomingContacts u row == l && outgoingContacts u row == r) =
      selected u.sites.length u.cut l r := by
  unfold selected
  apply List.filter_congr
  intro row hrow
  apply Bool.eq_iff_iff.mpr
  simp only [isCore, Bool.and_eq_true, beq_iff_eq]
  change ((contactsAt row u.cut).1 = 0 ∧ prefixGrade u.cut row = l) ∧ outgoingContacts u row = r ↔ _
  constructor
  · exact And.left
  · rintro ⟨hprobe, hleft⟩
    have hn : u.sites.length = (u.sites.length - 1) + 1 := by omega
    have htotal : prefixGrade u.sites.length row = l + r := by
      rw [hn] at hrow ⊢
      exact grade_decs _ _ _ hrow
    have hsum := prefix_add_right u row hcut hprobe
    exact ⟨⟨hprobe, hleft⟩, by omega⟩

/-- A legal Pauli key has a photon and at least one site after the probe. -/
private theorem fits_pauli (u : PlacedWord) (hu : u.IsFor .pauli) :
    1 ≤ u.photonCount ∧ u.cut + 1 < u.sites.length := by
  refine ⟨Finset.card_pos.mpr hu.1.1, ?_⟩
  rcases u with ⟨w, p⟩
  cases p with
  | none =>
    have hf : false = true := hu.2.2
    cases hf
  | some c =>
    have hc : c < w.length := hu.2.1.2
    have hn : (markedWord w (some c)).length = w.length + 1 := by
      simp only [markedWord, List.length_append, List.length_map, List.length_take,
          List.length_cons,
        List.length_nil, List.length_drop, min_eq_left hc.le]
      omega
    change c + 1 < (markedWord w (some c)).length
    omega

/-- The mass insertions, continued by zero. -/
private def extendedPowers (u : PlacedWord) (a : u.Insertions) (i : ℕ) : ℕ :=
  if h : i < u.sites.length then (a ⟨i, h⟩).val else 0

/-- The product over a range agrees with the original finite-index product. -/
private theorem weight_eq_rowWeight (D : Ct) (u : PlacedWord) (a : u.Insertions) (row : Contacts) :
    insertionWeight D u row a = rowWeight D u.sites.length (extendedPowers u a) row := by
  rw [insertionWeight, rowWeight, Finset.prod_range]
  simp [extendedPowers, tileWeight]

/-- Rewrite the jet constraints as insertion sums on the two contiguous sides. -/
private theorem jets_insertions (u : PlacedWord) (j k : ℕ) (a : u.Insertions) (ha :
    a ∈ u.massOrders j k)
    (hcut : u.cut < u.sites.length) :
    extendedPowers u a (u.sites.length - 1) = 0 ∧ insertions (extendedPowers u a) u.cut = j ∧
      insertions (fun i => extendedPowers u a (u.cut + i)) (u.sites.length - u.cut) = k := by
  unfold PlacedWord.massOrders Reference.massOrders at ha
  rcases (Finset.mem_filter.mp ha).2 with ⟨hlast, hleft, hright⟩
  have hi : u.sites.length - 1 < u.sites.length := by omega
  let i : Fin u.sites.length := ⟨u.sites.length - 1, hi⟩
  have hzero : a i = 0 := hlast i (by dsimp [i]; omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [extendedPowers, hi, show (⟨u.sites.length - 1, hi⟩ : Fin u.sites.length) = i from rfl,
      hzero]
  · calc
      insertions (extendedPowers u a) u.cut =
          ∑ i ∈ Finset.range u.sites.length, if i < u.cut then extendedPowers u a i else 0 := by
        rw [← Finset.sum_filter, insertions]
        congr 1
        ext i
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      _ = j := by
        rw [Finset.sum_range]
        simpa [extendedPowers] using hleft
  · calc
      insertions (fun i => extendedPowers u a (u.cut + i)) (u.sites.length - u.cut) =
          ∑ i ∈ Finset.Ico u.cut u.sites.length, extendedPowers u a i :=
        (Finset.sum_Ico_eq_sum_range (extendedPowers u a) u.cut u.sites.length).symm
      _ = ∑ i ∈ Finset.range u.sites.length, if u.cut ≤ i then extendedPowers u a i else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp [Finset.mem_Ico, and_comm]
      _ = k := by
        rw [Finset.sum_range]
        simpa [extendedPowers] using hright

/-- All counterterms with given orders on the two sides together give the product of two factors,
one for each side; from the statements it depends on. -/
theorem sum_insertionWeight_sides_of : SumInsertionCoeff → SumInsertionWeightSides := by
  intro hgap D u hu l r hdeg j k _ a ha
  dsimp only
  obtain ⟨horder, hcut⟩ := fits_pauli u hu
  obtain ⟨hlast, hj, hk⟩ := jets_insertions u j k a ha (by omega)
  let s := u.sites.length - u.cut - 2
  have hn : u.sites.length = u.cut + (s + 2) := by dsimp [s]; omega
  have hd : l + r ≤ 3 := by omega
  rw [filter_grades_eq_selected u l r (by omega)]
  simp only [weight_eq_rowWeight, ← coeff_sideSeries]
  rw [← hj, ← hk, hn]
  have hs : u.cut + (s + 2) - 1 - u.cut = s + 1 := by omega
  have hp : u.cut + (s + 2) - u.cut = s + 2 := by omega
  rw [hs, hp]
  apply sum_selected hgap D u.cut s (extendedPowers u a) l r _ hd
  rwa [show u.cut + (s + 1) = u.sites.length - 1 by omega]

end

end QED.FourLoop.GroupV.Link

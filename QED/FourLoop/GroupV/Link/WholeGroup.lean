/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SumOfSets
import QED.FourLoop.GroupV.SumOfSetsFromWords
import QED.FourLoop.GroupV.Link.AllSets
import QED.FourLoop.GroupV.Link.ExternalCounterterm

/-!
# The six sets together are group V

At fixed regulators the magnetic moment of all graphs with one open line, with the counterterms of
group V, is the sum of the six regulated integrals (`isSumOfSets`).

The sum over loop graphs with and without a counterterm at the external vertex is the product of
`1 + δ₁` and the series for loop graphs with an ordinary external vertex. The insertions alone
supply the factor `δ₁`. The charge condition makes `1 + δ₁` the inverse of the charge series
through order three. This suffices at order four because the magnetic moment has no constant term.

For graphs with an ordinary external vertex, divide the magnetic moment series by the charge
series. The six sets sort the fourth coefficient of this quotient by the numbers of photons across
the external vertex and on its two sides. Each set contains its share of the inverse charge.
The proof compares the external counterterm with the sum of the six sets.
-/

public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open QED.OpenCatalogue.Routing (Soft)
open Filter Topology
open scoped Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-! ### Series in the total order -/

/-- The side orders with total order `n`. -/
private def ordersOfTotal (n : ℕ) : Finset SideOrders :=
  (SideOrders.below (n, n, n)).filter fun p => SideOrders.total p = n

private theorem mem_ordersOfTotal {n : ℕ} {p : SideOrders} :
    p ∈ ordersOfTotal n ↔ SideOrders.total p = n := by
  rw [ordersOfTotal, Finset.mem_filter, mem_below, and_iff_right_iff_imp]
  intro h
  unfold SideOrders.total at h
  exact ⟨show p.1 ≤ n by omega, show p.2.1 ≤ n by omega, show p.2.2 ≤ n by omega⟩

/-- The sums of the coefficients with the same total order. -/
private def byTotal (a : OrderSeries) : Coefficients := fun n => ∑ p ∈ ordersOfTotal n, a p

private theorem byTotal_mul (a b : OrderSeries) :
    byTotal (OrderSeries.mul a b) = convolution (byTotal a) (byTotal b) := by
  funext n
  simp only [byTotal, OrderSeries.mul, convolution, Finset.sum_mul_sum]
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨SideOrders.total x.2, x.2, x.1 - x.2⟩)
    (fun x => ⟨x.2.1 + x.2.2, x.2.1⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨p, r⟩ h
    simp only [Finset.mem_sigma, mem_ordersOfTotal, mem_below, Finset.mem_range] at h ⊢
    obtain ⟨hp, h1, h2, h3⟩ := h
    unfold SideOrders.total at hp ⊢
    refine ⟨by omega, trivial, ?_⟩
    change (p.1 - r.1) + (p.2.1 - r.2.1) + (p.2.2 - r.2.2) = _
    omega
  · rintro ⟨i, r, s⟩ h
    simp only [Finset.mem_sigma, mem_ordersOfTotal, mem_below, Finset.mem_range] at h ⊢
    obtain ⟨hi, hr, hs⟩ := h
    unfold SideOrders.total at hr hs ⊢
    refine ⟨?_, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    change (r.1 + s.1) + (r.2.1 + s.2.1) + (r.2.2 + s.2.2) = _
    omega
  · rintro ⟨p, r⟩ h
    simp only [Finset.mem_sigma, mem_below] at h
    obtain ⟨-, h1, h2, h3⟩ := h
    have : r + (p - r) = p := Prod.ext (Nat.add_sub_cancel' h1)
      (Prod.ext (Nat.add_sub_cancel' h2) (Nat.add_sub_cancel' h3))
    simp only [this]
  · rintro ⟨i, r, s⟩ h
    simp only [Finset.mem_sigma, mem_ordersOfTotal] at h
    obtain ⟨-, rfl, -⟩ := h
    have : r + s - r = s := Prod.ext (Nat.add_sub_cancel_left ..)
      (Prod.ext (Nat.add_sub_cancel_left ..) (Nat.add_sub_cancel_left ..))
    simp only [this]

private theorem byTotal_one : byTotal OrderSeries.one = unitCoefficients := by
  funext n
  simp only [byTotal, OrderSeries.one, unitCoefficients, Finset.sum_ite_eq', mem_ordersOfTotal]
  exact if_congr eq_comm rfl rfl

private theorem byTotal_add (a b : OrderSeries) : byTotal (a + b) = byTotal a + byTotal b :=
  funext fun _ => Finset.sum_add_distrib

private theorem byTotal_sub (a b : OrderSeries) : byTotal (a - b) = byTotal a - byTotal b :=
  funext fun _ => Finset.sum_sub_distrib _ _

private theorem byTotal_inv (a : OrderSeries) :
    byTotal (OrderSeries.inv a) = reciprocal (byTotal a) := by
  have hpow (j : ℕ) : byTotal (OrderSeries.pow (OrderSeries.one - a) j) =
      convolutionPower (unitCoefficients - byTotal a) j := by
    induction j with
    | zero => exact byTotal_one
    | succ j ih => rw [OrderSeries.pow, byTotal_mul, ih, byTotal_sub, byTotal_one, convolutionPower]
  rw [reciprocal]
  simp only [← hpow]
  funext n
  simp only [byTotal, OrderSeries.inv, Finset.sum_apply]
  exact Finset.sum_comm

/-- **The six sets contain each triple of side orders of total order four once**, if at least one
photon crosses the external vertex. -/
private theorem sum_setCoefficient {a : OrderSeries} (ha : ∀ p, p.1 = 0 → a p = 0) :
    ∑ s, setCoefficient s a = byTotal a 4 / 256 := by
  have hdisj : ∀ s t : SetIndex, s ≠ t → Disjoint (setOrders s) (setOrders t) := by decide
  have hunion : Finset.univ.biUnion setOrders = (ordersOfTotal 4).filter fun p => 0 < p.1 := by
    decide
  simp only [setCoefficient, ← Finset.sum_div]
  rw [← Finset.sum_biUnion fun s _ t _ => hdisj s t, hunion, byTotal, Finset.sum_filter_of_ne]
  intro p _ h
  exact Nat.pos_of_ne_zero fun h0 => h (ha p h0)

/-! ### The graphs whose external vertex carries no counterterm -/

private theorem sum_contactOrder {m d : ℕ} {r : Contacts} (hr : r ∈ contactsOfOrder m d) :
    ∑ i ∈ Finset.range m, ((contactsAt r i).1 + (contactsAt r i).2.sum) = d := by
  induction m using Nat.twoStepInduction generalizing d r with
  | zero => by_cases h : d = 0 <;> simp_all [contactsOfOrder]
  | one =>
    obtain rfl := List.mem_singleton.mp hr
    simp [contactsAt]
  | more m _ ih =>
    rw [contactsOfOrder] at hr
    obtain ⟨t, ht, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hr
    have hle : t.1 + t.2.sum ≤ d := of_decide_eq_true (List.mem_filter.mp ht).2
    rw [Finset.sum_range_succ']
    change ∑ i ∈ Finset.range (m + 1), ((contactsAt tail i).1 + (contactsAt tail i).2.sum) +
      (t.1 + t.2.sum) = d
    rw [ih htail]
    omega

/-- The side orders of a word with counterterms add up to its order. -/
private theorem total_contactOrders {u : PlacedWord} {d : ℕ} {r : Contacts}
    (hc : u.cut < u.sites.length) (hr : r ∈ contactsOfOrder u.sites.length d)
    (hcore : isCore u r = true) :
    SideOrders.total (contactOrders u r) = u.photonCount + d := by
  have hword : u.photonCount = SideOrders.total (wordOrders u) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := sidesAt u.w u.cut)
      (s := u.photons) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rwa [Fin.sum_univ_three] at h
  have h0 : (contactsAt r u.cut).1 = 0 := eq_of_beq hcore
  have h := sum_contactOrder hr
  rw [← Finset.sum_range_add_sum_Ico _ hc.le, Finset.sum_add_distrib (s := Finset.Ico _ _),
    Finset.sum_eq_sum_Ico_succ_bot hc fun i => (contactsAt r i).1, h0] at h
  rw [hword]
  unfold SideOrders.total contactOrders incomingContacts outgoingContacts
  simp only [Prod.fst_add, Prod.snd_add]
  omega

private theorem sum_list_comm {A B : Type} (s : Finset A) (l : List B) (f : A → B → ℂ) :
    ∑ a ∈ s, (l.map (f a)).sum = (l.map fun b => ∑ a ∈ s, f a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The projection for the magnetic moment or for the charge. -/
private abbrev projectionOf (m : Bool) : Projection := if m then .pauli else .charge

private theorem byTotal_wordSum (P : Params) (D : Ct) (m : Bool) (k : ℕ) :
    byTotal (wordSum P D m) k = coreSum P D (projectionOf m) k := by
  have hk (p : SideOrders) (hp : p ∈ ordersOfTotal k) : wordSum P D m p =
      ∑ l ∈ Finset.Icc 1 k, ∑ u ∈ representatives true l,
        ((contactsOfOrder u.sites.length (k - u.photonCount)).map fun r =>
          if isCore u r && contactOrders u r == p then entryValue P D (projectionOf m) 1 u r
          else 0).sum := by
    unfold wordSum contactsWith
    rw [mem_ordersOfTotal.mp hp]
    simp only [sum_map_filter]
  rw [byTotal, Finset.sum_congr rfl hk, Finset.sum_comm, coreSum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hl := (Finset.mem_Icc.mp hl).2
  rw [(Finset.mem_filter.mp hu).2.1, sum_list_comm, sum_map_filter]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  cases hcore : isCore u r with
  | false => simp
  | true =>
    have hmem : contactOrders u r ∈ ordersOfTotal k := by
      rw [mem_ordersOfTotal, total_contactOrders (cut_lt_length_sites hu) hr hcore,
        (Finset.mem_filter.mp hu).2.1]
      omega
    simp only [Bool.true_and, beq_iff_eq, Finset.sum_ite_eq, hmem, ite_true]

/-- **The sum of the graphs of one total order whose external vertex carries no counterterm** is the
sum over the words. -/
private theorem byTotal_graphSum {P : Params} {D : Ct} (hP : Physical P) {m : Bool}
    {Y : EntryValues} {k : ℕ} (hk : k ≤ if m then 4 else 3)
    (hY : ∀ p, IsRelevant m p → ∀ e ∈ entriesWith p, HasProjection P D m Y e) :
    byTotal (graphSum P Y) k = coreSum P D (projectionOf m) k := by
  rw [← byTotal_wordSum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · rw [graphSum_eq_zero h]
    refine Eq.symm (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun u hu => ?_)
    have hnil : contactsWith p u = [] := by
      refine List.filter_eq_nil_iff.mpr fun r _ hr => ?_
      have hr := congrArg Prod.fst (eq_of_beq ((Bool.and_eq_true _ _).mp hr).2)
      have := crossing_pos_of_mem_placedWords hu
      change (wordOrders u).1 + 0 = p.1 at hr
      omega
    rw [hnil, List.map_nil, List.sum_nil]
  · have hrel : IsRelevant m p := ⟨h, (mem_ordersOfTotal.mp hp).trans_le hk⟩
    exact (graphSum_eq_wordSum P D hP m p hrel).2 Y (hY p hrel)

/-! ### The charge condition -/

/-- The charge of all graphs vanishes through three orders, if the counterterms satisfy the
conditions of the open line. -/
private theorem orderSum_charge_eq_zero {P : Params} {X : Ct} (hP : Physical P)
    (hX : IsOpenLineOnShell P X) {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3) :
    orderSum P X .charge 1 n = 0 := by
  have hself : TendstoOpenSelfEnergy 3 := tendsto_openSelfEnergy_of selfEnergy_codes
    openSelfEnergy_eq_sum physicalValue_eq entrySelfEnergy_eq_integral integral_rotate
    (tendsto_integral_rotatedIntegrand_of norm_rotatedIntegrand_le integrable_majorant
      physicalValue_eq) entry_treeCode
  have hcharge : TendstoOpenVertex 3 := tendsto_openVertex_of vertex_codes openVertex_eq_sum
    (isChargeOf_entry_of physicalValue_eq) entry_treeCode
  exact (orderSum_eq_zero_of 3 (.inr rfl) (selfEnergyAtShell_of hself) hcharge P X hP hX n hn
    hn3).2

/-- If `V` is the inverse of `C` through order three and `M` has no constant term, then `V M` and
`M / C` agree at order four. -/
private theorem convolution_eq_quotient {V M C : Coefficients} (hC : C 0 = 1) (hM : M 0 = 0)
    (h : ∀ n ≤ 3, convolution V C n = unitCoefficients n) :
    convolution V M 4 = convolution M (reciprocal C) 4 := by
  have h1 : (PowerSeries.X : PowerSeries ℂ) ^ 4 ∣ PowerSeries.mk V * PowerSeries.mk C - 1 := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun n hn => ?_
    rw [← mk_conv, ← mk_unit, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      h n (by omega), sub_self]
  have h2 : (PowerSeries.X : PowerSeries ℂ) ∣ PowerSeries.mk M := by
    simp [PowerSeries.X_dvd_iff, hM]
  have h3 : (PowerSeries.X : PowerSeries ℂ) ∣ 1 - PowerSeries.mk C := by
    simp [PowerSeries.X_dvd_iff, hC]
  have h4 : (PowerSeries.X : PowerSeries ℂ) ^ 5 ∣
      PowerSeries.mk V * PowerSeries.mk M - PowerSeries.mk M * PowerSeries.mk (reciprocal C) := by
    have he : PowerSeries.mk V * PowerSeries.mk M -
        PowerSeries.mk M * PowerSeries.mk (reciprocal C) =
        PowerSeries.mk V * PowerSeries.mk M * (1 - PowerSeries.mk C) ^ 5 +
        (PowerSeries.mk V * PowerSeries.mk C - 1) * PowerSeries.mk M *
          PowerSeries.mk (reciprocal C) := by
      linear_combination -(PowerSeries.mk V * PowerSeries.mk M) * mul_mk_recip C
    rw [he, pow_succ PowerSeries.X 4]
    refine dvd_add (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_right (mul_dvd_mul h1 h2) _)
    rw [← pow_succ]
    exact pow_dvd_pow_of_dvd h3 5
  have h5 := PowerSeries.X_pow_dvd_iff.mp h4 4 (by norm_num)
  rwa [← mk_conv, ← mk_conv, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero] at h5

/-! ### The magnetic moment of all graphs -/

/-- **The magnetic moment of all graphs of order four** is the sum over all words with
counterterms. -/
private theorem soft_openVertex {P : Params} (hP : Physical P) (X : Ct) :
    Soft P.m (openVertex P X 4) (unitFactor P .pauli 4 * loopSum P X .pauli 1 4) := by
  have hcodes := vertex_codes 4 (by norm_num) le_rfl
  have htree (e) (he : e ∈ vertexCatalogue 4) (hc : e.code = treeCode true 4) :
      Soft P.m (entryVertex P X e) 0 :=
    ((entry_treeCode P X hP).2 4 (by norm_num) le_rfl e he hc).2
  have hword (u r) (hur : IsEntry .pauli 4 u r) (e) (he : e ∈ vertexCatalogue 4)
      (hc : e.code = wordCode u r) :
      Soft P.m (entryVertex P X e) (unitFactor P .pauli 4 * entryValue P X .pauli 1 u r) := by
    have hn : IsOrderFor .pauli 4 := ⟨by norm_num, le_rfl⟩
    rw [← (physicalValue_eq P X hP .pauli 4 hn 1 (near_one P hP .pauli) u r hur).2]
    exact soft_entryVertex P X hP 4 hn u r hur e he hc
  have hmem {i : ℕ} (hi : i ∈ List.range 4) {u} (hu : u ∈ (representatives true (i + 1)).toList)
      {r} (hr : r ∈ contactsOfOrder u.sites.length (4 - (i + 1))) : IsEntry .pauli 4 u r := by
    have hu := Finset.mem_toList.mp hu
    have hi := List.mem_range.mp hi
    have ho := (Finset.mem_filter.mp hu).2.1
    exact ⟨by omega, by omega, by rw [ho]; exact hu, by rw [ho]; exact hr⟩
  have hcase (c : List (ℕ × ℕ)) : ∃ y, ∀ e ∈ vertexCatalogue 4, e.code = c →
      Soft P.m (entryVertex P X e) y := by
    by_cases hc : c ∈ codeList true 4
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨0, htree⟩
      · obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨u, hu, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
        exact ⟨_, hword u r (hmem hi hu hr)⟩
    · exact ⟨0, fun e he h => (hc (h ▸ hcodes.mem_iff.mp (List.mem_map_of_mem he))).elim⟩
  choose F hF using hcase
  have hval {c : List (ℕ × ℕ)} (hc : c ∈ codeList true 4) {y : ℂ}
      (h : ∀ e ∈ vertexCatalogue 4, e.code = c → Soft P.m (entryVertex P X e) y) : F c = y := by
    obtain ⟨e, he, hec⟩ := List.mem_map.mp (hcodes.mem_iff.mpr hc)
    exact (hF c e he hec).unique (h e he hec)
  have hrow (i : ℕ) (hi : i ∈ List.range 4) :
      ((((representatives true (i + 1)).toList.flatMap fun u =>
        (contactsOfOrder u.sites.length (4 - (i + 1))).map (wordCode u)).map F).sum) =
      unitFactor P .pauli 4 * ∑ u ∈ representatives true (i + 1),
        ((contactsOfOrder u.sites.length (4 - (i + 1))).map (entryValue P X .pauli 1 u)).sum := by
    rw [sum_map_flatMap, Finset.sum_map_toList, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    have hu := Finset.mem_toList.mpr hu
    exact hval (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_flatMap.mpr
      ⟨u, hu, List.mem_map_of_mem hr⟩⟩)) (hword u r (hmem hi hu hr))
  have hsum : ((vertexCatalogue 4).map fun e => F e.code).sum =
      unitFactor P .pauli 4 * loopSum P X .pauli 1 4 := by
    have hmap : ((vertexCatalogue 4).map fun e => F e.code) =
        ((vertexCatalogue 4).map CatalogueEntry.code).map F := by rw [List.map_map]; rfl
    rw [hmap, (hcodes.map F).sum_eq, codeList, List.map_cons, List.sum_cons,
      hval List.mem_cons_self htree, zero_add, sum_map_flatMap, List.map_congr_left hrow,
      List.sum_map_mul_left, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      Finset.range_eq_Ico]
    exact congrArg _ (Finset.sum_Ico_add' (fun l => ∑ u ∈ representatives true l,
      ((contactsOfOrder u.sites.length (4 - l)).map (entryValue P X .pauli 1 u)).sum) 0 4 1)
  rw [openVertex_eq_sum P X hP 4 (by norm_num) le_rfl, ← hsum]
  exact soft_list_sum fun e he => hF _ e he rfl

/-- The value of all graphs of group V at fixed regulators, in units of `(α/π)⁴`. -/
private theorem openValue_eq {P : Params} (hP : Physical P) (X : Ct) :
    openValue P X = loopSum P X .pauli 1 4 / 256 := by
  obtain ⟨v, ⟨hv, hres⟩, -⟩ := QED.OpenCatalogue.Routing.projection P (flavors P) X hP.hm hP.he
    hP.hγ hP.hΛ
  have he : (P.e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.he
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [openValue, ← hres, hv.unique (soft_openVertex hP X), unitFactor, loopFactor]
  simp only [reduceCtorEq, ite_false]
  field_simp
  ring

/-! ### The six sets together -/

/-- **The six sets together are group V**: at fixed regulators the magnetic moment of all graphs
with one open line, with the counterterms of group V, is the sum of the six regulated integrals. -/
theorem isSumOfSets : IsSumOfSets := by
  refine isSumOfSets_of_agrees Word.reference_agrees_wickWords fun P X hP hX => ?_
  obtain ⟨⟨Y, hY⟩, hon⟩ := exists_values_of graphSum_eq_wordSum total_entryOrders P X hP
  have hset (s : SetIndex) : regulatedValue Word.wickWords s P.m (P.mγ, P.Λ) =
      setCoefficient s (graphQuotient P Y) := by
    have hcond : SetConditions s P X := by
      unfold SetConditions
      split
      · exact hX
      · exact isOnShellTwo_of_isOpenLineOnShell hX
    rw [← setValueIsQuotient total_entryOrders (setEntries_perm s) P hP Y]
    exact ((setComparison s).2 P X hP hcond).2.2 Y (hon Y hY s)
  have hzero (p : SideOrders) (hp : p.1 = 0) : graphQuotient P Y p = 0 :=
    Finset.sum_eq_zero fun r hr => by
      rw [graphSum_eq_zero (Nat.eq_zero_of_le_zero (hp ▸ (mem_below.mp hr).1)), zero_mul]
  have hrel {p : SideOrders} (h : 0 < p.1) : 1 ≤ SideOrders.total p := by
    unfold SideOrders.total
    omega
  have hmoment {k : ℕ} (hk : k ≤ 4) :
      byTotal (graphSum P Y.pauli) k = coreSum P X .pauli k :=
    byTotal_graphSum hP (m := true) hk fun p hp e he =>
      hY.1 _ (hrel hp.1) hp.2 e (List.mem_filter.mp he).1
  have hcharge {k : ℕ} (hk : k ≤ 3) :
      byTotal (graphSum P Y.charge) k = coreSum P X .charge k :=
    byTotal_graphSum hP (m := false) hk fun p hp e he =>
      hY.2 _ (hrel hp.1) hp.2 e (List.mem_filter.mp he).1
  have hcore (q : Projection) : coreSum P X q 0 = 0 := by simp [coreSum]
  simp only [hset]
  rw [sum_setCoefficient hzero, openValue_eq hP, graphQuotient, byTotal_mul, byTotal_inv,
    byTotal_add, byTotal_one, loopSum_eq_sum_coreSum P X rfl, ← convolution_eq_quotient (V :=
      vertexSeries X)]
  · refine congrArg (· / 256) (Finset.sum_congr rfl fun v hv => ?_)
    rw [hmoment (Nat.sub_le 4 v)]
  · rw [Pi.add_apply, hcharge (Nat.zero_le 3), hcore, add_zero]
    rfl
  · rw [hmoment (Nat.zero_le 4), hcore]
  · intro n hn
    have hexpand : convolution (vertexSeries X)
        (unitCoefficients + byTotal (graphSum P Y.charge)) n =
        vertexSeries X n + loopSum P X .charge 1 n := by
      rw [loopSum_eq_sum_coreSum P X rfl]
      simp only [convolution, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single_of_mem n (Finset.self_mem_range_succ n) fun i hi hne => ?_]
        · simp [unitCoefficients]
        · have := Finset.mem_range.mp hi
          rw [unitCoefficients, ite_eq_right (by omega), mul_zero]
      · exact Finset.sum_congr rfl fun i _ => by rw [hcharge ((Nat.sub_le n i).trans hn)]
    rw [hexpand]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [loopSum, vertexSeries, unitCoefficients, countertermCoeff]
    · rw [unitCoefficients, ite_eq_right hpos.ne']
      exact orderSum_charge_eq_zero hP hX hpos hn

end

end QED.FourLoop.GroupV.Link

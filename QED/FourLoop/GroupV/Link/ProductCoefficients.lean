/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Sub.Prod
public import QED.FourLoop.GroupV.Link.ProductIntegral

/-!
# The coefficients of a product of two families
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.DimReg.DilVal (orth mem_orth measurableSet_orth)
open scoped BigOperators

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- A side order does not grow if photons are removed. -/
private theorem colour_mono (c : Sides) {U T : Finset Photon} (h : U ⊆ T) :
    ordersOf c U ≤ ordersOf c T :=
  ⟨Finset.card_le_card (Finset.filter_subset_filter (fun i => c i = Side.crossing) h),
    Finset.card_le_card (Finset.filter_subset_filter (fun i => c i = Side.before) h),
    Finset.card_le_card (Finset.filter_subset_filter (fun i => c i = Side.after) h)⟩

/-- The side orders depend only on the sides of the photons in the set. -/
private theorem colour_congr {T : Finset Photon} {c c' : Sides} (h : ∀ i ∈ T, c i = c' i) :
    ordersOf c T = ordersOf c' T := by
  have hc (k : Side) : sideCount c k T = sideCount c' k T := by
    unfold sideCount
    congr 1
    exact Finset.filter_congr fun i hi => by rw [h i hi]
  simp only [ordersOf, hc]

/-- Agreement on the open orthant gives agreement of the restricted integrands. -/
private theorem localFn_congr (P : Params) (T : Finset Photon) {f g : Times → ℂ}
    (h : Set.EqOn f g (orth Photon)) : Set.EqOn (regulated P T f) (regulated P T g) (orth (↥T)) :=
  fun _ hs => congrArg (regulatorFactor P T _ * ·) (h (extend_mem_orth hs))

/-- Functions that agree for positive Schwinger parameters have the same regulated integral. -/
private theorem total_congr (P : Params) (T : Finset Photon) {f g : Times → ℂ}
    (h : Set.EqOn f g (orth Photon)) : timeIntegral P T f = timeIntegral P T g :=
  setIntegral_congr_fun measurableSet_orth (localFn_congr P T h)

/-- An integrand vanishing on the orthant is integrable there and has zero total. -/
private theorem good_total_of_zero (P : Params) (T : Finset Photon) {f : Times → ℂ}
    (h : ∀ t ∈ orth Photon, f t = 0) : IsRegulatedIntegrable P T f ∧ timeIntegral P T f = 0 := by
  have hlocal : Set.EqOn (regulated P T f) 0 (orth (↥T)) := by
    intro s hs
    simp [regulated, h _ (extend_mem_orth hs)]
  exact ⟨(integrableOn_congr_fun hlocal measurableSet_orth).2 (integrable_zero _ _ _),
    (setIntegral_congr_fun measurableSet_orth hlocal).trans (integral_zero' _ _)⟩

/-- A split is below one support or within both budgets. -/
private theorem split_budgets {T U : Finset Photon} {l l' h h' : ℕ} (hUT : U ⊆ T)
    (hT : T.card ≤ h + l') (hT' : T.card ≤ h' + l) :
    U.card < l ∨ (T \ U).card < l' ∨ (U.card ≤ h ∧ (T \ U).card ≤ h') := by
  have hcard := Finset.card_sdiff_add_card_eq_card hUT
  omega

/-- Below the first order of the family every single integral vanishes. -/
private theorem reads_total_zero {P : Params} {b : SideOrders} {l h : ℕ} {f : SidedSeries} {a :
    OrderSeries}
    (hf : HasCoefficients P b l h f a) {T : Finset Photon} (hT : T.card < l) {c : Sides}
    (hc : ordersOf c T ≤ b) : timeIntegral P T (fun t => f c t T) = 0 :=
  (good_total_of_zero P T (hf.2.1 T hT c hc)).2

/-- If the product vanishes, so does its integral, and the conditions on it are trivial. -/
private theorem piece_of_zero {P : Params} {T U : Finset Photon} {f g : SidedSeries} {b :
    SideOrders}
    {c : Sides} (hc : ordersOf c T ≤ b)
    (hz : ∀ e, ordersOf e T ≤ b → ∀ t ∈ orth Photon, splitProduct f g T U e t = 0)
    (hprod : timeIntegral P U (fun t => f c t U) * timeIntegral P (T \ U) (fun t => g c t (T \ U))
        = 0) :
    IsRegulatedIntegrable P T (splitProduct f g T U c) ∧
      timeIntegral P T (splitProduct f g T U c) =
        timeIntegral P U (fun t => f c t U) * timeIntegral P (T \ U) (fun t => g c t (T \ U)) ∧
      ∀ c', (∀ i ∈ T, c i = c' i) → ∀ t ∈ orth Photon, ∀ s ∈ orth Photon,
        (∀ i ∈ T, t i = s i) → splitProduct f g T U c t = splitProduct f g T U c' s := by
  obtain ⟨hg, ht⟩ := good_total_of_zero P T (hz c hc)
  refine ⟨hg, ht.trans hprod.symm, ?_⟩
  intro c' he t ht s hs _
  exact (hz c hc t ht).trans (hz c' (colour_congr he ▸ hc) s hs).symm

/-- One term of a product: it is integrable, its regulated integral is the product of the two
integrals, and it depends on the sides and parameters of its photons only. -/
theorem splitProduct_integral : SplitProductIntegral := by
  intro c01 P hP b l l' h h' f g a d hf hg T hT hT' U hUT c hc
  have hVT : T \ U ⊆ T := Finset.sdiff_subset
  have hcU := (colour_mono c hUT).trans hc
  have hcV := (colour_mono c hVT).trans hc
  rcases split_budgets hUT hT hT' with hu | hv | ⟨hu, hv⟩
  · apply piece_of_zero hc
    · intro e he t ht
      simp [splitProduct, hf.2.1 U hu e ((colour_mono e hUT).trans he) t ht]
    · rw [reads_total_zero hf hu hcU, zero_mul]
  · apply piece_of_zero hc
    · intro e he t ht
      simp [splitProduct, hg.2.1 (T \ U) hv e ((colour_mono e hVT).trans he) t ht]
    · rw [reads_total_zero hg hv hcV, mul_zero]
  · obtain ⟨hfg, hfl⟩ := (hf.2.2 U hu).1 c hcU
    obtain ⟨hgg, hgl⟩ := (hg.2.2 (T \ U) hv).1 c hcV
    have hsep := c01 P hP U (T \ U) Finset.disjoint_sdiff
      (fun t => f c t U) (fun t => g c t (T \ U))
      (hfl c (fun _ _ => rfl)) (hgl c (fun _ _ => rfl)) hfg hgg
    rw [Finset.union_sdiff_of_subset hUT] at hsep
    refine ⟨hsep.1, hsep.2, ?_⟩
    intro c' he t ht s hs hts
    exact congrArg₂ (· * ·)
      (hfl c' (fun i hi => he i (hUT hi)) t ht s hs (fun i hi => hts i (hUT hi)))
      (hgl c' (fun i hi => he i (hVT hi)) t ht s hs (fun i hi => hts i (hVT hi)))

/-- The members of `below p` are the side orders that are at most `p`. -/
theorem mem_sub_iff {p r : SideOrders} : r ∈ SideOrders.below p ↔ r ≤ p := by
  simp only [SideOrders.below, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, Prod.le_def]

/-- Every photon is on exactly one side, so the side orders add up to the number of photons. -/
private theorem deg_colour (c : Sides) (T : Finset Photon) : SideOrders.total (ordersOf c T) =
    T.card := by
  calc
    SideOrders.total (ordersOf c T) = ∑ k : Side, sideCount c k T := by rw [Fin.sum_univ_three]; rfl
    _ = T.card := (Finset.card_eq_sum_card_fiberwise (f := c) (s := T) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

/-- The restriction does not change the sides of the photons in the set. -/
private theorem paintOn_agrees (c : Sides) (T : Finset Photon) : ∀ i ∈ T, c i =
    restrictSides c T i :=
  fun i hi => by simp only [restrictSides, ite_eq_left hi]

/-- The regulated integral over a set depends only on the sides of its photons. -/
private theorem total_paintOn {P : Params} {b : SideOrders} {l h : ℕ} {f : SidedSeries} {a :
    OrderSeries}
    (hf : HasCoefficients P b l h f a) {T : Finset Photon} (hT : T.card ≤ h) {c : Sides}
    (hc : ordersOf c T ≤ b) :
    timeIntegral P T (fun t => f c t T) = timeIntegral P T (fun t => f (restrictSides c T) t T) :=
  total_congr P T fun t ht =>
    ((hf.2.2 T hT).1 c hc).2 _ (paintOn_agrees c T) t ht t ht (fun _ _ => rfl)

/-- In the product of two integrals each factor depends only on the sides of its own photons. -/
private theorem total_mul_paintOn {P : Params} {b : SideOrders} {l l' h h' : ℕ}
    {f g : SidedSeries} {a d : OrderSeries} (hf : HasCoefficients P b l h f a) (hg :
        HasCoefficients P b l' h' g d)
    {T U : Finset Photon} (hUT : U ⊆ T) (hT : T.card ≤ h + l') (hT' : T.card ≤ h' + l)
    {c : Sides} (hc : ordersOf c T ≤ b) :
    timeIntegral P U (fun t => f c t U) * timeIntegral P (T \ U) (fun t => g c t (T \ U)) =
      timeIntegral P U (fun t => f (restrictSides c U) t U) *
        timeIntegral P (T \ U) (fun t => g (restrictSides c (T \ U)) t (T \ U)) := by
  have hcU := (colour_mono c hUT).trans hc
  have hcV := (colour_mono c (Finset.sdiff_subset : T \ U ⊆ T)).trans hc
  rcases split_budgets hUT hT hT' with hu | hv | ⟨hu, hv⟩
  · have hcU' := colour_congr (paintOn_agrees c U) ▸ hcU
    rw [reads_total_zero hf hu hcU, reads_total_zero hf hu hcU', zero_mul, zero_mul]
  · have hcV' := colour_congr (paintOn_agrees c (T \ U)) ▸ hcV
    rw [reads_total_zero hg hv hcV, reads_total_zero hg hv hcV', mul_zero, mul_zero]
  · rw [total_paintOn hf hu hcU, total_paintOn hg hv hcV]

/-- The regulator factor distributes over the finite series product. -/
private theorem localFn_cmul (P : Params) (T : Finset Photon) (f g : SidedSeries) (c : Sides) (s :
    PhotonTimes T) :
    regulated P T (fun t => sidedMul f g c t T) s =
      ∑ U ∈ T.powerset, regulated P T (splitProduct f g T U c) s := by
  simp only [regulated, sidedMul, Series.mul, splitProduct, Finset.mul_sum]

/-- Integrating a series product sums the integrals over the individual splits. -/
private theorem total_cmul (P : Params) (T : Finset Photon) (f g : SidedSeries) (c : Sides)
    (hg : ∀ U ∈ T.powerset, IsRegulatedIntegrable P T (splitProduct f g T U c)) :
    timeIntegral P T (fun t => sidedMul f g c t T) = ∑ U ∈ T.powerset,
        timeIntegral P T (splitProduct f g T U c) := by
  simp only [timeIntegral, localFn_cmul]
  exact integral_finsetSum _ hg

/-- A sum over the sides on a union is a sum over the side orders of the first part and the sides on
both parts. -/
private theorem sum_paint_splits (c02 : SidesOnUnion) {T U : Finset Photon} (hUT : U ⊆ T)
    (p : SideOrders) (F G : Sides → ℂ) :
    (∑ c ∈ sidesOn T with ordersOf c T = p, F (restrictSides c U) * G (restrictSides c (T \ U))) =
      ∑ r ∈ SideOrders.below p with SideOrders.total r = U.card,
        (∑ u ∈ sidesOn U with ordersOf u U = r, F u) *
          (∑ v ∈ sidesOn (T \ U) with ordersOf v (T \ U) = p - r, G v) := by
  obtain ⟨hbij, hcol⟩ := c02 U (T \ U) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hUT] at hbij hcol
  have hmap (c : Sides) (hc : c ∈ (sidesOn T).filter (fun c => ordersOf c T = p)) :
      ordersOf (restrictSides c U) U ∈ (SideOrders.below p).filter (fun r => SideOrders.total r =
          U.card) := by
    refine Finset.mem_filter.mpr ⟨mem_sub_iff.mpr ?_, deg_colour _ _⟩
    rw [← colour_congr (paintOn_agrees c U), ← (Finset.mem_filter.mp hc).2]
    exact colour_mono c hUT
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun c => F (restrictSides c U) * G (restrictSides c
      (T \ U)))]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hle := mem_sub_iff.mp (Finset.mem_filter.mp hr).1
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij (fun c => (restrictSides c U,
      restrictSides c (T \ U))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    obtain ⟨hc, hcU⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc, hp⟩ := Finset.mem_filter.mp hc
    have hpal := hbij.mapsTo hc
    have hpsum := (hcol c).symm.trans hp
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpal.1, hcU⟩,
      Finset.mem_filter.mpr ⟨hpal.2, ?_⟩⟩
    rw [← hpsum, hcU, add_tsub_cancel_left]
  · intro c hc c' hc' he
    exact hbij.injOn (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hc').1).1 he
  · intro uv huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨hu, hru⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv, hrv⟩ := Finset.mem_filter.mp hv
    obtain ⟨c, hc, hsplit⟩ := hbij.surjOn ⟨hu, hv⟩
    have hleft : restrictSides c U = uv.1 := congrArg Prod.fst hsplit
    have hright : restrictSides c (T \ U) = uv.2 := congrArg Prod.snd hsplit
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hc, ?_⟩, ?_⟩, hsplit⟩
    · rw [hcol, hleft, hright, hru, hrv, add_tsub_cancel_of_le hle]
    · rw [hleft, hru]

/-- The integral of a product, summed over the sides, as a sum over the photons and the side orders
of the first factor. -/
theorem sidedIntegral_mul : SidedIntegralMul := by
  intro c01 c02 c05a P hP b l l' h h' f g a d hf hg T hT hT' p hp _
  calc
    sidedIntegral P T p (sidedMul f g) =
        ∑ c ∈ sidesOn T with ordersOf c T = p, ∑ U ∈ T.powerset,
          timeIntegral P U (fun t => f (restrictSides c U) t U) *
            timeIntegral P (T \ U) (fun t => g (restrictSides c (T \ U)) t (T \ U)) := by
      unfold sidedIntegral
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc' : ordersOf c T ≤ b := (Finset.mem_filter.mp hc).2 ▸ hp
      have hpiece (U : Finset Photon) (hU : U ∈ T.powerset) :=
        c05a c01 P hP b l l' h h' f g a d hf hg T hT hT' U (Finset.mem_powerset.mp hU) c hc'
      rw [total_cmul P T f g c (fun U hU => (hpiece U hU).1)]
      exact Finset.sum_congr rfl fun U hU => (hpiece U hU).2.1.trans
        (total_mul_paintOn hf hg (Finset.mem_powerset.mp hU) hT hT' hc')
    _ = ∑ U ∈ T.powerset, ∑ c ∈ sidesOn T with ordersOf c T = p,
          timeIntegral P U (fun t => f (restrictSides c U) t U) *
            timeIntegral P (T \ U) (fun t => g (restrictSides c (T \ U)) t (T \ U)) :=
                Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun U hU => sum_paint_splits c02 (Finset.mem_powerset.mp hU) p
      (fun c => timeIntegral P U (fun t => f c t U)) (fun c => timeIntegral P (T \ U) (fun t => g c
          t (T \ U)))

/-- A subprofile and its complement have degrees adding up to the original degree. -/
private theorem deg_add_sub {p r : SideOrders} (hr : r ≤ p) : SideOrders.total r +
    SideOrders.total (p - r) = SideOrders.total p := by
  calc
    SideOrders.total r + SideOrders.total (p - r) = SideOrders.total (r + (p - r)) := by
      simp only [SideOrders.total, Prod.fst_add, Prod.snd_add]
      ac_rfl
    _ = SideOrders.total p := congrArg SideOrders.total (add_tsub_cancel_of_le hr)

/-- Every term of a slice below the support has zero total. -/
private theorem slice_eq_zero_of_card_lt {P : Params} {b : SideOrders} {l h : ℕ}
    {f : SidedSeries} {a : OrderSeries} (hf : HasCoefficients P b l h f a) {T :
        Finset Photon} (hT : T.card < l)
    {p : SideOrders} (hp : p ≤ b) : sidedIntegral P T p f = 0 := by
  unfold sidedIntegral
  refine Finset.sum_eq_zero fun c hc => reads_total_zero hf hT ?_
  rw [(Finset.mem_filter.mp hc).2]
  exact hp

/-- For each split the product of slices is the product of coefficients times the two factorials.
-/
private theorem slice_mul_eq {P : Params} {b : SideOrders} {l l' h h' : ℕ} {f g : SidedSeries}
    {a d : OrderSeries} (hf : HasCoefficients P b l h f a) (hg : HasCoefficients P b l' h' g d)
    {T U : Finset Photon} (hUT : U ⊆ T) (hT : T.card ≤ h + l') (hT' : T.card ≤ h' + l)
    {p r : SideOrders} (hp : p ≤ b) (hdeg : SideOrders.total p = T.card) (hr : r ≤ p) (hrU :
        SideOrders.total r = U.card) :
    sidedIntegral P U r f * sidedIntegral P (T \ U) (p - r) g =
      ((U.card.factorial * (T \ U).card.factorial : ℕ) : ℂ) * (a r * d (p - r)) := by
  have hrb := hr.trans hp
  have hprb : p - r ≤ b := tsub_le_self.trans hp
  have hsum := deg_add_sub hr
  have hcard := Finset.card_sdiff_add_card_eq_card hUT
  have hrV : SideOrders.total (p - r) = (T \ U).card := by omega
  rcases split_budgets hUT hT hT' with hu | hv | ⟨hu, hv⟩
  · simp only [slice_eq_zero_of_card_lt hf hu hrb, hf.1 r hrb (hrU.trans_lt hu), zero_mul, mul_zero]
  · simp only [slice_eq_zero_of_card_lt hg hv hprb, hg.1 (p - r) hprb (hrV.trans_lt hv), mul_zero]
  · rw [(hf.2.2 U hu).2 r hrb hrU, (hg.2.2 (T \ U) hv).2 (p - r) hprb hrV, Nat.cast_mul]
    ac_rfl

/-- This sum is the coefficient of the product of the two series in three variables, times `n!`. -/
theorem sum_sidedIntegral_mul : SumSidedIntegralMul := by
  intro c03 P b l l' h h' f g a d hf hg T hT hT' p hp hdeg
  calc
    (∑ U ∈ T.powerset, ∑ r ∈ SideOrders.below p with SideOrders.total r = U.card,
        sidedIntegral P U r f * sidedIntegral P (T \ U) (p - r) g) =
        ∑ r ∈ SideOrders.below p, ∑ U ∈ T.powerset with U.card = SideOrders.total r,
          sidedIntegral P U r f * sidedIntegral P (T \ U) (p - r) g := by
      apply Finset.sum_comm'
      intro U r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hU, hr, he⟩
        exact ⟨⟨hU, he.symm⟩, hr⟩
      · rintro ⟨⟨hU, he⟩, hr⟩
        exact ⟨hU, hr, he.symm⟩
    _ = ∑ r ∈ SideOrders.below p, (T.card.factorial : ℂ) * (a r * d (p - r)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrp := mem_sub_iff.mp hr
      have hsum := deg_add_sub hrp
      have hle : SideOrders.total r ≤ T.card := by omega
      calc
        _ = ∑ U ∈ T.powerset with U.card = SideOrders.total r,
            ((U.card.factorial * (T \ U).card.factorial : ℕ) : ℂ) * (a r * d (p - r)) := by
          refine Finset.sum_congr rfl fun U hU => ?_
          obtain ⟨hU, he⟩ := Finset.mem_filter.mp hU
          exact slice_mul_eq hf hg (Finset.mem_powerset.mp hU) hT hT' hp hdeg hrp he.symm
        _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, c03 T (SideOrders.total r) hle]
    _ = _ := by rw [OrderSeries.mul, Finset.mul_sum]

/-- Each convolution summand has a coefficient below its support at low total degree. -/
private theorem star_eq_zero_of_deg_lt {b : SideOrders} {a d : OrderSeries} {l l' : ℕ}
    (ha : ∀ p ≤ b, SideOrders.total p < l → a p = 0) (hd : ∀ p ≤ b, SideOrders.total p < l' → d p =
        0)
    {p : SideOrders} (hp : p ≤ b) (hlt : SideOrders.total p < l + l') : OrderSeries.mul a d p =
        0 := by
  unfold OrderSeries.mul
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrp := mem_sub_iff.mp hr
  have hsum := deg_add_sub hrp
  by_cases hlow : SideOrders.total r < l
  · rw [ha r (hrp.trans hp) hlow, zero_mul]
  · rw [hd (p - r) (tsub_le_self.trans hp) (by omega), mul_zero]

/-- With too few photons one factor of each term vanishes for positive Schwinger parameters. -/
private theorem cmul_eq_zero_of_card_lt {P : Params} {b : SideOrders} {l l' h h' : ℕ}
    {f g : SidedSeries} {a d : OrderSeries} (hf : HasCoefficients P b l h f a) (hg :
        HasCoefficients P b l' h' g d)
    {T : Finset Photon} (hT : T.card < l + l') {c : Sides} (hc : ordersOf c T ≤ b)
    {t : Times} (ht : t ∈ orth Photon) : sidedMul f g c t T = 0 := by
  change (∑ U ∈ T.powerset, f c t U * g c t (T \ U)) = 0
  refine Finset.sum_eq_zero fun U hU => ?_
  have hUT := Finset.mem_powerset.mp hU
  by_cases hlow : U.card < l
  · rw [hf.2.1 U hlow c ((colour_mono c hUT).trans hc) t ht, zero_mul]
  · have hcard := Finset.card_sdiff_add_card_eq_card hUT
    have hcV := (colour_mono c (Finset.sdiff_subset : T \ U ⊆ T)).trans hc
    rw [hg.2.1 (T \ U) (by omega) c hcV t ht, mul_zero]

/-- The coefficients of a product of families are those of the product of the series; from the
statements it depends on. -/
theorem hasCoefficients_mul_of : SplitProductIntegral → SidedIntegralMul → SumSidedIntegralMul →
    TimeIntegralMul → SidesOnUnion → SumFactorialMulFactorial → HasCoefficientsMul := by
  intro ca cb cc c01 c02 c03 P hP b l l' h h' k f g a d hf hg hk hk'
  refine ⟨fun p hp hlt => star_eq_zero_of_deg_lt hf.1 hg.1 hp hlt, ?_, ?_⟩
  · intro T hT c hc t ht
    exact cmul_eq_zero_of_card_lt hf hg hT hc ht
  · intro T hT
    have hT₁ := hT.trans hk
    have hT₂ := hT.trans hk'
    constructor
    · intro c hc
      have hpieces (U : Finset Photon) (hU : U ∈ T.powerset) :=
        ca c01 P hP b l l' h h' f g a d hf hg T hT₁ hT₂ U (Finset.mem_powerset.mp hU) c hc
      refine ⟨?_, ?_⟩
      · change Integrable (fun s : PhotonTimes T => regulated P T (fun t => sidedMul f g c t T) s)
          (volume.restrict (orth (↥T)))
        simp only [localFn_cmul]
        exact integrable_finsetSum _ fun U hU => (hpieces U hU).1
      · intro c' he t ht s hs hts
        exact Finset.sum_congr rfl fun U hU => (hpieces U hU).2.2 c' he t ht s hs hts
    · intro p hp hdeg
      exact (cb c01 c02 ca P hP b l l' h h' f g a d hf hg T hT₁ hT₂ p hp hdeg).trans
        (cc c03 P b l l' h h' f g a d hf hg T hT₁ hT₂ p hp hdeg)

end

end QED.FourLoop.GroupV.Link

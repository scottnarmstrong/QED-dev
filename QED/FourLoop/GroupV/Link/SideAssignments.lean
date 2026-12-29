/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Link.SideOrders

/-!
# Assignments of sides to the photons
-/

@[expose] public section

open MeasureTheory
open QED.WickModel (Params)
open QED.DimReg.DilVal (orth mem_orth)
open QED.ThreeLoopE.SetEShp (setERegulator)
open scoped BigOperators Classical

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- An assignment of sides belongs to `sidesOn T` exactly if it has the fixed value outside `T`. -/
private theorem mem_palette_iff {T : Finset Photon} {c : Sides} :
    c ∈ sidesOn T ↔ ∀ i ∉ T, c i = Side.crossing := by
  simp [sidesOn]

/-- The restriction to `T` belongs to `sidesOn T`. -/
private theorem paintOn_mem_palette (c : Sides) (T : Finset Photon) :
    restrictSides c T ∈ sidesOn T := by
  apply mem_palette_iff.mpr
  intro i hi
  simp [restrictSides, hi]

/-- The two restrictions determine a colouring of the union. -/
private theorem paintOn_injOn (T U : Finset Photon) :
    Set.InjOn (fun c => (restrictSides c T, restrictSides c U)) ↑(sidesOn (T ∪ U)) := by
  intro c hc d hd heq
  funext i
  by_cases hiT : i ∈ T
  · have h := congrArg (fun cd : Sides × Sides => cd.1 i) heq
    simpa [restrictSides, hiT] using h
  by_cases hiU : i ∈ U
  · have h := congrArg (fun cd : Sides × Sides => cd.2 i) heq
    simpa [restrictSides, hiU] using h
  have hi : i ∉ T ∪ U := by simp [hiT, hiU]
  exact (mem_palette_iff.mp hc i hi).trans (mem_palette_iff.mp hd i hi).symm

/-- Assignments of sides on disjoint sets can be joined. -/
private theorem paintOn_surjOn {T U : Finset Photon} (h : Disjoint T U) :
    Set.SurjOn (fun c => (restrictSides c T, restrictSides c U)) ↑(sidesOn (T ∪ U))
      ((↑(sidesOn T) : Set Sides) ×ˢ ↑(sidesOn U)) := by
  rintro ⟨c, d⟩ hcd
  change c ∈ sidesOn T ∧ d ∈ sidesOn U at hcd
  let glued : Sides := fun i => if i ∈ T then c i else d i
  refine ⟨glued, mem_palette_iff.mpr ?_, ?_⟩
  · intro i hi
    have hiT : i ∉ T := fun hiT => hi (Finset.mem_union_left U hiT)
    have hiU : i ∉ U := fun hiU => hi (Finset.mem_union_right T hiU)
    simp [glued, hiT, mem_palette_iff.mp hcd.2 i hiU]
  · apply Prod.ext
    · funext i
      by_cases hiT : i ∈ T
      · simp [restrictSides, glued, hiT]
      · simp [restrictSides, hiT, mem_palette_iff.mp hcd.1 i hiT]
    · funext i
      by_cases hiU : i ∈ U
      · have hiT : i ∉ T := Finset.disjoint_left.mp h.symm hiU
        simp [restrictSides, glued, hiT, hiU]
      · simp [restrictSides, hiU, mem_palette_iff.mp hcd.2 i hiU]

/-- The number of photons on one side is additive over disjoint sets. -/
private theorem count_union_paintOn {T U : Finset Photon} (h : Disjoint T U)
    (c : Sides) (k : Side) :
    sideCount c k (T ∪ U) = sideCount (restrictSides c T) k T +
        sideCount (restrictSides c U) k U := by
  have hfilter (S : Finset Photon) :
      S.filter (fun i => restrictSides c S i = k) = S.filter (fun i => c i = k) :=
    Finset.filter_congr fun i hi => by simp [restrictSides, hi]
  have hdisj : Disjoint (T.filter fun i => c i = k) (U.filter fun i => c i = k) :=
    h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp only [sideCount, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hfilter]

/-- The assignments of sides to a disjoint union are the pairs of assignments to the two parts, and
the side orders add up. -/
theorem sidesOn_union : SidesOnUnion := by
  intro T U h
  refine ⟨⟨?_, paintOn_injOn T U, paintOn_surjOn h⟩, ?_⟩
  · intro c _
    exact ⟨paintOn_mem_palette c T, paintOn_mem_palette c U⟩
  · intro c
    simp only [ordersOf, Prod.mk_add_mk, count_union_paintOn h]

/-- The sum of `i! (n-i)!` over the subsets with `i` of `n` elements is `n!`. -/
theorem sum_factorial_mul_factorial : SumFactorialMulFactorial := by
  intro T i hi
  rw [← Finset.powersetCard_eq_filter]
  calc
    (∑ U ∈ T.powersetCard i, U.card.factorial * (T \ U).card.factorial) =
        (T.powersetCard i).card * (i.factorial * (T.card - i).factorial) := by
      apply Finset.sum_const_nat
      intro U hU
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
      rw [Finset.card_sdiff_of_subset hsub, hcard]
    _ = T.card.factorial := by
      rw [Finset.card_powersetCard, ← Nat.mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hi

/-- There is one assignment of sides for the empty set of photons. -/
private theorem palette_empty : sidesOn ∅ = {fun _ => Side.crossing} := by
  ext c
  simp [sidesOn, funext_iff]

/-- Without photons all three side orders are zero. -/
private theorem colour_empty (c : Sides) : ordersOf c ∅ = 0 := by
  simp [ordersOf, sideCount]

/-- Side orders with total zero are zero. -/
private theorem eq_zero_of_deg_zero {p : SideOrders} (hp : SideOrders.total p = 0) : p = 0 := by
  rcases p with ⟨i, j, k⟩
  change i + j + k = 0 at hp
  simp only [Nat.add_eq_zero_iff] at hp
  rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

/-- Without photons the regulator factor is one and the volume is a point mass. -/
private theorem unit_empty (P : Params) :
    IsRegulatedIntegrable P ∅ (fun _ => 1) ∧ timeIntegral P ∅ (fun _ => 1) = 1 := by
  have horth : orth (↥(∅ : Finset Photon)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => mem_orth.mpr isEmptyElim
  have hvolume : (volume : Measure (PhotonTimes ∅)) = Measure.dirac (0 : PhotonTimes ∅) :=
    Measure.volume_pi_eq_dirac _
  have hlocal : regulated P ∅ (fun _ => 1) = fun _ => 1 := by
    funext s
    simp [regulated, regulatorFactor, setERegulator]
  constructor
  · rw [IsRegulatedIntegrable, hlocal, horth, integrableOn_univ, hvolume]
    exact integrable_const 1
  · rw [timeIntegral, hlocal, horth, Measure.restrict_univ, hvolume, integral_dirac]

/-- The zero function is integrable. -/
private theorem good_zero (P : Params) (T : Finset Photon) :
    IsRegulatedIntegrable P T (fun _ => 0) := by
  have hlocal : regulated P T (fun _ => 0) = fun _ => 0 := by
    funext s
    simp [regulated]
  rw [IsRegulatedIntegrable, hlocal]
  exact integrableOn_zero

/-- The constant family `1` has the coefficients of the unit series. -/
private theorem reads_one (P : Params) (b : SideOrders) :
    HasCoefficients P b 0 4 (fun _ _ => Series.one) OrderSeries.one := by
  refine ⟨fun p _ hp => (Nat.not_lt_zero (SideOrders.total p) hp).elim,
    fun T hT => (Nat.not_lt_zero T.card hT).elim, ?_⟩
  intro T _
  by_cases hT : T = ∅
  · subst T
    refine ⟨fun _ _ => ⟨?_, fun _ _ _ _ _ _ _ => rfl⟩, ?_⟩
    · simpa [Series.one] using (unit_empty P).1
    · intro p _ hp
      have hp0 : p = 0 := eq_zero_of_deg_zero (by simpa using hp)
      subst p
      simp [sidedIntegral, palette_empty, colour_empty, Series.one, (unit_empty P).2,
          OrderSeries.one]
  · refine ⟨fun _ _ => ⟨?_, fun _ _ _ _ _ _ _ => rfl⟩, ?_⟩
    · simpa only [Series.one, ite_eq_right hT] using good_zero P T
    · intro p _ hp
      have hp0 : p ≠ 0 := by
        rintro rfl
        exact hT (Finset.card_eq_zero.mp hp.symm)
      simp [sidedIntegral, timeIntegral, regulated, Series.one, hT, OrderSeries.one, hp0]

/-- The zero family has the coefficients zero. -/
private theorem reads_zero (P : Params) (b : SideOrders) : HasCoefficients P b 1 4 0 0 := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ?_⟩
  intro T _
  refine ⟨fun _ _ => ⟨good_zero P T, fun _ _ _ _ _ _ _ => rfl⟩, ?_⟩
  intro p _ _
  simp [sidedIntegral, timeIntegral, regulated]

/-- The weighted local integrand distributes over addition. -/
private theorem localFn_add (P : Params) (T : Finset Photon) (f g : Times → ℂ) :
    regulated P T (fun t => f t + g t) = regulated P T f + regulated P T g := by
  funext s
  simp [regulated, mul_add]

/-- The weighted local integrand commutes with negation. -/
private theorem localFn_neg (P : Params) (T : Finset Photon) (f : Times → ℂ) :
    regulated P T (fun t => -f t) = -regulated P T f := by
  funext s
  simp [regulated]

/-- The sum over the sides is additive if both functions are integrable. -/
private theorem slice_add {P : Params} {T : Finset Photon} {p : SideOrders} {f g : SidedSeries}
    (hf : ∀ c, ordersOf c T = p → IsRegulatedIntegrable P T (fun t => f c t T))
    (hg : ∀ c, ordersOf c T = p → IsRegulatedIntegrable P T (fun t => g c t T)) :
    sidedIntegral P T p (f + g) = sidedIntegral P T p f + sidedIntegral P T p g := by
  unfold sidedIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro c hc
  have hcol : ordersOf c T = p := (Finset.mem_filter.mp hc).2
  change timeIntegral P T (fun t => f c t T + g c t T) = _
  unfold timeIntegral
  rw [localFn_add, integral_add' (hf c hcol) (hg c hcol)]

/-- Integration and the finite slice sum both commute with negation. -/
private theorem slice_neg (P : Params) (T : Finset Photon) (p : SideOrders) (f : SidedSeries) :
    sidedIntegral P T p (-f) = -sidedIntegral P T p f := by
  unfold sidedIntegral
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro c _
  change timeIntegral P T (fun t => -f c t T) = _
  unfold timeIntegral
  rw [localFn_neg, integral_neg']

/-- The coefficients of a sum are the sums of the coefficients. -/
private theorem reads_add {P : Params} {b : SideOrders} {l h : ℕ}
    {f g : SidedSeries} {a d : OrderSeries} (hf : HasCoefficients P b l h f a) (hg :
        HasCoefficients P b l h g d) :
    HasCoefficients P b l h (f + g) (a + d) := by
  rcases hf with ⟨hf_coef, hf_support, hf_read⟩
  rcases hg with ⟨hg_coef, hg_support, hg_read⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hdeg
    simp [hf_coef p hp hdeg, hg_coef p hp hdeg]
  · intro T hT c hc t ht
    simp [hf_support T hT c hc t ht, hg_support T hT c hc t ht]
  · intro T hT
    obtain ⟨hf_local, hf_slice⟩ := hf_read T hT
    obtain ⟨hg_local, hg_slice⟩ := hg_read T hT
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨hfi, hfl⟩ := hf_local c hc
      obtain ⟨hgi, hgl⟩ := hg_local c hc
      refine ⟨?_, ?_⟩
      · change IsRegulatedIntegrable P T (fun t => f c t T + g c t T)
        rw [IsRegulatedIntegrable, localFn_add]
        exact IntegrableOn.add hfi hgi
      · intro c' hcc t ht s hs hts
        simp only [Pi.add_apply, hfl c' hcc t ht s hs hts, hgl c' hcc t ht s hs hts]
    · intro p hp hdeg
      rw [slice_add (fun c hc => (hf_local c (hc.le.trans hp)).1)
          (fun c hc => (hg_local c (hc.le.trans hp)).1),
        hf_slice p hp hdeg, hg_slice p hp hdeg, Pi.add_apply, mul_add]

/-- The coefficients of the negative are the negatives of the coefficients. -/
private theorem reads_neg {P : Params} {b : SideOrders} {l h : ℕ}
    {f : SidedSeries} {a : OrderSeries} (hf : HasCoefficients P b l h f a) :
        HasCoefficients P b l h (-f) (-a) := by
  rcases hf with ⟨hf_coef, hf_support, hf_read⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hdeg
    simp [hf_coef p hp hdeg]
  · intro T hT c hc t ht
    simp [hf_support T hT c hc t ht]
  · intro T hT
    obtain ⟨hf_local, hf_slice⟩ := hf_read T hT
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨hfi, hfl⟩ := hf_local c hc
      refine ⟨?_, ?_⟩
      · change IsRegulatedIntegrable P T (fun t => -f c t T)
        rw [IsRegulatedIntegrable, localFn_neg]
        exact IntegrableOn.neg hfi
      · intro c' hcc t ht s hs hts
        simp only [Pi.neg_apply, hfl c' hcc t ht s hs hts]
    · intro p hp hdeg
      rw [slice_neg, hf_slice p hp hdeg, Pi.neg_apply, mul_neg]

/-- The range of the orders may be made smaller. -/
private theorem reads_mono {P : Params} {b : SideOrders} {l h l' h' : ℕ}
    {f : SidedSeries} {a : OrderSeries} (hl : l' ≤ l) (hh : h' ≤ h) (hf :
        HasCoefficients P b l h f a) :
    HasCoefficients P b l' h' f a := by
  rcases hf with ⟨hf_coef, hf_support, hf_read⟩
  exact ⟨fun p hp hdeg => hf_coef p hp (hdeg.trans_le hl),
    fun T hT => hf_support T (hT.trans_le hl),
    fun T hT => hf_read T (hT.trans hh)⟩

/-- The family of units has the coefficients of `1`; the zero family has the coefficients `0`; sums
and signs pass to the coefficients; and the range of orders may be made smaller. -/
theorem hasCoefficients_basic : HasCoefficientsBasic := by
  intro P _ b
  exact ⟨reads_one P b, reads_zero P b, fun _ _ _ _ _ _ => reads_add,
    fun _ _ _ _ => reads_neg, fun _ _ _ _ _ _ => reads_mono⟩

end

end QED.FourLoop.GroupV.Link
